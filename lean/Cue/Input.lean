import Cue.Sparse
import Lean.Data.Json

/-!
The input is read from the repository at elaboration time. No Python or
precomputed residuals are involved. The same directory layout is used for
the standalone archive. Blank lines and CRLF line endings are immaterial.
-/
namespace Cue.Input
open Lean (Json)
open Cue.Poly
abbrev Read := Except String

def uSource := include_str "../../data/operator_L_u.txt"
def sSource := include_str "../../data/operator_L_s.txt"
def mSource := include_str "../../data/certificate.json"
def upSource := include_str "../../data/certificate_up.json"
def dnSource := include_str "../../data/certificate_down.json"
def cySource := include_str "../../data/certificate_cy.json"
def upShift := include_str "../../data/shift_up.json"
def dnShift := include_str "../../data/shift_down.json"

def lines (raw : String) : List String :=
  ((raw.splitOn "\n").map (fun s => s.trimAscii.toString)).filter (· != "")

/-- A precedence parser for the u file. The grammar has nonnegative
literal powers and permits a leading minus. Fuel bounds nesting and length. -/
def tokenize (s : String) : List String :=
  let s := ["(",")","+","-","*","^"].foldl (fun s t =>
      s.replace t (" " ++ t ++ " ")) (s.replace "**" "^")
  (s.splitOn " ").filter (· != "")

def natToken (s : String) : Read Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error ("expected a natural number, got " ++ s)

def expression : Nat → Nat → List String → Read (Poly × List String)
  | 0, _, _ => .error "operator expression too deep"
  | _+1, _, [] => .error "missing operand"
  | fuel+1, prec, t :: ts => do
    let (v, rest) ← match t with
      | "(" => do
        let (v, ")" :: rest) ← expression fuel 0 ts | throw "missing )"
        pure (v, rest)
      | "-" => do
        let (v, rest) ← expression fuel 3 ts
        pure (-v, rest)
      | "k" => pure (var 4, ts)
      | "u" => pure (var 5, ts)
      | _ => pure (cn (← natToken t), ts)
    let rec loop : Nat → Poly → List String → Read (Poly × List String)
      | 0, _, _ => .error "too many operators"
      | n+1, lhs, op :: right => do
        let rank := match op with
          | "+" | "-" => 1 | "*" => 2 | "^" => 4 | _ => 0
        if rank ≤ prec then return (lhs, op :: right)
        if op = "^" then
          let v :: rest := right | throw "missing exponent"
          return ← loop n (lhs ^ (← natToken v)) rest
        let (rhs, rest) ← expression fuel rank right
        let z := match op with
          | "+" => lhs + rhs | "-" => lhs - rhs | _ => lhs * rhs
        loop n z rest
      | _+1, lhs, [] => pure (lhs, [])
    loop (rest.length+1) v rest

def readU : Read (List Poly) := do
  let ls := lines uSource
  unless ls.length = 14 do throw "u file length"
  (List.range 7).mapM fun i => do
    unless ls[2*i]? = some ("=== theta^" ++ toString i ++ " ===") do throw "theta header"
    let some row := ls[2*i+1]? | throw "missing row"
    let ts := tokenize row
    let (p, []) ← expression (ts.length+1) 0 ts | throw "unexpected u suffix"
    pure p.reduce

/-- Read the SymPy constructor syntax as a tree of tagged arrays. -/
def sTree (s : String) : Read Json :=
  Json.parse <| [("Symbol('s')","\"s\""),("Symbol('k')","\"k\""),
    ("Integer(","[\"n\","),("Add(","[\"+\","),("Mul(","[\"*\","),
    ("Pow(","[\"^\","),(")","]")].foldl (fun str p => str.replace p.1 p.2) s

def integerNode (j : Json) : Read Int := do
  let [.str "n", v] := (← j.getArr?).toList | throw "integer node expected"
  v.getInt?

def sExpr : Nat → Json → Read Poly
  | 0, _ => .error "s expression too deep"
  | n+1, j => do
    match j with
    | .str "k" => pure (var 4)
    | .str "s" => pure (var 5)
    | _ =>
      match (← j.getArr?).toList with
      | [.str "n", _] => pure (cn (← integerNode j))
      | [.str "^", b, e] =>
        let m ← integerNode e
        if m < 0 then throw "negative exponent"
        pure ((← sExpr n b)^m.toNat)
      | .str "+" :: xs => pure ((← xs.mapM (sExpr n)).foldl (· + ·) 0)
      | .str "*" :: xs => pure ((← xs.mapM (sExpr n)).foldl (· * ·) 1)
      | _ => throw "unsupported s node"

def readS : Read (List Poly) := do
  let ls := lines sSource
  unless ls.length = 7 do throw "s file length"
  ls.zipIdx.mapM fun (line,i) => do
    let [q,r] := line.splitOn " = " | throw "malformed s file"
    unless q = "Q" ++ toString i do throw "s index"
    pure (← sExpr 64 (← sTree r)).reduce

def exps (n : Nat) : List Exps :=
  (List.range (n+1)).flatMap fun a =>
  (List.range (n-a+1)).flatMap fun b =>
  (List.range (n-a-b+1)).map fun c => ⟨a,b,c,n-a-b-c,0,0⟩

def vector (base : Exps) (row : Json) (swap : Bool) : Read (List Term) := do
  let mut ts : List Term := []
  for (c,i) in (← row.getArr?).toList.zipIdx do
    let z ← c.getInt?
    if z != 0 then
      let idx := if swap then {base with k := i} else {base with u := i}
      ts := (idx, z) :: ts
  return ts

def matrix (base : Exps) (block : Json) (swap : Bool) : Read (List Term) := do
  let mut ts : List Term := []
  for (row,i) in (← block.getArr?).toList.zipIdx do
    let idx := if swap then {base with u := i} else {base with k := i}
    ts := (← vector idx row swap) ++ ts
  return ts

structure Fields where
  f : Poly
  g : Poly
  h : Poly
  j : Poly
  deriving Inhabited

/-- Ascending lexicographic order within the four homogeneous blocks.
Only this decoder knows about the compact column format. -/
def readCert (raw : String) (degree count : Nat) (cy : Bool) : Read Fields := do
  let j ← Json.parse raw
  let cols := (← (← j.getObjVal? "cols").getArr?).toList
  let coefs := (← (← j.getObjVal? "coefs").getArr?).toList
  unless cols.length = count ∧ coefs.length = count do throw "block count"
  let scale ← (← j.getObjVal? (if cy then "d" else "scale")).getInt?
  unless scale = (if cy then 5 else 1) do throw "wrong scale"
  let basis := [degree,degree,degree-1,degree-1].zipIdx.flatMap fun (n,i) =>
    (exps n).map fun m => (i,m)
  let mut F : Array (List Term) := #[[],[],[],[]]
  for (col,block) in cols.zip coefs do
    let some (i,m) := basis[← col.getNat?]? | throw "invalid column"
    let ts ← if cy then vector m block false else matrix m block false
    F := F.modify i (ts ++ ·)
  return ⟨⟨F[0]!⟩, ⟨F[1]!⟩, ⟨F[2]!⟩, ⟨F[3]!⟩⟩

def readShift (raw : String) : Read (List Poly) := do
  let ps := (← (← Json.parse raw).getArr?).toList
  unless ps.length = 7 do throw "shift length"
  ps.mapM fun block => do return ⟨← matrix Exps.zero block true⟩

def mainData := readCert mSource 4 54 false
def upData := readCert upSource 5 73 false
def downData := readCert dnSource 4 51 false
def flatData := readCert cySource 3 35 true

def ok {α} : Read α → Bool
  | .ok _ => true
  | .error _ => false

def parsed : Bool := ok readU && ok readS && ok mainData && ok upData &&
  ok downData && ok flatData && ok (readShift upShift) && ok (readShift dnShift)

def value {α} [Inhabited α] : Read α → α
  | .ok a => a
  | .error _ => default

def P := value readU
def Q := value readS
def up := value (readShift upShift)
def dn := value (readShift dnShift)
def mainF := value mainData
def upF := value upData
def downF := value downData
def flatF := value flatData
end Cue.Input

import Cue.PackedCheck
import Cue.InputSource
import Lean.Elab.Tactic

/-!
# Reification of the input data

The parsers are used at elaboration time. The output of each tactic below
is a *term* consisting of lists of numerals and constructor applications.
It has no proof arguments supplied by the parser. In particular there is
no asserted equation involving the implementation of JSON parsing.
The input module checks the reconstructed lists against the files.
-/
namespace Cue.Packed

structure Fields where
  f : Witness
  g : Witness
  h : Witness
  j : Witness

def Fields.initial (v : Fields) : Input.Fields := ⟨v.f.p, v.g.p, v.h.p, v.j.p⟩

namespace Reify
open Lean Elab Tactic

def component (m : Exps) : Exps := {m with k := 0, u := 0}

def cell (t : Cue.Term) : Cell := (t.1.k,t.1.u,t.2)

def splitBlocks : List Cue.Term → List (Exps × List Cell)
  | [] => []
  | t :: ts =>
    let m := component t.1
    match splitBlocks ts with
    | [] => [(m,[cell t])]
    | (x,c) :: xs =>
      if x = m then (m,cell t :: c) :: xs else (m,[cell t]) :: (x,c) :: xs

def read {α : Type} : Input.Read α → TacticM α
  | .ok a => pure a
  | .error e => throwError "input error: {e}"

def part (x : Expr) : TacticM Expr := do
  Lean.Meta.mkAuxDefinitionFor (← mkAuxDeclName `block) x

def table (raw : Input.Read (List Poly)) : TacticM Unit := do
  let ps ← read raw
  unless ps.all (fun p => p.terms.all (fun t => component t.1 == Exps.zero)) do
    throwError "expected a polynomial in the two parameters"
  let rows ← ps.mapM fun p => part (toExpr (p.terms.map cell))
  closeMainGoal `table (← Lean.Meta.mkListLit (toTypeExpr (List Cell)) rows)

def block (p : Poly) : TacticM Expr := do
  let xs ← (splitBlocks p.terms).mapM fun (m,l) =>
    part <| mkApp5 (mkConst ``Witness.column) (mkNatLit m.a) (mkNatLit m.b)
      (mkNatLit m.c) (mkNatLit m.d) (toExpr l)
  return match xs with
  | [] => mkApp (mkConst ``Witness.params) (toExpr ([] : List Cell))
  | x :: rest => rest.foldl (mkApp2 (mkConst ``Witness.add)) x

def field (raw : Input.Read Input.Fields) : TacticM Unit := do
  let v ← read raw
  closeMainGoal `field <| mkApp4 (mkConst ``Fields.mk) (← block v.f) (← block v.g) (← block v.h) (← block v.j)

end Reify

def sameTable (ps : List Poly) (raw : Input.Read (List Poly)) : Bool :=
  match raw with
  | .ok xs => ps.map Poly.terms == xs.map Poly.terms
  | .error _ => false

def sameFields (v : Input.Fields) (raw : Input.Read Input.Fields) : Bool :=
  match raw with
  | .ok x => [v.f,v.g,v.h,v.j].map Poly.terms == [x.f,x.g,x.h,x.j].map Poly.terms
  | .error _ => false

end Cue.Packed

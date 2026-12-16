import Cue.DualPoly

/-!
# A radius-free Bernstein relation

With d = (u−1) A₅(k,u), L the equation at k−1 and
r = (u−1)³ A₅(k,u)⁶, write Lᵗ(r h) = ∑ Cⱼ θʲh.
The certificate checks Cⱼ = d Qⱼ for j > 0, and
C₀ Y + d Z = b(k). The last polynomial is nonzero at 5.
All equalities are over the integer polynomial ring.
-/
namespace Cue.DescentData
open Poly Input DualPoly

def source := include_str "../descent/certificate.json"
def parse : Read (List Poly) := do
  let ps := (← (← Lean.Json.parse source).getArr?).toList
  unless ps.length = 11 do throw "wrong certificate size"
  ps.mapM fun block => do return ⟨← matrix Exps.zero block true⟩

def data := value parse
def d := data[0]!
def r := data[1]!
def Y := data[3]!
def Z := data[4]!
def Q (j : ℕ) : Poly := if j = 0 then 0 else data[j+4]!

/-- The only scalar denominator introduced by elimination. Constructing
it independently of u is important to the distributional argument. -/
def terms := data[2]!.terms
def univar (l : List Term) := (l.map fun t => cn t.2 * Period.k^t.1.k).foldr (· + ·) 0
def b := univar terms

def intVal (l : List Term) : ℤ := (l.map fun t => t.2 * (5:ℤ)^t.1.k).sum

theorem valid : ok parse = true ∧ intVal terms ≠ 0 := by native_decide

def den := -4 * Period.k^2 * (2*Period.k+7)

theorem denominator : dn[0]!.denote = (den * Period.u^2 * d).denote :=
  Poly.sound _ _ (by native_decide)

theorem bezout : (column r 0 * Y + d * Z).denote = b.denote :=
  Poly.sound _ _ (by native_decide)

private theorem check_cols :
    ∀ i : Fin 6, check (column r (i.val+1)) (d * Q (i.val+1)) = true := by
  native_decide

theorem cols (i : ℕ) (hi : i ∈ Finset.range 7) (h : i ≠ 0) :
    (column r i).denote = (d * Q i).denote := by
  cases i with
  | zero => contradiction
  | succ j => exact Poly.sound _ _ (check_cols ⟨j, by simp at hi; omega⟩)

noncomputable section
open Lowering

theorem scalar (k : ℂ) (t : ℝ) : coeff k b t = coeff k b 0 := by
  unfold b univar
  induction terms with
  | nil => simp [coeff, Period.nat_0]
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons, coeff_add, coeff_add, ih, coeff_mul, coeff_mul]
    have hp (x : ℝ) : coeff k (Period.k^a.1.k) x = k^a.1.k := by
      simp [coeff, Period.atPoint, Period.k, Gauge.coordinates]
    rw [hp t, hp 0]
    simp [coeff, Period.atPoint]

theorem at_five : coeff 5 b 0 ≠ 0 := by
  have hh (l : List Term) : coeff 5 (univar l) 0 = (intVal l : ℂ) := by
    unfold univar intVal
    induction l with
    | nil => simp [coeff, Period.nat_0]
    | cons a l ih =>
      rw [List.map_cons, List.foldr_cons, coeff_add, ih, coeff_mul, List.map_cons, List.sum_cons]
      simp [coeff, Period.atPoint, Period.k, Gauge.coordinates]
  rw [b,hh]
  exact Int.cast_ne_zero.mpr valid.2
end

end Cue.DescentData

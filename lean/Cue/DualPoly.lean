import Cue.Lowering

/-!
# Polynomial adjoints on the logarithmic radius

The upper parameter is k and the differential equation used for
elimination is the one at k−1. All coefficient identities below
refer to the data read by Cue.Input.
-/
namespace Cue.DualPoly
open Poly Input

def lowerTerm (t : Term) : Poly :=
  (⟨[({t.1 with k := 0}, t.2)]⟩ : Poly) * (Period.k - 1)^t.1.k

def lower (q : Poly) : Poly := ((q.terms.map lowerTerm).foldr (· + ·) 0).reduce

def theta (p : Poly) := Period.u * diff 5 p
def entry (r : Poly) (i j : ℕ) :=
  ((-1 : Poly)^i * cn (i.choose j)) * (theta^[i-j] (lower P[i]! * r))

def column (r : Poly) (j : ℕ) :=
  (((List.range 7).map fun i => entry r i j).foldr (· + ·) 0).reduce

noncomputable section
open Lowering
open MvPolynomial hiding coeff
open scoped ContDiff

theorem coeff_mul (k : ℂ) (p q : Poly) (t : ℝ) :
    coeff k (p*q) t = coeff k p t * coeff k q t := by simp [coeff]
theorem coeff_add (k : ℂ) (p q : Poly) (t : ℝ) :
    coeff k (p+q) t = coeff k p t + coeff k q t := by simp [coeff]

private theorem eval_term (k : ℂ) (t : ℝ) (m : Exps) (z : ℤ) :
    Period.atPoint (Gauge.coordinates k (Complex.exp t)) (denT (m,z)) =
      (z : ℂ) * (0^m.a * (0^m.b * (0^m.c * (0^m.d * (k^m.k * (Complex.exp t)^m.u))))) := by
  rw [denT, Period.atPoint, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_succ, Exps.get, Gauge.coordinates]

private theorem lower_term (k : ℂ) (t : ℝ) (m : Exps) (z : ℤ) :
    coeff k (lowerTerm (m,z)) t =
      Period.atPoint (Gauge.coordinates (k-1) (Complex.exp t)) (denT (m,z)) := by
  rw [lowerTerm, coeff_mul]
  have hk : Period.atPoint (Gauge.coordinates k (Complex.exp t)) Period.k.denote = k := by
    rw [Period.k, denote_var, Period.atPoint, eval₂Hom_X']; simp [Gauge.coordinates]
  unfold coeff
  simp only [denote_pow, denote_sub, Period.nat_1, map_pow, map_sub, map_one, hk]
  rw [denote, denL_cons, denL_nil, add_zero, eval_term, eval_term]
  simp only [pow_zero]
  ring

theorem coeff_lower (k : ℂ) (q : Poly) (t : ℝ) :
    coeff k (lower q) t = coeff (k-1) q t := by
  obtain ⟨l⟩ := q
  unfold lower
  simp only [coeff, denote_reduce]
  induction l with
  | nil => simp [Period.nat_0, show (⟨[]⟩ : Poly).denote = 0 from denL_nil]
  | cons h l ih =>
    obtain ⟨m,z⟩ := h
    simp only [List.map_cons, List.foldr_cons, denote_add, map_add, ih]
    have he := lower_term k t m z
    unfold coeff at he
    rw [he]
    simp only [denote, denL_cons, map_add]

def val (k : ℂ) (f : Ring6) (t : ℝ) := Period.atPoint (Gauge.coordinates k (Complex.exp t)) f

theorem diff_val (k : ℂ) (f : Ring6) (t : ℝ) :
    HasDerivAt (val k f) (Complex.exp t * val k (pderiv 5 f) t) t := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    unfold val
    simp only [pderiv_C, map_zero, mul_zero, Period.atPoint, eval₂Hom_C]
    exact hasDerivAt_const t (↑c : ℂ)
  | add f g hf hg =>
    unfold val at *
    simpa only [map_add, mul_add] using hf.add hg
  | mul_X f m hf =>
    have hx (t : ℝ) : val k (X m) t = Gauge.coordinates k (Complex.exp t) m :=
      MvPolynomial.eval₂_X _ _ _
    have hd : HasDerivAt (val k (X m)) (Complex.exp t * val k (pderiv 5 (X m)) t) t := by
      rw [funext hx]
      by_cases h : m = 5
      · subst m
        simp only [Gauge.coordinates, Function.update_self, pderiv_X_self, val, map_one, mul_one]
        simpa using (Complex.hasDerivAt_exp (t:ℂ)).comp_ofReal
      · simp only [Gauge.coordinates, Function.update_of_ne h, pderiv_X_of_ne h,
          val, map_zero, mul_zero]
        exact hasDerivAt_const _ _
    unfold val at *
    simp only [pderiv_mul, map_add, map_mul]
    convert hf.mul hd using 1
    ring

theorem coeff_theta (k : ℂ) (q : Poly) : deriv (coeff k q) = coeff k (theta q) := by
  funext t
  rw [show coeff k q = val k q.denote from rfl, (diff_val _ _ _).deriv]
  have he : coeff k Period.u t = Complex.exp t := by
    rw [coeff, Period.u, denote_var, Period.atPoint, eval₂Hom_X']; simp [Gauge.coordinates]
  rw [theta, coeff_mul, he, coeff, denote_diff]; rfl

theorem iter_coeff (k : ℂ) (q : Poly) (n : ℕ) :
    iteratedDeriv n (coeff k q) = coeff k (theta^[n] q) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, coeff_theta, Function.iterate_succ_apply']

theorem smooth (k : ℂ) (q : Poly) : ContDiff ℝ ∞ (coeff k q) := by
  apply contDiff_iff_iteratedDeriv.mpr
  constructor
  · intro n _
    rw [iter_coeff]
    exact (show Differentiable ℝ _ from fun t => (diff_val k (theta^[n] q).denote t).differentiableAt).continuous
  · intro n _
    rw [iter_coeff]
    exact fun t => (diff_val k (theta^[n] q).denote t).differentiableAt

theorem entry_eval (k : ℂ) (r : Poly) (i j : ℕ) (t : ℝ) :
    coeff k (entry r i j) t = (-1:ℂ)^i * i.choose j *
      iteratedDeriv (i-j) (fun x : ℝ => Gauge.p (k-1) i (Complex.exp x) * coeff k r x) t := by
  have he : (fun x : ℝ => Gauge.p (k-1) i (Complex.exp x) * coeff k r x) =
      coeff k (lower P[i]! * r) := by
    funext x
    rw [coeff_mul, coeff_lower]; rfl
  rw [he, iter_coeff, entry, coeff_mul, coeff_mul]
  simp only [coeff, denote_pow, denote_neg, Period.nat_1, map_pow, map_neg, map_one, denote_cn,
    Period.atPoint, eval₂Hom_C, Int.coe_castRingHom, Int.cast_natCast]

private theorem fold (k : ℂ) (t : ℝ) (f : ℕ → Poly) (l : List ℕ) :
    coeff k ((l.map f).foldr (· + ·) 0) t = (l.map (fun i => coeff k (f i) t)).sum := by
  induction l with
  | nil => simp [coeff,Period.nat_0]
  | cons a l ih => rw [List.map_cons, List.foldr_cons, coeff_add, ih, List.map_cons, List.sum_cons]

theorem column_eval (k : ℂ) (r : Poly) (j : ℕ) (t : ℝ) :
    coeff k (column r j) t =
      ∑ i ∈ Finset.range 7, (-1:ℂ)^i * i.choose j *
      iteratedDeriv (i-j) (fun x : ℝ => Gauge.p (k-1) i (Complex.exp x) * coeff k r x) t := by
  have hr (q : Poly) : coeff k q.reduce t = coeff k q t := by simp [coeff]
  rw [column, hr, fold]
  simp only [entry_eval]
  have eqr : (List.range 7).toFinset = Finset.range 7 := by ext; simp
  rw [← List.sum_toFinset _ List.nodup_range, eqr]

end

end Cue.DualPoly

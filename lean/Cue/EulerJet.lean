import Cue.Cube
import Cue.Velocity
import Cue.Gauge

/-!
# The six Euler derivatives of the moving Weyl integral

On the logarithmic chart, ordinary differentiation of an integral of
the j-th jet gives the integral of the next fixed-root jet. This is
the combination of the full angular cancellation with the explicit
chain rule. The identity includes the zero locus.
-/

noncomputable section
namespace Cue.Torus
open ZeroLocus MeasureTheory Finset

variable {k : ℂ} {j : ℕ}

/-- Differentiation of an integrated Euler jet, before introducing any
operator coefficients. -/
theorem euler_step (hk : 3 < k.re) (hj : j ≤ 5) (t : ℝ) :
    HasDerivAt (integrate (jet k j (Period.q 1 Period.k j).denote))
      (integrate (jet k (j+1) (Period.q 1 Period.k (j+1)).denote) t) t := by
  have he : fixed (jet k j (Period.q 1 Period.k j).denote) =
      jet k (j+1) (Period.q 1 Period.k (j+1)).denote :=
    funext (Velocity.hold_jet hk hj)
  rw [← he]
  exact jet_fixed_derivative hk hj _ t

/-- All six derivatives, valid also at the two critical parameter values. -/
theorem euler_integral (hk : 3 < k.re) (hj : j ≤ 6) (t : ℝ) :
    iteratedDeriv j (integrate (weight k)) t =
      integrate (jet k j (Period.q 1 Period.k j).denote) t := by
  induction j generalizing t with
  | zero =>
    have he : jet k 0 (Period.q 1 Period.k 0).denote = weight k := by
      funext p
      simp [jet, Period.q]
    rw [iteratedDeriv_zero, he]
  | succ j ih =>
    rw [iteratedDeriv_succ, funext (ih (by omega))]
    exact (euler_step hk (by omega) t).deriv

/-- The left-hand side of the sixth-order equation is a single integral.
The argument takes the coefficients at the chosen value of t. -/
theorem euler_operator (hk : 3 < k.re) (C : ℕ → ℂ) (t : ℝ) :
    ∑ i ∈ range 7, C i * iteratedDeriv i (integrate (weight k)) t =
      integrate (fun p => ∑ i ∈ range 7,
        C i * jet k i (Period.q 1 Period.k i).denote p) t := by
  have hi (i : ℕ) (hi : i ∈ range 7) :
      IntegrableOn (fun a : Angles => C i * jet k i (Period.q 1 Period.k i).denote (t, a)) cube :=
    (angular_integrable cube_compact
      (jet_contDiff hk (show i ≤ 6 from Nat.le_of_lt_succ (mem_range.mp hi))
        (Period.q 1 Period.k i).denote).continuous t).const_mul (C i)
  simp only [integrate]
  rw [integral_finset_sum _ hi]
  refine sum_congr rfl fun i hi' => ?_
  rw [integral_const_mul, euler_integral hk (show i ≤ 6 from Nat.le_of_lt_succ (mem_range.mp hi'))]
  rfl

private theorem eval_term (k : ℂ) (p : Point) (m : Exps) (n : ℤ)
    (ha : m.a = 0) (hb : m.b = 0) (hc : m.c = 0) (hd : m.d = 0) :
    evalAt k p (Poly.denT (m,n)) =
      Period.atPoint (Gauge.coordinates k (u p)) (Poly.denT (m,n)) := by
  unfold evalAt Period.atPoint Poly.denT
  rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Exps.idx_apply]
  fin_cases i
  · change _ ^ m.a = _ ^ m.a
    rw [ha, pow_zero, pow_zero]
  · change _ ^ m.b = _ ^ m.b
    rw [hb, pow_zero, pow_zero]
  · change _ ^ m.c = _ ^ m.c
    rw [hc, pow_zero, pow_zero]
  · change _ ^ m.d = _ ^ m.d
    rw [hd, pow_zero, pow_zero]
  · rfl
  · rfl

private theorem eval_list (k : ℂ) (p : Point) (l : List Term)
    (h : ∀ t ∈ l, t.1.a = 0 ∧ t.1.b = 0 ∧ t.1.c = 0 ∧ t.1.d = 0) :
    evalAt k p (Poly.denL l) =
      Period.atPoint (Gauge.coordinates k (u p)) (Poly.denL l) := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨m,n⟩ := t
    obtain ⟨ha,hb,hc,hd⟩ := h (m,n) (List.mem_cons_self ..)
    rw [Poly.denL_cons, map_add, map_add, eval_term k p m n ha hb hc hd,
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

/-- The operator coefficient is independent of all three angles.
This uses the certified absence of the four homogeneous variables. -/
theorem eval_P (k : ℂ) (p : Point) (i : ℕ) (hi : i < 7) :
    evalAt k p Input.P[i]!.denote = Gauge.p k i (u p) := by
  have hlt : i < Input.P.length := by rwa [Certificates.degreeBounds.1]
  have hmem : Input.P[i]! ∈ Input.P := by
    rw [getElem!_pos Input.P i hlt]
    exact List.getElem_mem hlt
  apply eval_list
  intro t ht
  have hp := List.all_eq_true.mp Certificates.degreeBounds.2.2 _ (List.mem_append_left _ hmem)
  have h := List.all_eq_true.mp hp t ht
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The pulled-back polynomial right hand side, without excluding B = 0. -/
theorem jet_Y (hk : 3 < k.re) (p : Point) :
    jet k 6 Period.Y.denote p = ∑ i ∈ range 7,
      Gauge.p k i (u p) * jet k i (Period.q 1 Period.k i).denote p := by
  by_cases hb : B p = 0
  · have ha : A p = 0 := by
      rw [B_conj] at hb
      simpa using (mul_eq_zero.mp hb).resolve_left (e₃_ne p)
    have hk' : k ≠ 0 := by intro h; norm_num [h] at hk
    simp [jet, weight, ha, Complex.zero_cpow hk']
  simp only [jet, Period.Y, Period.weighted_sum, Period.nat_1, one_mul, map_sum, map_mul,
    map_pow, eval_B, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ 6 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [eval_P k p i (mem_range.mp hi), pow_sub₀ _ hb hi']
  field_simp

/-- Identification of the Y-side of the polynomial certificate with
the differential operator on the actual integrated weight. -/
theorem integrated_Y (hk : 3 < k.re) (t : ℝ) :
    integrate (jet k 6 Period.Y.denote) t =
      ∑ i ∈ range 7, Gauge.p k i (Complex.exp t) *
        iteratedDeriv i (integrate (weight k)) t := by
  rw [euler_operator hk (fun i => Gauge.p k i (Complex.exp t)) t]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun a => jet_Y hk (t,a))

end Cue.Torus

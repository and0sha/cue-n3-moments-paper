import Cue.DownFlux

/-! The descending certificate on the physical angular integral.
The two unnormalised densities differ by A B / e₃. -/

noncomputable section
namespace Cue.Lowering
open ZeroLocus Angular FieldAlgebra FieldBridge Density Flux Input Torus MeasureTheory DownField
open scoped ComplexConjugate
set_option maxHeartbeats 3600000
local notation "qa" => (Poly.denote (Period.a downF))
local notation "qb" => (Poly.denote (Period.b downF))
local notation "qc" => (Poly.denote (Period.c downF))
local notation "qT" => (Poly.denote (Period.T downF))
local notation "qW" => (Poly.denote (Period.W downF))
local notation "qJ" => (Poly.denote (Period.J downF 9))
local notation "qX" => (Poly.denote (Period.X downF Period.B))



def coeff (k : ℂ) (q : Poly) (t : ℝ) := Period.atPoint (Gauge.coordinates k (Complex.exp t)) q.denote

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


set_option maxRecDepth 100000 in
theorem univariate : dn.length = 7 ∧ dn.all (fun q =>
    q.terms.all (fun t => t.1.a == 0 && t.1.b == 0 && t.1.c == 0 && t.1.d == 0)) = true := by
  decide +kernel

theorem coeff_eq (k : ℂ) (p : Point) {q : Poly} (h : q ∈ dn) :
    evalAt k p q.denote = coeff k q p.1 := by
  apply eval_list
  intro t ht
  have hh := List.all_eq_true.mp (List.all_eq_true.mp univariate.2 q h) t ht
  simpa only [Bool.and_eq_true,beq_iff_eq,and_assoc] using hh

theorem jet_U {k : ℂ} (hk : 3 < k.re) (p : Point) :
    jet k 5 U p = ∑ i ∈ Finset.range 6,
      coeff k dn.tail[i]! p.1 * jet k i (Period.q 1 Period.k i).denote p := by
  by_cases hb : B p = 0
  · have ha : A p = 0 := by
      rw [B_conj] at hb
      simpa using (mul_eq_zero.mp hb).resolve_left (e₃_ne p)
    have hk' : k ≠ 0 := by intro h; norm_num [h] at hk
    simp [jet, weight, ha, Complex.zero_cpow hk']
  simp only [jet, U, Period.weighted_sum, Period.nat_1, one_mul, map_sum, map_mul,
    map_pow, eval_B, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ 5 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hmem : dn.tail[i]! ∈ dn := by
    have hlt : i < dn.tail.length := by rw [List.length_tail, univariate.1]; omega
    rw [getElem!_pos dn.tail i hlt]
    exact List.mem_of_mem_tail (List.getElem_mem hlt)
  rw [coeff_eq k p hmem, pow_sub₀ _ hb hi']
  field_simp

theorem integrated_U {k : ℂ} (hk : 3 < k.re) (t : ℝ) :
    integrate (jet k 5 U) t =
      ∑ i ∈ Finset.range 6, coeff k dn.tail[i]! t *
        iteratedDeriv i (integrate (weight k)) t := by
  have hi (i : ℕ) (h : i ∈ Finset.range 6) :
      IntegrableOn (fun a : Angles => coeff k dn.tail[i]! t *
        jet k i (Period.q 1 Period.k i).denote (t, a)) cube :=
    (angular_integrable cube_compact
      (jet_contDiff hk (show i ≤ 6 from (Finset.mem_range.mp h).le)
        (Period.q 1 Period.k i).denote).continuous t).const_mul _
  simp only [integrate,jet_U hk]
  rw [integral_finset_sum _ hi]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [integral_const_mul, euler_integral hk (Finset.mem_range.mp hi').le]
  rfl

open DownFlux

theorem factor {k : ℂ} (hk : 3 < (k-1).re) (p : Point) :
    divergence k p =
      jet (k-1) 6 1 p * B p ^ 2 / e₃ p * dm k *
      (A p * evalAt k p U - 9 * evalAt k p dn[0]!.denote * e₃ p * B p^4) := by
  have hd := Density.derivative hk p _ _ _ _ _ _ (field_delta k p) (field_e k p) (field_A k p)
  change fieldV k p (jet (k-1) 5 1) = _ + (k-1-5) * jet (k-1) 6 1 p * fieldV k p B at hd
  rw [DownFlux.product_rule hk, hd, field_B, Stokes.cancel_B hk, mul_assoc _ (dm k), ← cert]
  have he := D_field k p
  unfold DownFlux.D at he ⊢
  field_simp [e₃_ne p]
  linear_combination jet (k-1) 6 1 p * B p * he

theorem pointwise {k : ℂ} (hk : 3 < (k-1).re) (p : Point) :
    divergence k p =
      dm k * (jet k 5 U p - 9 * coeff k dn[0]! p.1 * weight (k-1) p) := by
  have hmem : dn[0]! ∈ dn := by
    have h : 0 < dn.length := by rw [univariate.1]; norm_num
    rw [getElem!_pos dn 0 h]
    exact List.getElem_mem h
  rw [factor hk, ← coeff_eq k p hmem]
  by_cases ha : A p = 0
  · have hk₁ : k-1 ≠ 0 := by intro e; norm_num [e] at hk
    have hk₂ : k ≠ 0 := by intro e; norm_num [e] at hk
    simp [jet,weight,ha,Complex.zero_cpow hk₁,Complex.zero_cpow hk₂]
  have hc : conj (A p) ≠ 0 := by simpa
  have hpow : (A p * conj (A p))^k = (A p * conj (A p))^(k-1) * (A p * conj (A p)) := by
    rw [Complex.cpow_sub _ _ (mul_ne_zero ha hc), Complex.cpow_one, div_mul_cancel₀ _ (mul_ne_zero ha hc)]
  simp only [jet,weight,map_one,B_conj,hpow]
  field_simp [e₃_ne p]

theorem shift {k : ℂ} (hk : 3 < (k-1).re) (t : ℝ) :
    9 * dm k * coeff k dn[0]! t * integrate (weight (k-1)) t =
      dm k * ∑ i ∈ Finset.range 6, coeff k dn.tail[i]! t *
        iteratedDeriv i (integrate (weight k)) t := by
  have hk' : 3 < k.re := by simp only [Complex.sub_re, Complex.one_re] at hk; linarith
  rw [← integrated_U hk']
  have hi := angular_integrable cube_compact (jet_contDiff hk' (by decide : 5 ≤ 6) U).continuous t
  have hj := angular_integrable cube_compact (weight_contDiff hk).continuous t
  have h := DownFlux.integrated hk t
  simp only [integrate, pointwise hk] at h
  rw [integral_const_mul, integral_sub hi (hj.const_mul _), integral_const_mul] at h
  unfold integrate
  linear_combination -h

end Cue.Lowering

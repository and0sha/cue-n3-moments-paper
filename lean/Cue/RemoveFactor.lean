import Cue.EulerJet

/-!
# Removal of the polynomial scalar in the moment equation

The factor d vanishes at u = 5 and, within Re k > 3, at k = 4.
First remove the exceptional radius at each nonexceptional k by continuity
in log u. Next approach 4 along 4 + v². Splitting off an exponent 7/2
makes continuity of the integrated sixth jet transparent at every zero.
-/

noncomputable section
namespace Cue.Torus

open ZeroLocus Complex Filter
open scoped Topology

theorem eval_d (k : ℂ) (p : Point) :
    evalAt k p Period.d.denote = (u p - 5)^2 * (k+1) * (k+2) * (k-2) * (k-3) * (k-4) := by
  simp only [Period.d, Period.k, Period.u, Poly.denote_mul, Poly.denote_sub, Poly.denote_add,
    Poly.denote_pow, Poly.denote_var, Period.nat_1, Period.nat_2, Period.nat_3, Period.nat_4,
    Period.nat_5, evalAt, Period.atPoint, map_pow, map_mul, map_sub, map_add,
    MvPolynomial.eval₂Hom_X', map_ofNat, map_one]
  rfl

theorem eval_d_ne {k : ℂ} (hk : 3 < k.re) (hk4 : k ≠ 4) {p : Point} (hu : u p ≠ 5) :
    evalAt k p Period.d.denote ≠ 0 := by
  rw [eval_d]
  have h₁ : k+1 ≠ 0 := by
    intro h
    have he := congrArg re h
    norm_num at he
    linarith
  have h₂ : k+2 ≠ 0 := by
    intro h
    have he := congrArg re h
    norm_num at he
    linarith
  have h₃ : k-2 ≠ 0 := by
    intro h
    have he := congrArg re h
    norm_num at he
    linarith
  have h₄ : k-3 ≠ 0 := by
    intro h
    have he := congrArg re h
    norm_num at he
    linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (sub_ne_zero.mpr hu)) h₁) h₂) h₃) h₄) (sub_ne_zero.mpr hk4)

private theorem fill_point {f : ℝ → ℂ} (hf : Continuous f) (x : ℝ)
    (h : ∀ y, y ≠ x → f y = 0) : f x = 0 := by
  apply tendsto_nhds_unique ((hf.tendsto x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ)))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (h y hy).symm

/-- Removing the exceptional radius. -/
theorem remove_radius {k : ℂ} (hk : 3 < k.re) (hk4 : k ≠ 4) {f : ℝ → ℂ}
    (hf : Continuous f) (h : ∀ t, evalAt k (t,0) Period.d.denote * f t = 0) (t : ℝ) :
    f t = 0 := by
  have hz (z : ℝ) (hu : u (z,0) ≠ 5) := (mul_eq_zero.mp (h z)).resolve_left (eval_d_ne hk hk4 hu)
  by_cases ht : u (t,0) = 5
  · apply fill_point hf t
    intro y hy
    apply hz
    intro he
    apply hy
    apply Real.exp_injective
    apply ofReal_injective
    rw [ofReal_exp, ofReal_exp]
    exact he.trans ht.symm
  · exact hz t ht

private theorem continuous_eval_curve {K : Point → ℂ} (hK : Continuous K)
    {r : Point → Point} (hr : Continuous r) (q : Ring6) :
    Continuous (fun p => evalAt (K p) (r p) q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [evalAt, Period.atPoint, MvPolynomial.eval₂Hom_C]
    exact continuous_const
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X a m ha =>
    have h (p : Point) : evalAt (K p) (r p) (MvPolynomial.X m) = coordinates (K p) (r p) m :=
      MvPolynomial.eval₂_X _ _ _
    simp only [map_mul, h]
    apply ha.mul
    fin_cases m
    · exact continuous_const
    · exact (smooth_e₁ (n := 1)).continuous.comp hr
    · exact (smooth_e₂ (n := 1)).continuous.comp hr
    · exact (smooth_e₃ (n := 1)).continuous.comp hr
    · exact hK
    · exact (smooth_u (n := 1)).continuous.comp hr

private theorem split_kernel (j : ℕ) (k b z : ℂ) (hb : 0 < b.re) (hk : b.re < k.re) :
    kernel k 0 j z = kernel b 0 j z * (normSq z : ℂ) ^ (k-b) := by
  by_cases hz : z = 0
  · rw [hz, kernel_zero (hb.trans hk), kernel_zero hb, zero_mul]
  have he : (normSq z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (normSq_pos.mpr hz).ne'
  have h : (normSq z : ℂ) ^ k = (normSq z : ℂ) ^ b * (normSq z : ℂ) ^ (k-b) := by
    rw [← cpow_add _ _ he, add_sub_cancel]
  simp only [kernel, mul_conj, h, div_eq_mul_inv]
  ring

/-- A continuous parameter curve whose real part stays above any common
lower bound b > 3. The integrand is jointly continuous on every compact
curve segment times the cube, with no exclusion of the zero set. -/
theorem jet_curve_continuous {K : ℝ → ℂ} (hK : Continuous K)
    {b : ℂ} (hb : 3 < b.re) (hk : ∀ v, b.re < (K v).re)
    {j : ℕ} (hj : j ≤ 6) (q : Ring6) (t : ℝ) :
    Continuous (fun v => integrate (jet (K v) j q) t) := by
  let r : Point → Point := fun p => (t, p.2)
  have hr : Continuous r := continuous_const.prodMk continuous_snd
  have hA := (smooth_A (n := 1)).continuous.comp hr
  have hc : Continuous (fun p : Point => (normSq (A (r p)) : ℂ) ^ (K p.1 - b)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : 0 < (K p.1 - b).re := by rw [sub_re]; exact sub_pos.mpr (hk p.1)
    exact (continuousAt_ofReal_cpow (normSq (A (r p))) (K p.1 - b) (.inl hp)).comp
      (f := fun p : Point => (normSq (A (r p)), K p.1 - b))
      (((continuous_normSq.comp hA).prodMk
        ((hK.comp continuous_fst).sub continuous_const)).continuousAt)
  have hf : Continuous (fun p : Point => jet (K p.1) j q (r p)) := by
    simp only [regular_form, split_kernel j _ b _ (by linarith : 0 < b.re) (hk _)]
    exact ((((smooth_Δ (n := 1)).continuous.comp hr).pow 2).mul
      (continuous_eval_curve (hK.comp continuous_fst) hr q) |>.mul
      ((((smooth_e₃ (n := 1)).continuous.comp hr).pow _).inv₀
        (fun p => pow_ne_zero _ (e₃_ne (r p))))).mul
      (((kernel_six hb hj).continuous.comp hA).mul hc)
  exact continuous_integral cube_compact hf

/-- Continuity along the exceptional parameter suffices. This statement
cancels d before any analytic continuation argument in k. -/
theorem remove_factor
    (h : ∀ k : ℂ, 3 < k.re → ∀ t : ℝ, evalAt k (t,0) Period.d.denote *
      integrate (jet k 6 Period.Y.denote) t = 0)
    (k : ℂ) (hk : 3 < k.re) (t : ℝ) :
    ∑ i ∈ Finset.range 7, Gauge.p k i (Complex.exp t) *
      iteratedDeriv i (integrate (weight k)) t = 0 := by
  rw [← integrated_Y hk]
  have aux (z : ℂ) (hz : 3 < z.re) (hne : z ≠ 4) :
      integrate (jet z 6 Period.Y.denote) t = 0 :=
    remove_radius hz hne (jet_integral_contDiff hz le_rfl Period.Y.denote).continuous (h z hz) t
  by_cases he : k = 4
  · subst k
    let K : ℝ → ℂ := fun v => 4 + ((v ^ 2 : ℝ) : ℂ)
    have hc : Continuous K := by unfold K; fun_prop
    have hK (v : ℝ) : (7 / 2 : ℂ).re < (K v).re := by
      unfold K
      rw [add_re, ofReal_re]
      norm_num
      linarith [sq_nonneg v]
    have hv : Continuous (fun v => integrate (jet (K v) 6 Period.Y.denote) t) :=
      jet_curve_continuous hc (by norm_num) hK le_rfl _ _
    have h₀ : K 0 = 4 := by simp [K]
    rw [← h₀]
    apply fill_point hv 0
    intro v hv'
    apply aux (K v) (lt_trans (show 3 < (7 / 2 : ℂ).re by norm_num) (hK v))
    simpa [K] using hv'
  · exact aux k hk he

end Cue.Torus

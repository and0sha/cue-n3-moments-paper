import Cue.PairNextExpansion
import Cue.Cone

/-! # Normalization of the singular pair expansion -/
noncomputable section
namespace Cue.PairNextPhysical
open Set Filter Metric MeasureTheory PairChart PairNextChart PairNextJac
open PairNextMoment PairNextTaylor PairNextExpansion Complex PairScaled
open scoped Topology ContDiff

variable {q₀ a t γ R : ℝ} {k w : ℂ}

theorem scale (hq : 0 < q₀) {y : ℝ} (hy : 0 < y) (w k : ℂ) :
    (q₀:ℂ)^2 * ((q₀*y:ℝ):ℂ)^(w-1) * ((q₀^2:ℝ):ℂ)^k =
      (q₀:ℂ)^(Cone.d w k) * (y:ℂ)^(w-1) := by
  have hn := ofReal_ne_zero.mpr hq.ne'
  have hx : ((q₀^2:ℝ):ℂ)^k = (q₀:ℂ)^(2*k) := by
    rw [sq,ofReal_mul,mul_cpow_ofReal_nonneg hq.le hq.le,two_mul,cpow_add _ _ hn]
  rw [hx,ofReal_mul,mul_cpow_ofReal_nonneg hq.le hy.le,cpow_sub _ _ hn,cpow_one,
    Cone.d,cpow_add _ _ hn,cpow_add _ _ hn,cpow_one]
  field_simp

/-- Exact normalization including the two-branch q Jacobian, the q²
scaling in the Mellin plane, and the Mellin weight. The constant
1/(6(2π)^3) and integration in q and γ are external. -/
theorem physical (k w : ℂ) (χ : Domain → ℂ) (x : ℂ)
    (ht : 0 < t) (hq : PairChart.q t = q₀) (hy : 0 < 1-x.re)
    (hr : 0 ≤ 1 + (-1)*(q₀*(1-x.re)))
    (hsep : root (-1) q₀ (1-x.re) ≠ unit γ)
    (hz : z a t γ = q₀*x.im) :
    let r := Real.sqrt (1 + (-1)*(q₀*(1-x.re)))
    χ ((γ,q₀),x) * (q₀:ℂ)^2 * ((q₀*(1-x.re):ℝ):ℂ)^(w-1) *
      ((PairWeight.density k r a t γ + PairWeight.density k r a (-t) γ) /
        ((deriv PairChart.q t : ℝ):ℂ)) =
      ((PairWeight.coeff * Real.sqrt q₀ : ℝ):ℂ) * (q₀:ℂ)^(Cone.d w k) *
        kernel k w χ γ q₀ x := by
  intro r
  have hp : 0 < q₀ := by rw [← hq,PairChart.q]; positivity
  have hd := density_formula k (d := 1) ht hr hsep hz (by simpa using hq)
  simp only [mul_one] at hd
  rw [hd]
  simp only [kernel,integrand,H,yPower,W,PairNextJac.pow,field]
  have hs := scale hp hy w k
  linear_combination
    (χ ((γ,q₀),x) * ((PairWeight.coeff * Real.sqrt q₀ : ℝ):ℂ) *
      PairSmooth.weight k (-1) γ (q₀*(1-x.re)) (q₀*x.im) q₀ *
      (((‖scaled (-1) γ q₀ (1-x.re) x.im 1‖^2:ℝ):ℂ)^k)) * hs

/-- The leading coefficient is the cutoff model with the exact chord
factor. The inverse-coordinate determinant is one on the zero face. -/
theorem leading {g : Domain → ℂ} (hc : Chart γ g R) (hγ : (1:ℂ) ≠ unit γ)
    (k w : ℂ) (χ : Domain → ℂ) :
    term (F g k χ) k R (γ,w) 0 =
      Chord.chordPower k γ * ∫ z in closedBall (0:ℂ) R,
        χ ((γ,0),z) * yPower w z * PairNextJac.pow k z := by
  rw [term,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  obtain ⟨hg,hj⟩ := hc.start z hz
  simp only [jet,Function.iterate_zero_apply,F,coord,envelope,H,hj,hg,at_zero hγ, ofReal_one]
  ring

/-- Uniform first-order convergence to the explicitly normalized
leading term at a fixed separated angle. -/
theorem first (hγ : (1:ℂ) ≠ unit γ) (hk : -1 < k.re) {K : Set ℂ} (hK : IsCompact K) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧
      ∀ χ : Domain → ℂ, ContDiff ℝ ∞ χ → (∀ p, χ p ≠ 0 → ‖p.2‖ ≤ r) →
      ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ w ∈ K, ∀ q ∈ Icc 0 δ,
        Integrable (kernel k w χ γ q) ∧
        ‖(∫ x, kernel k w χ γ q x) -
          Chord.chordPower k γ * ∫ z in closedBall (0:ℂ) R,
            χ ((γ,0),z) * yPower w z * PairNextJac.pow k z‖ ≤ M*q := by
  obtain ⟨g,R,r,ε,hc,hr,hε,ha⟩ := expansion hγ hk hK
  refine ⟨r,R,hr,hc.radius,fun χ hχ hs => ?_⟩
  obtain ⟨δ,M,hδ,hM,hp⟩ := ha χ hχ hs 1
  refine ⟨δ,M,hδ,hM,fun w hw q hq => ?_⟩
  have h := (hp γ (mem_closedBall_self hε.le) w hw).2 q hq
  simpa only [approx,Finset.sum_range_one,MixedTaylor.coeff,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,one_mul,pow_one,leading hc hγ] using h

end Cue.PairNextPhysical

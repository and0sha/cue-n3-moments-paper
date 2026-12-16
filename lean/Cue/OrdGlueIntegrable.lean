import Cue.OrdPoint
import Cue.WallBoundary

/-! # Absolute convergence of the angular integral near the wall

A single open interval containing one works simultaneously for an
entire closed half-plane strictly inside the strip of integrability.
At every radius in it the actual angular integral is holomorphic. -/
noncomputable section
namespace Cue.OrdGlueIntegrable
open OrdBase OrdIdentity OrdBoundary WallSmooth Torus WeylAE MeasureTheory Filter Set
open ZeroLocus hiding B D weight
open scoped Topology

variable {s b d : ℝ} {k : ℂ}

theorem lower (hb : -1 < b) (hb' : b < 0) :
    ∀ᶠ s : ℝ in 𝓝[<] (1:ℝ), IntegrableOn (weight b s) cube := by
  obtain ⟨d,hd,hd'⟩ := exists_between (show -b < 1 by linarith)
  have hp : 0 < d := by linarith
  have hn := BasisLead.uniform (BasisLift.compact _) (BasisLift.lower hp hd')
  filter_upwards [hn,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s hs ht hu
  have hl := half_pos (show 0 < s from hu)
  have hm := half_lt_self (show 0 < s from hu)
  apply BasisLift.integrable ht hp hd' hs (G := fun z => rhs (s/2) z s / scale (s/2) s)
    (fun _ hk => (analytic hl ⟨hm,ht⟩ hk).div analyticAt_const (scale_ne hm)) _ (by linarith) hb'.le
  intro z hz
  rw [div_eq_iff (scale_ne hm),start hl hm hz,coef]
  ring

theorem above (hs : s < 1) (hi : IntegrableOn (weight b s) cube) (hk : b < k.re) :
    IntegrableOn (weight k s) cube ∧ AnalyticAt ℂ (fun z => Physical.original z s) k := by
  have hz := ae_restrict_of_ae (s := cube) (BasisZero.angular hs)
  refine ⟨?_,analyticAt_const.mul (Haar.analytic_above cube_compact (WallTrace.continuous_slice s)
    (hz.mono fun _ h => .inl h) b hi hk)⟩
  have hc : Continuous (fun a => (B s a:ℂ)^(k-b)) := continuous_iff_continuousAt.mpr fun a =>
    (Complex.continuousAt_ofReal_cpow_const _ _
      (.inl (by rw [Complex.sub_re,Complex.ofReal_re];linarith : 0 < (k-b).re))).comp
      (f := B s) (WallTrace.continuous_slice s).continuousAt
  refine (IntegrableOn.continuousOn_mul hc.continuousOn hi cube_compact).congr ?_
  filter_upwards [hz] with a ha
  simp only [weight,← mul_assoc,← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha),
    sub_add_cancel]

theorem uniform (hb : -1 < b) :
    ∀ᶠ s : ℝ in 𝓝 (1:ℝ), ∀ k : ℂ, b ≤ k.re →
      IntegrableOn (weight k s) cube ∧ AnalyticAt ℂ (fun z => Physical.original z s) k := by
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hb (show (-1:ℝ)<0 by norm_num))
  obtain ⟨hcb,hc0⟩ := lt_min_iff.mp hc'
  filter_upwards [eventually_nhdsWithin_iff.mp (lower hc hc0)] with s hs k hk
  rcases lt_trichotomy s 1 with ht|ht|ht
  · exact above ht (hs ht) (hcb.trans_le hk)
  · subst s
    exact ⟨WallBoundary.integrable (hb.trans_le hk),WallBoundary.analytic (hb.trans_le hk)⟩
  · exact ⟨WallTrace.exterior k ht,analyticAt_const.mul (Haar.analytic_power
      (μ := volume) cube_compact (WallTrace.continuous_slice s)
      (smooth_D.continuous.continuousOn.integrableOn_compact cube_compact)
      (.inr fun a _ => (WallMonotone.pos a ht).ne'))⟩

theorem point (hk : -1 < k.re) :
    ∀ᶠ s : ℝ in 𝓝 (1:ℝ), IntegrableOn (weight k s) cube :=
  (uniform hk).mono fun _ h => (h k le_rfl).1

end Cue.OrdGlueIntegrable

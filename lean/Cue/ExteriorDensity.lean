import Cue.InteriorPairing
import Cue.HaarClassical

/-! # Exterior restriction of the global distribution

Regardless of the order of a pole on the full axis, the restriction to
s > 1 is represented by the entire matrix moment. -/
noncomputable section
namespace Cue.ExteriorDensity
open ZeroLocus Torus Complex Metric MeasureTheory Filter Set WeylAE DistributionAxis
  InteriorPairing DistributionOrder MatrixWeyl
open scoped Topology ContDiff

theorem base (s : ℝ) (hs : 1 < s) (a : Angles) : WeylAE.B s a ≠ 0 := by
  let p : Point := (-Real.log s,a)
  have hp : p.1 < 0 := neg_neg_of_pos (Real.log_pos hs)
  have he : Real.exp (-p.1) = s := by simp [p,Real.exp_log (by linarith : 0 < s)]
  have hh := Physical.weak_base p
  rw [he] at hh
  unfold WeylAE.B
  rw [← show ‖A p‖ ^ 2 * Real.exp (-2 * p.1) = ‖deriv (Physical.Λ a) (Real.sqrt s : ℂ)‖ ^ 2 from hh]
  exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (A_ne hp))) (Real.exp_ne_zero _)

theorem continuous_B : Continuous (Function.uncurry WeylAE.B) := by
  have ha : Continuous (fun p : Point => ((0,p.2) : Point)) :=
    continuous_const.prodMk continuous_snd
  have he₁ := (smooth_e₁ (n := 0)).continuous.comp ha
  have he₂ := (smooth_e₂ (n := 0)).continuous.comp ha
  have hz : Continuous (fun p : Point => (Real.sqrt p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_fst)
  change Continuous (fun p : Point => WeylAE.B p.1 p.2)
  simp only [WeylAE.B,Physical.deriv_norm,fun a z => (Physical.cubic_deriv a z).deriv]
  exact (((continuous_const.mul (hz.pow 2)).sub
    ((continuous_const.mul hz).mul he₁)).add he₂).norm.pow 2

theorem continuous_D : Continuous WeylAE.D :=
  Complex.continuous_ofReal.comp (((smooth_Δ (n := 0)).continuous.comp
    (continuous_const.prodMk continuous_id)).norm.pow 2)

theorem joint (k : ℂ) {s : ℝ} (hs : 1 < s) :
    ContinuousAt (Function.uncurry Physical.original) (k,s) := by
  let S := {p : ℂ × ℝ | 1 < p.2}
  let f (p : ℂ × ℝ) (a : Angles) := (WeylAE.B p.2 a:ℂ)^p.1 * WeylAE.D a
  have ho : IsOpen S := isOpen_lt continuous_const continuous_snd
  obtain ⟨d,hd,hi⟩ := nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (show (k,s) ∈ S from hs))
  have hf (p : ℂ × ℝ) (hp : p ∈ S) (a : Angles) :
      ContinuousAt (Function.uncurry f) (p,a) := by
    have hm : Continuous (fun x : (ℂ × ℝ) × Angles => (x.1.2,x.2)) :=
      continuous_fst.snd.prodMk continuous_snd
    have hb := (continuous_B.comp hm).prodMk continuous_fst.fst
    exact ((Complex.continuousAt_ofReal_cpow _ _ (Or.inr (base p.2 hp a))).comp
      (f := fun x : (ℂ × ℝ) × Angles => (WeylAE.B x.1.2 x.2,x.1.1)) (x := (p,a))
      hb.continuousAt).mul (continuous_D.comp continuous_snd).continuousAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ _).prod cube_compact).exists_bound_of_continuousOn
    (f := Function.uncurry f) (fun p hp => (hf p.1 (hi hp.1) p.2).continuousWithinAt)
  unfold Function.uncurry Physical.original
  apply ContinuousAt.mul continuousAt_const
  apply continuousAt_of_dominated (F := f) (bound := fun _ => C)
  · filter_upwards [ho.mem_nhds (show (k,s) ∈ S from hs)] with p hp
    have hc : Continuous (f p) := continuous_iff_continuousAt.mpr fun a =>
      (hf p hp a).comp (f := fun a => (p,a)) (continuous_const.prodMk continuous_id).continuousAt
    exact hc.aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds (k,s) hd] with p hp
    exact (ae_restrict_mem cube_compact.measurableSet).mono fun a ha => hC (p,a) ⟨hp,ha⟩
  · exact integrableOn_const cube_compact.measure_lt_top.ne
  · exact Eventually.of_forall fun a => (hf (k,s) hs a).comp (f := fun p => (p,a))
      (continuous_id.prodMk continuous_const).continuousAt

theorem at_s (s : ℝ) (hs : 1 < s) (z : ℂ) :
    AnalyticAt ℂ (fun k => Physical.original k s) z := by
  have hb : Continuous (WeylAE.B s) := by
    simpa only [WeylAE.B, MatrixWeyl.S] using MatrixWeyl.cs (Real.sqrt s)
  have hh : AnalyticAt ℂ (Haar.powerIntegral volume cube (WeylAE.B s) WeylAE.D) z :=
    Haar.analytic_power cube_compact hb
      (continuous_D.continuousOn.integrableOn_compact (μ := volume) cube_compact)
        (.inr fun a _ => base s hs a)
  have he := (analyticAt_const (v := (6 * (2 * (Real.pi : ℂ))^3)⁻¹)).mul hh
  unfold Physical.original
  exact he

theorem good : JetSlope.Good univ (Ioi 1) moment := by
  rw [MatrixWeyl.identity]
  exact ⟨fun s hs z _ => at_s s hs z,fun z _ _ hs => joint z hs⟩

variable {φ : Test} {a : ℂ} {m : ℕ} {r : ℝ} {H : DistributionDisk.Family axis}

theorem germ (hφ : tsupport φ ⊆ Ioi 1) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, M φ z = pair moment φ z := by
  have h : Meromorphic (pair moment φ) := fun z =>
    (InteriorPairing.analytic isOpen_univ good hφ (mem_univ z)).meromorphicAt
  apply HalfLine.unique (win φ).pos (win φ).le φ.contDiff (win φ).incl h _ a |>.mono
  · exact fun _ he => he.symm
  · intro z _
    rw [identity]
    rfl

theorem value (hφ : tsupport φ ⊆ Ioi 1) (ha : Regular M a) :
    DistributionOrder.value M a φ = ∫ s, moment a s * φ s := by
  obtain ⟨G,ρ,h⟩ := ha
  rw [DistributionOrder.eval h]
  exact h.compare (G := fun ψ => pair moment ψ) φ
    (InteriorPairing.analytic isOpen_univ good hφ (mem_univ a))
      ((germ hφ a).mono fun _ he => by rw [pow_zero,one_mul]; exact he.symm)

theorem leading (hφ : tsupport φ ⊆ Ioi 1) (h : Chart M a m H r) (hn : m ≠ 0) :
    H φ a = 0 := by
  have he := h.compare (G := fun ψ z => (z-a)^m * pair moment ψ z) φ
    (((analyticAt_id.sub analyticAt_const).pow m).mul
      (InteriorPairing.analytic isOpen_univ good hφ (mem_univ a)))
    ((germ hφ a).mono fun z hz => by rw [hz])
  exact he.trans (by simp [hn])

end Cue.ExteriorDensity

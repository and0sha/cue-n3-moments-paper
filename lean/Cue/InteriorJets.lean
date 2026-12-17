import Cue.JetDivision
import Cue.InteriorDistribution

/-! # A simultaneous analytic chart for every real derivative

After multiplying the interior moment by at most one power of k-a,
the chart is holomorphic with jointly continuous jets of every order
on the entire open set of interior radii. -/
noncomputable section
namespace Cue.InteriorJets
open Complex Filter Set Metric AngleJet JetSlope JetDivision AnglePhysical AngleRegional
  AnglePoles AngleEntire
open scoped ContDiff Topology

def V := {s : ℝ | inside s}

theorem openV : IsOpen V := AnglePhysical.opened

variable {U : Set ℂ} {F : Family} {a z : ℂ} {s : ℝ}

theorem regular : Jets univ V main := by
  refine ⟨fun j => ⟨fun t ht z _ => (standard ht).analytic z j,
    fun z _ t ht => (standard ht).joint z j⟩,?_⟩
  intro j z _ t ht
  have h := (standard ht).smooth z
  have hd : DifferentiableAt ℝ (iteratedDeriv j (main z)) t := by
    rw [← differentiableWithinAt_univ,← iteratedDerivWithin_univ]
    have hh : ContDiffAt ℝ (↑(j+1 : ℕ)) (main z) t :=
      h.of_le (WithTop.coe_le_coe.mpr le_top)
    exact hh.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_self j) (by simp)
  change HasDerivAt (iteratedDeriv j (main z)) (iteratedDeriv (j+1) (main z) t) t
  rw [iteratedDeriv_succ]
  exact hd.hasDerivAt

theorem product (h : Jets univ V F) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) :
    Jets U V (fun z t => g z * F z t) := by
  have he (j : ℕ) : jet (fun z t => g z * F z t) j =
      fun z t => g z * jet F j z t := by
    funext z t
    exact iteratedDeriv_const_mul_field _ _
  constructor
  · intro j
    rw [he]
    exact ⟨fun s hs z hz => (hg z hz).mul ((h.good j).par s hs z (mem_univ _)),
      fun z hz s hs => ((hg z hz).continuousAt.comp (continuousAt_fst (p := (z,s)))).mul
        ((h.good j).joint z (mem_univ _) s hs)⟩
  · intro j z _ s hs
    rw [he,he]
    exact (h.deriv j z (mem_univ _) s hs).const_mul (g z)

/-- Uniformity of the parameter neighborhood in this statement includes
all radii and all orders of the real derivatives. -/
structure Chart (a : ℂ) (U : Set ℂ) (B : Family) : Prop where
  opened : IsOpen U
  center : a ∈ U
  jets : Jets U V B
  clears : ∀ z ∈ U, z ≠ a → Nonpole z ∧ ∀ s ∈ V, B z s = (z-a) * actual z s
  vanishes : Nonpole a → ∀ s ∈ V, B a s = 0

theorem positive (ha : Nonpole a) : ∃ U B, Chart a U B := by
  let U := {z | scale z ≠ 0}
  have hu : IsOpen U := isOpen_ne_fun (continuous_iff_continuousAt.mpr
    (fun z => (AngleEntire.analytic z).continuousAt)) continuous_const
  let g := fun z => (z-a) * (scale z ^2)⁻¹
  have hg : AnalyticOnNhd ℂ g U := fun z hz =>
    (analyticAt_id.sub analyticAt_const).mul
      (((AngleEntire.analytic z).pow 2).inv (pow_ne_zero _ hz))
  refine ⟨U,_,hu,(iff_scale a).mp ha,product regular hg,?_,?_⟩
  · intro z hz _
    exact ⟨(iff_scale z).mpr hz,fun _ _ => mul_assoc _ _ _⟩
  · intro _ _ _
    simp [g]

theorem negative (ha : ¬ Nonpole a) : ∃ U B, Chart a U B := by
  have hh := ha
  unfold Nonpole at hh
  push Not at hh
  obtain ⟨n,hn⟩ := hh
  obtain ⟨D,hd,hd₀,he⟩ := scale_factor n hn
  obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_ball.eventually_iff.mp
    (hd.eventually_analyticAt.and (hd.continuousAt.eventually_ne hd₀))
  let U := ball a r
  have hg : AnalyticOnNhd ℂ (fun z => (D z^2)⁻¹) U :=
    fun _ hz => ((hi hz).1.pow 2).inv (pow_ne_zero 2 (hi hz).2)
  have hj := regular.lowered isOpen_univ openV (mem_univ a)
  refine ⟨U,_,isOpen_ball,mem_ball_self hr,product hj hg,?_,fun h => (ha h).elim⟩
  intro z hz hne
  have hD := (hi hz).2
  have h₁ : z-a ≠ 0 := sub_ne_zero.mpr hne
  have h₂ := he z
  refine ⟨(iff_scale z).mpr (h₂.symm ▸ mul_ne_zero h₁ hD),fun s hs => ?_⟩
  have h₀ : main a s = 0 := by
    simpa only [jet,iteratedDeriv_zero] using (standard hs).vanish ha 0
  simp only [off main hne,h₀,sub_zero,actual,h₂]
  field_simp

theorem chart (a : ℂ) : ∃ U B, Chart a U B := by
  by_cases ha : Nonpole a
  · exact positive ha
  · exact negative ha

end Cue.InteriorJets

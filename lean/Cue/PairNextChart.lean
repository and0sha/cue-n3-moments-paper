import Cue.PairNext

/-! # Joint regularity at the exceptional face

Here γ varies in a separated chart and q is allowed to vary through zero.
We prove real analyticity in all the chart variables. -/

noncomputable section
namespace Cue.PairNextChart
open Filter Set Metric PairChart PairScaled PairSmooth Complex
open scoped Topology ContDiff

section Joint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {a v ρ y d : E → ℝ}

@[local fun_prop] private theorem cast (t : ℝ) : ContDiffAt ℝ ω Complex.ofReal t :=
  ofRealCLM.contDiff.contDiffAt

theorem unit_joint (ha : ContDiffAt ℝ ω a p) :
    ContDiffAt ℝ ω (fun x => unit (a x)) p := by
  simp only [unit_exp]
  exact Complex.contDiff_exp.contDiffAt.comp p (((cast _).comp p ha).mul contDiffAt_const)

theorem center_joint (ha : ContDiffAt ℝ ω a p) (hv : ContDiffAt ℝ ω v p)
    (hd : ContDiffAt ℝ ω d p) (hγ : (1:ℂ) ≠ unit (a p)) :
    ContDiffAt ℝ ω (fun x => center (a x) (v x) (d x)) p := by
  have hh : ContDiffAt ℝ ω (fun x => (1-unit (a x))⁻¹) p :=
    (contDiffAt_const.sub (unit_joint ha)).inv (sub_ne_zero.mpr hγ)
  exact ((((contDiffAt_const.mul hd).div_const (3:ℝ)).mul
    (imCLM.contDiff.contDiffAt.comp p hh)).sub hv).div_const _

private theorem exp_slope : ContDiffAt ℝ ω (dslope exp 0) 0 := by
  obtain ⟨p,hp⟩ := (differentiable_exp (𝕜 := ℂ)).analyticAt 0
  exact hp.has_fpower_series_dslope_fslope.analyticAt.restrictScalars.contDiffAt

private theorem cos_slope : ContDiffAt ℝ ω (dslope (PairSmooth.sum 0) 0) 0 := by
  obtain ⟨p,hp⟩ := PairSmooth.analytic 0
  exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt

theorem joint (σ : ℝ) (ha : ContDiffAt ℝ ω a p) (hr : ContDiffAt ℝ ω ρ p)
    (hy : ContDiffAt ℝ ω y p) (hv : ContDiffAt ℝ ω v p) (hd : ContDiffAt ℝ ω d p)
    (hγ : (1:ℂ) ≠ unit (a p)) (hρ : ρ p = 0) :
    ContDiffAt ℝ ω (fun x => scaled σ (a x) (ρ x) (y x) (v x) (d x)) p := by
  have hc := center_joint ha hv hd hγ
  have hρ' : ContDiffAt ℝ ω (fun x => (ρ x:ℂ)) p := (cast _).comp p hr
  have hs : ContDiffAt ℝ ω (fun x => root σ (ρ x) (y x)) p :=
    (cast _).comp p ((contDiffAt_const.add (contDiffAt_const.mul (hr.mul hy))).sqrt
      (by simp [hρ]))
  have hs₁ : root σ (ρ p) (y p) = 1 := by simp [root,hρ]
  have hw : ContDiffAt ℝ ω (fun x => wave (a x) (ρ x) (v x) (d x)) p :=
    unit_joint (hr.mul hc)
  have hsep : ContDiffAt ℝ ω (fun x => separation (ρ x) (d x)) p := by
    have hq : ContDiffAt ℝ ω (fun x => 2*d x/3) p :=
      (contDiffAt_const.mul hd).div_const _
    have hds : ContDiffAt ℝ ω (dslope (PairSmooth.sum 0) 0) (ρ p*(2*d p/3)) := by
      simpa [hρ] using cos_slope
    exact (contDiffAt_const.mul ((cast _).comp p hq)).mul
      ((cast _).comp p (hds.comp p (hr.mul hq)))
  have hu : ContDiffAt ℝ ω (fun x => radial σ (ρ x) (y x)) p := by
    have hn : root σ (ρ p) (y p) + 1 ≠ 0 := by rw [hs₁]; norm_num
    exact (contDiffAt_const.mul ((cast _).comp p hy)).mul
      ((hs.add contDiffAt_const).inv hn)
  have he : ContDiffAt ℝ ω (fun x => phase (a x) (ρ x) (v x) (d x)) p := by
    have hci := ((cast _).comp p hc).mul (contDiffAt_const (c := I))
    have hp : ContDiffAt ℝ ω (dslope exp 0)
        ((ρ p:ℂ) * (center (a p) (v p) (d p) * I)) := by
      simpa [hρ] using exp_slope
    exact hci.mul (hp.comp p (hρ'.mul hci))
  have hn : root σ (ρ p) (y p) - unit (a p) ≠ 0 := by rw [hs₁]; exact sub_ne_zero.mpr hγ
  have hstep := hu.sub he
  exact ((contDiffAt_const.mul hstep).add (hw.mul hsep)).add
    (((hρ'.mul (hstep.pow 2)).add ((hs.mul hw).mul hsep)).mul
      ((hs.sub (unit_joint ha)).inv hn))
end Joint

abbrev Param := ℝ × ℝ
abbrev Domain := Param × ℂ

/-- Use x = 1-y+i v for the inner chart on either side. -/
def field (σ : ℝ) (t : Domain) := scaled σ t.1.1 t.1.2 (1-t.2.re) t.2.im 1

variable {γ : ℝ}

theorem analytic (hγ : (1:ℂ) ≠ unit γ) (σ : ℝ) (x : ℂ) :
    ContDiffAt ℝ ω (field σ) ((γ,0),x) :=
  joint σ contDiffAt_fst.fst contDiffAt_fst.snd
    (contDiffAt_const.sub (reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd))
    (imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd) contDiffAt_const hγ rfl

theorem start (hγ : (1:ℂ) ≠ unit γ) (z : ℂ) : field (-1) ((γ,0),z) = z := by
  simp only [field,boundary hγ]
  apply Complex.ext <;> simp

theorem moving (hγ : (1:ℂ) ≠ unit γ) :
    ∃ c : Param → ℂ, c (γ,0) = 0 ∧ ContDiffAt ℝ ω c (γ,0) ∧ ∃ V ∈ 𝓝 (0:ℂ),
      ∀ᶠ a in 𝓝 (γ,0), c a ∈ V ∧ ‖c a‖ < 1/2 ∧ field (-1) (a,c a) = 0 ∧
        ∀ z ∈ V, (field (-1) (a,z) = 0 ↔ z = c a) ∧
          ‖z - c a‖/2 ≤ ‖field (-1) (a,z)‖ ∧ ‖field (-1) (a,z)‖ ≤ 2 * ‖z-c a‖ :=
  PairNext.recenter (analytic hγ _ _) (start hγ)

end Cue.PairNextChart

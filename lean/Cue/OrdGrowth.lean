import Cue.OrdGrowthBounds
import Cue.SeriesLowerBox

/-! # A positive lower bound for the radial singularity at k = −3

The cancellation strip has volume t². The squared Vandermonde there
is bounded below by a constant times t³, while the derivative of the
cubic is bounded above by a constant times t^(3/2). -/
noncomputable section
namespace Cue.OrdGrowth
open OrdGrowthBounds OrdGrowthGeom FirstCenter FirstBound Filter Set
open scoped Topology Real

def constant := FirstCenter.C.re * ((6000:ℝ)^6)⁻¹

theorem constant_pos : 0 < constant :=
  mul_pos SeriesLowerBox.c_pos (by positivity)

theorem normalize {t : ℝ} (ht : 0 < t) :
    FirstCenter.C.re * ((2*Real.sqrt t - Real.sqrt t) * (Real.sqrt t * (t * B t))) =
      constant * t^(-(4:ℝ)) := by
  have hr := Real.sqrt_pos_of_pos ht
  have he : B t = ((6000*t)^6)⁻¹ := by
    unfold B
    field_simp
    ring
  rw [he,show 2*Real.sqrt t - Real.sqrt t = Real.sqrt t by ring,
    ← mul_assoc (Real.sqrt t),Real.mul_self_sqrt ht.le,
    Real.rpow_neg ht.le,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,constant]
  field_simp

theorem explicit {t : ℝ} (ht : 0 < t) (hs : 5*Real.sqrt t ≤ 1) :
    constant * t^(-(4:ℝ)) ≤ (Physical.original (-3) (1+t)).re := by
  have hr := Real.sqrt_pos_of_pos ht
  have hl : t ≤ Real.sqrt t := by nlinarith [Real.sq_sqrt ht.le]
  have hπ := Real.two_le_pi
  obtain ⟨h,hh,hht,he⟩ := SeriesLowerCore.radius ht
  rw [← normalize ht,← show ((-3:ℝ):ℂ) = -3 by norm_num]
  refine SeriesLowerBox.box (a := Real.sqrt t) (b := 2*Real.sqrt t)
    (c := fun _ => 3*Real.sqrt t) (d := fun _ => 4*Real.sqrt t)
    (e := fun x y => mid x y - t) (f := mid) hh he ?_ ?_ ?_ ?_
  · exact ⟨by linarith,by linarith,by linarith⟩
  · exact fun _ _ => ⟨by linarith,by linarith,by linarith,by ring⟩
  · intro x hx y hy
    obtain ⟨h₁,h₂⟩ := middle hr hx hy
    exact ⟨by linarith,by linarith,by linarith,by ring⟩
  exact fun _ hx _ hy _ hz => density ht hh hht hs hx hy hz

theorem lower : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    C * t^(-(4:ℝ)) ≤ (Physical.original (-3) (1+t)).re := by
  refine ⟨constant,constant_pos,?_⟩
  have hc : Continuous (fun t => 5 * Real.sqrt t) := by fun_prop
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hc.continuousAt.eventually (gt_mem_nhds (show 5 * Real.sqrt 0 < 1 by norm_num)))] with t ht hs
  exact explicit ht (le_of_lt hs)

end Cue.OrdGrowth

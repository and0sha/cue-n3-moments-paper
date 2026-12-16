import Cue.SeriesPhysical
import Cue.OrdFinal
import Mathlib.Analysis.Calculus.Taylor

/-! # Signed matching up to degree two in the initial half-plane

Taylor approximation at the interior point gives the same polynomial on
both rays. Only three real derivatives are needed here. -/
noncomputable section
namespace Cue.SeriesSeed
open Complex Filter Cone Set Metric Asymptotics ResiduePhysical Frobenius Endpoint
open scoped Topology ContDiff

variable {k : ℂ} {g f : ℝ → ℂ} {j : ℕ}

theorem poly (hf : ContDiffAt ℝ 6 f 1) :
    ∃ g, ContDiff ℝ ∞ g ∧ (fun x => f x - g x) =O[𝓝 1] (fun x : ℝ => (x-1)^3) := by
  obtain ⟨s,hs,hd⟩ := hf.contDiffOn (m := 3) (by norm_num) (by simp)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  have hp := taylor_isLittleO (n := 3) (convex_ball (1:ℝ) δ) (mem_ball_self hδ)
    (hd.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ hδ)] at hp
  refine ⟨_,?_,hp.isBigO⟩
  rw [show taylorWithinEval f 3 (ball 1 δ) 1 = _ from
    funext (taylor_within_apply f 3 (ball 1 δ) 1)]
  fun_prop

def approx (i : Bool) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) : Expansion :=
  ⟨fun x => g (1+sign i*x),0,0,0,hg.comp (by fun_prop),
    contDiff_const,contDiff_const,contDiff_const⟩

theorem ray (i : Bool) (hg : ContDiff ℝ ∞ g)
    (h : (fun x => Physical.original k x - g x) =O[𝓝 1] (fun x : ℝ => (x-1)^3)) :
    EdgeProjection.Approx i k (approx i g hg) (-3) := by
  have ht : Tendsto (fun t : ℝ => 1+sign i*t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun t : ℝ => 1+sign i*t) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  refine IsBigO.congr' ((h.comp_tendsto ht).trans ?_) ?_ (EventuallyEq.refl _ _)
  · apply isBigO_of_le _
    intro t
    rw [neg_neg, show (3:ℝ) = (3:ℕ) from by norm_num, Real.rpow_natCast]
    cases i <;> simp [Function.comp, sign, norm_pow]
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht ht'
    have hm : t ∈ Ioc (0:ℝ) 1 := ⟨ht,le_of_lt ht'⟩
    simp [Expansion.physical,approx,mode,hm]

theorem seed (hk : 3 < k.re) (hj : j < 3) :
    ∃ c, ∀ i : Bool, HasResidue (EdgeMellin.transform i k) (-↑j) ((sign i:ℂ)^j * c) := by
  obtain ⟨g,hg,ha⟩ := poly (OrdFinal.original (k := k) (s := 1) zero_lt_one (.inl hk)).1
  refine ⟨iteratedDeriv j g 1 / (j.factorial:ℂ),fun i => ?_⟩
  have hj' : (j:ℝ) < 3 := by exact_mod_cast hj
  have hr := OrdFinal.reflection i 0 g j
  simp only [mul_zero, add_zero] at hr
  have hr' : (sign i:ℂ)^j * (iteratedDeriv j g 1 / (j.factorial:ℂ)) =
      iteratedDeriv j (approx i g hg).F₀ 0 / (j.factorial:ℂ) := by
    rw [← hr,← mul_div_assoc,← mul_assoc,← mul_pow]
    cases i <;> simp [sign,approx]
  rw [hr']
  refine SeriesPhysical.ordinary (by linarith) (by linarith) (ray i hg ha) ?_ ?_ ?_ <;>
    intro n he <;> have ht := congrArg Complex.re he <;>
    norm_num [w₄,w₃,w₂] at ht <;> linarith [Nat.cast_nonneg (α := ℝ) n]

end Cue.SeriesSeed

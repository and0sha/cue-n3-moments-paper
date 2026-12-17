import Cue.AngleRank
import Cue.Cube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth periodic angular amplitudes along a safe radial path -/
noncomputable section
namespace Cue.AngleSmooth
open ZeroLocus Torus Complex Filter Set
open scoped Topology ContDiff Real ComplexConjugate

def Safe (r : ℝ) := r^2 < 1 ∧ 9*r^2 ≠ 1

structure Path (R : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ R
  safe : ∀ t, Safe (R t)

theorem opened : IsOpen {r | Safe r} :=
  (isOpen_lt (continuous_id.pow 2) continuous_const).inter
    (isOpen_ne_fun (continuous_const.mul (continuous_id.pow 2)) continuous_const)

/-- Extend the identity near a real point to a smooth map into any prescribed
neighborhood. This is used for both the signed radius and its square. -/
theorem restrict_id {r : ℝ} {S : Set ℝ} (h : S ∈ 𝓝 r) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ t, R t ∈ S) ∧ R =ᶠ[𝓝 r] id := by
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp h
  let b (x : ℝ) := Real.smoothTransition (2-2*(x-r)^2/d^2)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun x => r+b x*(x-r),contDiff_const.add (hb.mul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro x
    apply hsub
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_mul,
      abs_of_nonneg (show 0 ≤ b x from Real.smoothTransition.nonneg _)]
    by_cases hx : |x-r| < d
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)) hx
    · have h : d^2 ≤ (x-r)^2 := by nlinarith [le_of_not_gt hx,sq_abs (x-r)]
      have hh : b x = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
        ((le_div_iff₀ (by positivity : 0 < d^2)).mpr (by linarith)))
      simpa [hh] using hd
  · filter_upwards [Metric.ball_mem_nhds r (half_pos hd)] with x hx
    rw [Metric.mem_ball,Real.dist_eq] at hx
    have hh : b x = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have h : 2*(x-r)^2/d^2 ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_abs (x-r),abs_nonneg (x-r)]
      linarith
    simp [hh]

theorem localize {r : ℝ} (hr : Safe r) : ∃ R, Path R ∧ R =ᶠ[𝓝 r] id := by
  obtain ⟨R,hc,hs,he⟩ := restrict_id (opened.mem_nhds hr)
  exact ⟨R,⟨hc,hs⟩,he⟩

abbrev Weight := Point → ℂ

def step (i : Fin 3) := (2 * π : ℝ) • angular i

structure Nice (W : Weight) : Prop where
  smooth : ContDiff ℝ ∞ W
  per : ∀ i, Function.Periodic W (step i)

variable {V W : Weight}

theorem Nice.one (h : Nice W) : ContDiff ℝ 1 W := h.smooth.of_le (by simp)

theorem Nice.diff (h : Nice W) (p : Point) : DifferentiableAt ℝ W p :=
  h.one.differentiable_one p

theorem const (z : ℂ) : Nice (fun _ => z) := ⟨contDiff_const,fun _ _ => rfl⟩

theorem Nice.add (h : Nice W) (g : Nice V) : Nice (fun p => W p + V p) :=
  ⟨h.smooth.add g.smooth,fun i => (h.per i).add (g.per i)⟩

theorem Nice.sub (h : Nice W) (g : Nice V) : Nice (fun p => W p - V p) :=
  ⟨h.smooth.sub g.smooth,fun i => (h.per i).sub (g.per i)⟩

theorem Nice.mul (h : Nice W) (g : Nice V) : Nice (fun p => W p * V p) :=
  ⟨h.smooth.mul g.smooth,fun i => (h.per i).mul (g.per i)⟩

theorem Nice.div (h : Nice W) (g : Nice V) (hn : ∀ p, V p ≠ 0) :
    Nice (fun p => W p / V p) := by
  simp only [div_eq_mul_inv]
  exact h.mul ⟨g.smooth.inv hn,fun i p => congrArg Inv.inv (g.per i p)⟩

theorem Nice.star (h : Nice W) : Nice (fun p => conj (W p)) :=
  ⟨conjCLE.contDiff.comp h.smooth,fun i p => congrArg (starRingEnd ℂ) (h.per i p)⟩

theorem sum {ι : Type} [Fintype ι] {F : ι → Weight} (h : ∀ i, Nice (F i)) :
    Nice (fun p => ∑ i, F i p) := by
  refine ⟨ContDiff.sum (f := F) (fun i _ => (h i).smooth),?_⟩
  intro i p
  exact Finset.sum_congr rfl (fun j _ => (h j).per i p)

theorem Nice.dir (h : Nice W) (v : Point) : Nice (fun p => fderiv ℝ W p v) := by
  refine ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const,?_⟩
  intro i p
  have he := ((h.diff (p+step i)).hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).add_const (step i))).fderiv
  rw [show W ∘ (fun q => id q + step i) = W from funext (h.per i)] at he
  exact (congrArg (fun T : Point →L[ℝ] ℂ => T v) he).symm

theorem Nice.angle (h : Nice W) (i : Fin 3) : Nice (dAngle i W) := h.dir (angular i)

theorem Nice.time (h : Nice W) : Nice (dt W) := h.dir (1,0)

theorem boundary {W : Weight} (i : Fin 3) (hp : Function.Periodic W (step i))
    (t a b : ℝ) : W (circle i t a b (2*π)) = W (circle i t a b 0) := by
  rw [← hp (circle i t a b 0)]
  congr 1
  fin_cases i <;> simp [circle,step,angular,Prod.smul_mk]

theorem Nice.cancel (h : Nice W) (i : Fin 3) (t : ℝ) :
    integrate (dAngle i W) t = 0 :=
  periodic_cancellation h.one i t (boundary i (h.per i) t)

end Cue.AngleSmooth

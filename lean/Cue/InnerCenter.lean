import Cue.ConeAmplitude
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Smooth recentering of the triple cone

A single choice of the inverse of the radial adjustment is locally smooth
at every point of the zero section. This resolves the dependence of the
moving centre on all three parameters, including the joint corner.
-/
noncomputable section
namespace Cue.InnerCenter
open TripleCone Filter Set
open scoped Topology ContDiff

abbrev P := ℝ × ℝ × ℝ

def F (σ : ℝ) (x : P) : P := (adjust σ x.2.1 x.2.2 x.1, x.2)

private theorem smoothF (σ a v : ℝ) :
    ContDiffAt ℝ ∞ (F σ) (0,a,v) ∧
    HasFDerivAt (F σ) ((ContinuousLinearEquiv.refl ℝ P) : P →L[ℝ] P) (0,a,v) := by
  let p : P := (0,a,v)
  have h : ContDiffAt ℝ ∞ (fun x : P => B σ x.2.1 x.2.2 x.1) p :=
    smooth_B contDiffAt_snd.fst contDiffAt_snd.snd contDiffAt_fst
      (by simp [p,denom]) (by norm_num [p,T])
  let g := fun x : P => σ*x.2.1 * B σ x.2.1 x.2.2 x.1
  have hg : ContDiffAt ℝ ∞ g p := (contDiffAt_const.mul contDiffAt_snd.fst).mul h
  have he : F σ = fun x : P => (x.1 + x.1*x.1 * g x, x.2) := by
    funext x
    simp only [F,adjust,g]
    congr 1
    ring
  rw [he]
  constructor
  · exact (contDiffAt_fst.add ((contDiffAt_fst.mul contDiffAt_fst).mul hg)).prodMk contDiffAt_snd
  · have hi := hasFDerivAt_id (𝕜 := ℝ) p
    have hd := (hi.fst.add ((hi.fst.mul hi.fst).mul
      (hg.differentiableAt (by simp)).hasFDerivAt)).prodMk hi.snd
    convert hd using 1
    ext <;> simp [p]

/-- Select a preimage nearest the zero section when one exists.
Only the germ at the zero section is used. -/
def inv (σ : ℝ) (y : P) : P := by
  classical
  exact if h : ∃ x, F σ x = y ∧ ∀ z, F σ z = y → |z.1| ≤ |x.1| → z = x then
    h.choose else y

private theorem left (σ a v : ℝ) :
    ∀ᶠ x in 𝓝 ((0,a,v) : P), inv σ (F σ x) = x := by
  classical
  obtain ⟨hf,hd⟩ := smoothF σ a v
  have hs := hf.hasStrictFDerivAt' hd (by simp)
  let e := hs.toOpenPartialHomeomorph (F σ)
  let p : P := (0,a,v)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds
    (show p ∈ e.source from hs.mem_toOpenPartialHomeomorph_source))
  filter_upwards [Metric.ball_mem_nhds p hr] with x hx
  have hu (z : P) (hz : F σ z = F σ x) (hle : |z.1| ≤ |x.1|) : z = x := by
    have h₂ : z.2 = x.2 := by exact (congrArg Prod.snd hz : (F σ z).2 = (F σ x).2)
    have hm : z ∈ Metric.ball p r := by
      rw [Metric.mem_ball,dist_eq_norm,Prod.norm_def] at hx ⊢
      simp only [p,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs] at hx ⊢
      rw [h₂]
      exact lt_of_le_of_lt (max_le_max hle le_rfl) hx
    exact e.injOn (hb hm) (hb hx) hz
  have h : ∃ w, F σ w = F σ x ∧ ∀ z, F σ z = F σ x → |z.1| ≤ |w.1| → z = w := ⟨x,rfl,hu⟩
  rw [inv,dif_pos h]
  rcases le_total |h.choose.1| |x.1| with hl|hl
  · exact hu _ h.choose_spec.1 hl
  · exact (h.choose_spec.2 _ rfl hl).symm

theorem smooth_inverse (σ a v : ℝ) :
    ContDiffAt ℝ ∞ (inv σ) (0,a,v) ∧ inv σ (0,a,v) = (0,a,v) ∧
    ∀ᶠ y in 𝓝 ((0,a,v) : P), F σ (inv σ y) = y := by
  obtain ⟨hf,hd⟩ := smoothF σ a v
  have hs := hf.hasStrictFDerivAt' hd (by simp)
  let e := hs.toOpenPartialHomeomorph (F σ)
  let p : P := (0,a,v)
  have hp : e p = p := by change F σ p = p; simp [p,F,adjust]
  have hm : p ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hi : e.symm p = p := by simpa only [hp] using e.left_inv hm
  have ht : p ∈ e.target := hp ▸ e.map_source hm
  have hv : inv σ =ᶠ[𝓝 p] e.symm := by
    have hh := hs.localInverse_unique (left σ a v)
    rw [show F σ (0,a,v) = (0,a,v) from hp] at hh
    exact hh
  have h : ContDiffAt ℝ ∞ e.symm p :=
    e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ P) ht
      (by rw [hi]; exact hd) (by rw [hi]; exact hf)
  refine ⟨h.congr_of_eventuallyEq hv,hv.eq_of_nhds.trans hi,?_⟩
  filter_upwards [hv,e.open_target.mem_nhds ht] with y hy hy'
  rw [hy]
  exact e.right_inv hy'

def center (σ q a v : ℝ) :=
  let b := (inv σ (-σ*q,a,v)).1
  (1 + σ*a*b*B σ a v b)⁻¹

theorem smooth (σ a v : ℝ) :
    ContDiffAt ℝ ∞ (fun x : P => center σ x.1 x.2.1 x.2.2) (0,a,v) ∧
    center σ 0 a v = 1 ∧
    ∀ᶠ x in 𝓝 ((0,a,v) : P),
      let u := center σ x.1 x.2.1 x.2.2
      1/2 < u ∧ u < 2 ∧ adjust σ x.2.1 x.2.2 (-σ*x.1*u) = -σ*x.1 := by
  obtain ⟨hi,he,hr⟩ := smooth_inverse σ a v
  let J := fun x : P => (-σ*x.1,x.2)
  let b := fun x => (inv σ (J x)).1
  let p : P := (0,a,v)
  have hJ : ContDiffAt ℝ ∞ J p := (contDiffAt_const.mul contDiffAt_fst).prodMk contDiffAt_snd
  have h₀ : J p = p := by simp [J,p]
  have hb₀ : b p = 0 := by simp [b,p,J,he]
  have hb : ContDiffAt ℝ ∞ b p := ((show ContDiffAt ℝ ∞ (inv σ) (J p) by rw [h₀]; exact hi).comp p hJ).fst
  have hd := smooth_B (n := ∞) (σ := σ) contDiffAt_snd.fst contDiffAt_snd.snd hb
    (by simp [hb₀,denom]) (by norm_num [hb₀,T])
  let d := fun x : P => 1+σ*x.2.1*b x*B σ x.2.1 x.2.2 (b x)
  have hd' : ContDiffAt ℝ ∞ d p :=
    contDiffAt_const.add (((contDiffAt_const.mul contDiffAt_snd.fst).mul hb).mul hd)
  have hd₀ : d p = 1 := by simp [d,hb₀]
  have hu := hd'.inv (by rw [hd₀];norm_num)
  have h : (d p)⁻¹ = 1 := by simp [hd₀]
  refine ⟨hu,h,?_⟩
  have ht : Tendsto J (𝓝 p) (𝓝 p) := by simpa only [h₀] using hJ.continuousAt.tendsto
  filter_upwards [ht.eventually hr,hd'.continuousAt.eventually_ne (show d p ≠ 0 by simp [hd₀]),
    hu.continuousAt.eventually (lt_mem_nhds (show 1/2 < (d p)⁻¹ by rw [h]; norm_num)),
    hu.continuousAt.eventually (gt_mem_nhds (show (d p)⁻¹ < 2 by rw [h]; norm_num))]
    with x hx hne hl hh
  have hx₂ : (inv σ (J x)).2 = x.2 := by exact (congrArg Prod.snd hx : (F σ (inv σ (J x))).2 = (J x).2)
  have hx₁ : adjust σ x.2.1 x.2.2 (b x) = -σ*x.1 := by
    have hm := congrArg Prod.fst hx
    simp only [F,hx₂] at hm
    exact hm
  have h₁ : -σ*x.1 * (d x)⁻¹ = b x := by
    rw [← hx₁,← div_eq_mul_inv,div_eq_iff hne]
    unfold adjust d
    ring
  exact ⟨hl, hh, show adjust σ x.2.1 x.2.2 (-σ*x.1 * (d x)⁻¹) = -σ*x.1 by rw [h₁,hx₁]⟩

end Cue.InnerCenter

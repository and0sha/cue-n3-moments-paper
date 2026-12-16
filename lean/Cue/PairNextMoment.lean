import Cue.PairNextTaylor

/-! # Actual inner pair amplitude, after taking out the power of q

The transverse complex coordinate x = 1 - y + i v includes the
singular point in its interior. The Mellin parameter varies freely
since y stays positive on this chart.
-/
noncomputable section
namespace Cue.PairNextMoment

open Set Filter Metric MeasureTheory PairChart PairScaled PairSmooth
open PairNextChart PairNextJac Complex
open scoped Topology ContDiff

def W (k : ℂ) (p : Domain) :=
  weight k (-1) p.1.1 (p.1.2*(1-p.2.re)) (p.1.2*p.2.im) p.1.2

def yPower (w x : ℂ) := ((1-x.re:ℝ):ℂ)^(w-1)

def H (k w : ℂ) (χ : Domain → ℂ) (p : Domain) :=
  χ p * yPower w p.2 * W k p

variable {γ : ℝ} {x : ℂ}

private theorem smooth_normSq {f : Domain → ℂ} {p : Domain} (hf : ContDiffAt ℝ ω f p) :
    ContDiffAt ℝ ω (fun t => ((‖f t‖^2:ℝ):ℂ)) p := by
  simp only [Complex.sq_norm, ← Complex.mul_conj]
  exact hf.mul (conjCLE.contDiff.contDiffAt.comp _ hf)

@[local fun_prop] private theorem cast (r : ℝ) : ContDiffAt ℝ ω Complex.ofReal r :=
  ofRealCLM.contDiff.contDiffAt

@[local fun_prop] private theorem re (r : ℂ) : ContDiffAt ℝ ω Complex.re r :=
  reCLM.contDiff.contDiffAt

theorem regular_weight (hγ : (1:ℂ) ≠ unit γ) (x k : ℂ) :
    ContDiffAt ℝ ω (W k) ((γ,0),x) := by
  let p : Domain := ((γ,0),x)
  let r := fun t : Domain => (Real.sqrt (1+(-1)*(t.1.2*(1-t.2.re))) : ℂ)
  let z := fun t : Domain => t.1.2*t.2.im
  let b := fun t : Domain => 2*t.1.2/3
  have hr : ContDiffAt ℝ ω r p :=
    (cast _).comp _ ((contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_fst.snd.mul (contDiffAt_const.sub
        (reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd))))).sqrt (by simp [p]))
  have hz : ContDiffAt ℝ ω z p :=
    contDiffAt_fst.snd.mul (imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd)
  have hb : ContDiffAt ℝ ω b p := (contDiffAt_const.mul contDiffAt_fst.snd).div_const _
  have hc : ContDiffAt ℝ ω (fun t : Domain => unit (center t.1.1 (z t) t.1.2)) p :=
    unit_joint (center_joint contDiffAt_fst.fst hz contDiffAt_fst.snd hγ)
  have hu : ContDiffAt ℝ ω (fun t : Domain => unit t.1.1) p := unit_joint contDiffAt_fst.fst
  have hs (j : ℕ) : ContDiffAt ℝ ω (fun t => PairSmooth.sum j (b t)) p :=
    (show ContDiffAt ℝ ω (PairSmooth.sum j) (b p) by
      simpa [p,b] using (PairSmooth.analytic j).contDiffAt (n := ω)).comp p hb
  have hd : ContDiffAt ℝ ω (fun t : Domain => pairGap t.1.2) p :=
    contDiffAt_const.mul (contDiffAt_const.sub ((cast _).comp p (hs 0)))
  have hpow : ContDiffAt ℝ ω (fun z : ℂ => z^k) ((‖r p-unit p.1.1‖^2 : ℝ) : ℂ) := by
    have ha : DifferentiableOn ℂ (fun z : ℂ => z^k) slitPlane :=
      fun z hz => (differentiableAt_id.cpow_const hz).differentiableWithinAt
    have hr₁ : r p = 1 := by simp [r,p]
    have hm : ((‖r p-unit p.1.1‖^2 : ℝ) : ℂ) ∈ slitPlane := by
      rw [hr₁]
      exact ofReal_mem_slitPlane.mpr (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hγ)))
    exact ((ha.analyticAt (isOpen_slitPlane.mem_nhds hm)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h₁ := hpow.comp p (smooth_normSq (hr.sub hu))
  have h₂ := smooth_normSq (((hu.sub hc).pow 2).add ((hu.mul hc).mul hd))
  have h₃ := (cast _).comp p ((hs 1).pow 2)
  exact (h₁.mul h₂).mul h₃

theorem at_zero (hγ : (1:ℂ) ≠ unit γ) (x k : ℂ) :
    W k ((γ,0),x) = Chord.chordPower k γ := by
  have hh := (exact_chart k (-1) γ 0 0 0).2
  simp [z,q] at hh
  simpa [W] using hh.trans (PairWeight.face k hγ)

theorem smooth_y {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {w x : E → ℂ} (hw : ContDiffAt ℝ ∞ w p) (hx : ContDiffAt ℝ ∞ x p)
    (h : ‖x p‖ < 1/2) :
    ContDiffAt ℝ ∞ (fun t => yPower (w t) (x t)) p := by
  have hu : ContDiffAt ℝ ∞ (fun t => ((1-(x t).re:ℝ):ℂ)) p :=
    ofRealCLM.contDiff.contDiffAt.comp p
      (contDiffAt_const.sub (reCLM.contDiff.contDiffAt.comp p hx))
  have hp : ((1-(x p).re:ℝ):ℂ) ∈ slitPlane :=
    ofReal_mem_slitPlane.mpr (by linarith [re_le_norm (x p)])
  have hl : ContDiffAt ℝ ∞ Complex.log ((1-(x p).re:ℝ):ℂ) :=
    (Complex.contDiffAt_log hp).restrict_scalars ℝ
  apply (Complex.contDiff_exp.contDiffAt.comp p
    ((hl.comp p hu).mul (hw.sub (contDiffAt_const (c := (1:ℂ)))))).congr_of_eventuallyEq
  have hn : ((1-(x p).re:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (ne_of_gt (by linarith [re_le_norm (x p)]))
  filter_upwards [hu.continuousAt.eventually_ne hn] with t ht
  exact Complex.cpow_def_of_ne_zero ht _

abbrev Variables := ℝ × (ℝ × ℂ) × ℂ
def coord (b : Variables) : Domain := ((b.2.1.1,b.1),b.2.2)
def F (g : Domain → ℂ) (k : ℂ) (χ : Domain → ℂ) (b : Variables) :=
  envelope g (H k b.2.1.2 χ) (coord b)

theorem smooth_F {g χ : Domain → ℂ} {w : ℂ} (hg : ContDiffAt ℝ ω g ((γ,0),x))
    (he : g ((γ,0),x) = x) (hx : ‖x‖ < 1/2)
    (hγ : (1:ℂ) ≠ unit γ) (hχ : ContDiff ℝ ∞ χ) (k : ℂ) :
    ContDiffAt ℝ ∞ (F g k χ) (0,(γ,w),x) := by
  let p : Variables := (0,(γ,w),x)
  have hc : ContDiffAt ℝ ∞ coord p := by unfold coord; fun_prop
  have hu : ContDiffAt ℝ ∞ (fun b => g (coord b)) p :=
    (hg.of_le (by simp : ∞ ≤ (ω:WithTop ℕ∞))).comp p hc
  let Y := fun b => ((coord b).1,g (coord b))
  have hy : ContDiffAt ℝ ∞ Y p := hc.fst.prodMk hu
  have hj := ofRealCLM.contDiff.contDiffAt.comp p
    (((jac_regular hg).of_le (by simp : ∞ ≤ (ω:WithTop ℕ∞))).comp p hc)
  have hm := smooth_y (contDiffAt_snd.fst.snd :
    ContDiffAt ℝ ∞ (fun b : Variables => b.2.1.2) p) hu
      (by change ‖g ((γ,0),x)‖ < 1/2; rwa [he])
  have hw : ContDiffAt ℝ ∞ (W k) (Y p) := by
    change ContDiffAt ℝ ∞ (W k) ((γ,0),g ((γ,0),x))
    rw [he]
    exact (regular_weight hγ x k).of_le (by simp)
  exact hj.mul (((hχ.contDiffAt.comp p hy).mul hm).mul (hw.comp p hy))

end Cue.PairNextMoment

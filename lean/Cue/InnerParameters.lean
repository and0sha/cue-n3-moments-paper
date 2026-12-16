import Cue.InnerExpansion

/-!
# Uniform jets in the exponent and the Mellin parameter

Joint real smoothness at the fixed singularity follows from positivity
of the residual squared norm on the entire circle of directions.
-/
noncomputable section
namespace Cue.InnerParameters
open InnerFactor InnerExpansion Set Filter
open MixedTaylor (D T coeff)
open scoped Topology ContDiff

abbrev A := ℂ × ℂ
abbrev Ext := ℝ × A × E

def slice (s : A) (p : Space) : Ext := (p.1,s,p.2)
def proj (x : Ext) : Space := (x.1,x.2.2)

theorem slice_iter {F : Ext → ℂ} {p : Space} {s : A}
    (hf : ContDiffAt ℝ ∞ F (slice s p)) (n : ℕ) :
    (D ((1,0) : Space))^[n] (F ∘ slice s) =ᶠ[𝓝 p] fun y =>
      (D ((1,0) : Ext))^[n] F (slice s y) := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    have hn : ContDiffAt ℝ 1 ((D ((1,0) : Ext))^[n] F) (slice s p) :=
      (InnerTaylor.iterAt hf _ n).of_le (by simp)
    have hs : Continuous (slice s) := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    filter_upwards [ih.eventuallyEq_nhds,(hs.tendsto p).eventually (hn.eventually (by simp))]
      with y hy hh
    have hi := hasFDerivAt_id (𝕜 := ℝ) y
    have h' := (hh.differentiableAt one_ne_zero).hasFDerivAt.comp (f := slice s) y
      (hi.fst.prodMk ((hasFDerivAt_const s y).prodMk hi.snd))
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ n F]
    change fderiv ℝ ((D ((1,0) : Space))^[n] (F ∘ slice s)) y (1,0) = _
    rw [(h'.congr_of_eventuallyEq hy).fderiv]
    simp [D]
    rfl

private theorem smooth_power {p : Ext} {f : Ext → ℝ} {g : Ext → ℂ}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (h : 0 < f p) :
    ContDiffAt ℝ ∞ (fun y => (f y : ℂ)^(g y)) p := by
  have hl : ContDiffAt ℂ ∞ Complex.log (f p : ℂ) :=
    Complex.contDiffAt_log (Complex.ofReal_mem_slitPlane.mpr h)
  have hm := (hl.restrict_scalars ℝ).comp (f := fun y => (f y : ℂ)) p
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p hf)
  apply (Complex.contDiff_exp.contDiffAt.comp p (hm.mul hg)).congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually_ne h.ne'] with y hy
  exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy) _

abbrev Weight := A × (ℝ × Z × Z) → ℂ

def envelope (H : Weight) (s : A) : Envelope := fun x => H (s,x)

theorem smooth_envelope {H : Weight} (hH : ContDiff ℝ ∞ H) (s : A) :
    ContDiff ℝ ∞ (envelope H s) := hH.comp (contDiff_const.prodMk contDiff_id)

def family (H : Weight) (σ : ℝ) (x : Ext) := lift (envelope H x.2.1) σ x.2.1.1 x.2.1.2 (proj x)

theorem smooth {H : Weight} (hH : ContDiff ℝ ∞ H) (σ : ℝ) (s : A) (p : E)
    (hp : p.2.2 ∈ circle) : ContDiffAt ℝ ∞ (family H σ) (0,s,p) := by
  have hg : ContDiffAt ℝ ∞ proj (0,s,p) := contDiffAt_fst.prodMk contDiffAt_snd.snd
  have hu : ContDiffAt ℝ ∞ (U σ ∘ proj) (0,s,p) := (smooth_U σ p).comp (f := proj) (0,s,p) hg
  have hq : ContDiffAt ℝ ∞ (Q σ ∘ proj) (0,s,p) := (smooth_Q σ p).comp (f := proj) (0,s,p) hg
  have hm : ContDiffAt ℝ ∞ (fun y : Ext =>
      (y.1,y.2.2.1,U σ (proj y)*y.2.2.2.1.1,y.2.2.2.1.2)) (0,s,p) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.snd.fst.prodMk
      ((hu.mul contDiffAt_snd.snd.snd.fst.fst).prodMk contDiffAt_snd.snd.snd.fst.snd))
  have hx : 0 < (U σ ∘ proj) (0,s,p) := by
    change 0 < U σ (0,p)
    rw [center_zero]; norm_num
  exact ((smooth_power hu contDiffAt_snd.fst.snd hx).mul
    (smooth_power hq contDiffAt_snd.fst.fst (q_pos σ p hp))).mul
    (hH.contDiffAt.comp _ (contDiffAt_snd.fst.prodMk hm))

theorem uniform {H : Weight} (hH : ContDiff ℝ ∞ H) (σ : ℝ) {K : Set A}
    (hK : IsCompact K) (N : ℕ) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ s ∈ K, ∀ p ∈ box, ∀ q ∈ Icc 0 δ,
      ‖lift (envelope H s) σ s.1 s.2 (q,p) - T (1,0) N q (lift (envelope H s) σ s.1 s.2) (0,p)‖ ≤ M*q^N := by
  obtain ⟨δ,M,hδ,hM,_,he⟩ := InnerTaylor.uniform (hK.prod compact_box)
    (F := family H σ) (fun p hp => smooth hH σ p.1 p.2 hp.2.2.2) N
  refine ⟨δ,M,hδ,hM,?_⟩
  intro s hs p hp q hq
  have ht : T (1,0) N q (lift (envelope H s) σ s.1 s.2) (0,p) =
      T (1,0) N q (family H σ) (0,s,p) := by
    apply Finset.sum_congr rfl
    intro j _
    have hj := slice_iter (p := (0,p)) (s := s) (smooth hH σ s p hp.2.2) j
    exact congrArg (fun z : ℂ => coeff j q * z) hj.eq_of_nhds
  rw [ht]
  exact he (s,p) ⟨hs,hp⟩ q hq

end Cue.InnerParameters

import Cue.IContActual

/-! # Endpoint regularization with smooth parameter dependence

The y cutoff is flat at one. Integration by parts therefore only
contributes the factor -1/w at each stage. This formula applies to
the actual profile, uniformly over the whole parameter box.
-/
noncomputable section
namespace Cue.IContNear

open IContBase IContSplit IContActual InnerFactor MeasureTheory Set Filter
open scoped Topology ContDiff

def slab := Icc (0:ℝ) 1 ×ˢ line
def strip := Ioc (0:ℝ) 1 ×ˢ line
def unitY : Y := (0,(0,0),1,0)
def D := MixedTaylor.D unitY
def row (R : Y → ℂ) (q : ℝ) (b z : Z) := R (q,b,z)
def surface (R : Y → ℂ) (q : ℝ) (b : Z) := profile (row R q b)
def value (R : Y → ℂ) (q : ℝ) (b : Z) := Endpoint.ac (surface R q b)
def trunc (H : Envelope) (σ : ℝ) (k : ℂ) (p : Y) :=
  cut p.2.2.1 * core H σ k p

structure Good (R : Y → ℂ) : Prop where
  compact : ∀ p : Y, 1/2 < |p.2.2.1| → R p = 0
  smooth : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ Icc 0 δ, ∀ b ∈ params, ∀ z : Z, z.2 ∈ line →
    ContDiffAt ℝ ∞ R (q,b,z)

variable {R : Y → ℂ} {q σ : ℝ} {k : ℂ} {b : Z}

theorem good {H : Envelope} (hH : ContDiff ℝ ∞ H)
    (hs : σ = 1 ∨ σ = -1) (k : ℂ) : Good (trunc H σ k) := by
  have hz (p : Y) (hp : 1/2 < |p.2.2.1|) : trunc H σ k p = 0 := by
    rw [trunc,at_large hp.le,zero_mul]
  obtain ⟨δ,hδ,ht⟩ := tube hs
  refine ⟨hz,δ,hδ,?_⟩
  intro q hq b hb z h
  rcases le_or_gt |z.1| (1/2) with hy|hy
  · exact (smooth_cut.contDiffAt.comp (q,b,z) contDiffAt_snd.snd.fst).mul
      (IContActual.smooth hH k (ht (b,z) ⟨hb,abs_le.mp hy,h⟩ q hq))
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.snd.fst.abs.continuousAt (x := ((q,b,z):Y))).eventually
    (lt_mem_nhds hy)] with p hp
  exact hz p hp

theorem Good.d (h : Good R) : Good (D R) := by
  obtain ⟨δ,hδ,ht⟩ := h.smooth
  refine ⟨?_,δ,hδ,fun q hq b hb z hz => InnerTaylor.iterAt (ht q hq b hb z hz) unitY 1⟩
  intro p hp
  have hh : R =ᶠ[𝓝 p] fun _ => 0 :=
    ((continuous_snd.snd.fst.abs.continuousAt (x := p)).eventually (lt_mem_nhds hp)).mono
      fun x hx => h.compact x hx
  rw [D,MixedTaylor.D,hh.fderiv_eq]
  simp

theorem Good.row_smooth (h : Good R) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params, Smooth (row R q b) := by
  obtain ⟨δ,hδ,ht⟩ := h.smooth
  filter_upwards [Icc_mem_nhdsGT hδ] with q hq
  exact fun b hb z hz => (ht q hq b hb z hz).comp (f := fun z => (q,b,z)) z
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

theorem Good.parts (h : Good R) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params, ∀ w : ℂ, value R q b w =
      -(value (D R) q b (w+1)) / w := by
  obtain ⟨δ,hδ,ht⟩ := h.smooth
  filter_upwards [Icc_mem_nhdsGT hδ,h.row_smooth] with q hq hS
  intro b hb w
  have hc := hS b hb
  have he : deriv (surface R q b) = surface (D R) q b := by
    funext y
    rw [surface,(differentiates hc y).deriv,surface]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet line from measurableSet_Icc)] with t ht'
    let z : Z := (y,t)
    have hi := hasFDerivAt_id (𝕜 := ℝ) z
    have hd := ((ht q hq b hb z ht').differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun z => (q,b,z)) z
      ((hasFDerivAt_const q z).prodMk ((hasFDerivAt_const b z).prodMk hi))
    change fderiv ℝ (R ∘ fun z => (q,b,z)) z (1,0) = _
    rw [hd.fderiv]
    simp [row,D,MixedTaylor.D,unitY,z]
    rfl
  have hz : surface R q b 1 = 0 := by
    have hh (t : ℝ) : row R q b (1,t) = 0 :=
      h.compact (q,b,1,t) (by norm_num)
    simp [surface,profile,hh]
  unfold value
  rw [Endpoint.ac_parts (show ContDiff ℝ ∞ (surface R q b) from smooth_profile hc),hz,zero_sub,he]

end Cue.IContNear

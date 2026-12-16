import Cue.InnerSlope
import Cue.InnerTaylor

/-!
# Fixed singular factor for the inner cone after a parameter-dependent dilation

For either sign the new radial variable is x and y = u(q,a,v) x.
The singular factor is exactly (t²+(1+σx)²)^k. The remaining factor
extends smoothly when the two direction cosines are retained.
-/
noncomputable section
namespace Cue.InnerFactor

open InnerCenter TripleCone ConeInner Filter Set Mellin
open scoped Topology ContDiff

abbrev Z := ℝ × ℝ
abbrev E := Z × Z × Z
abbrev Space := ℝ × E
abbrev Envelope := ℝ × Z × Z → ℂ

def params : Set Z := Icc (-(1/48:ℝ)) (1/48) ×ˢ Icc (0:ℝ) 2
def region : Set Z := Icc (0:ℝ) 8 ×ˢ Icc (-4:ℝ) 4
def circle : Set Z := {p | p.1^2+p.2^2=1}
def box : Set E := params ×ˢ region ×ˢ circle

theorem compact_region : IsCompact region := isCompact_Icc.prod isCompact_Icc

theorem compact_box : IsCompact box := by
  have hc : IsClosed circle :=
    isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have h : circle ⊆ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
    intro p hp
    change p.1^2+p.2^2=1 at hp
    have hh := sq_nonneg p.1
    have hh' := sq_nonneg p.2
    exact ⟨⟨by nlinarith,by nlinarith⟩,by nlinarith,by nlinarith⟩
  exact (isCompact_Icc.prod isCompact_Icc).prod (compact_region.prod
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc h))

def radius (σ : ℝ) (z : Z) := Real.sqrt (z.2^2+(1+σ*z.1)^2)
def dir (σ : ℝ) (z : Z) : Z := ((1+σ*z.1)/radius σ z,z.2/radius σ z)

theorem radius_sq (σ : ℝ) (z : Z) : radius σ z ^ 2 = z.2^2+(1+σ*z.1)^2 :=
  Real.sq_sqrt (by positivity)

theorem on_circle {σ : ℝ} {z : Z} (h : 0 < radius σ z) : dir σ z ∈ circle := by
  change ((1+σ*z.1)/radius σ z)^2+(z.2/radius σ z)^2=1
  rw [div_pow,div_pow,← add_div,add_comm,← radius_sq,div_self (pow_ne_zero _ h.ne')]

def coeffs (σ q a v x u : ℝ) : InnerSlope.Args := ((a,v), q*(u*x), -σ*q*u)

def im (σ q a v x t u m n : ℝ) :=
  -6*u*m*InnerSlope.S σ (coeffs σ q a v x u) + a*n*W σ a v (q*(u*x)) (q*t)

def positive (σ q a v x t u m n : ℝ) := n^2 + (im σ q a v x t u m n)^2

def U (σ : ℝ) (p : Space) := center σ p.1 p.2.1.1 p.2.1.2
def Q (σ : ℝ) (p : Space) :=
  positive σ p.1 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2 (U σ p) p.2.2.2.1 p.2.2.2.2

def lift (H : Envelope) (σ : ℝ) (k w : ℂ) (p : Space) :=
  (U σ p : ℂ)^w * (Q σ p : ℂ)^k *
    H (p.1,p.2.1,U σ p*p.2.2.1.1,p.2.2.1.2)

theorem center_zero (σ : ℝ) (p : E) : U σ (0,p) = 1 := (InnerCenter.smooth σ _ _).2.1

theorem q_zero (σ : ℝ) (p : E) :
    Q σ (0,p) = p.2.2.2^2 + (-6*p.2.2.1 + p.1.1*p.2.2.2*(-3*p.1.2))^2 := by
  have he : coeffs σ 0 p.1.1 p.1.2 p.2.1.1 1 = InnerSlope.tip p.1.1 p.1.2 := by
    simp [coeffs,InnerSlope.tip]
  simp only [Q,positive,im,he,zero_mul,(InnerSlope.slope σ p.1.1 p.1.2).2.1,
    (tips σ p.1.1 p.1.2).2,center_zero,mul_one]

theorem q_pos (σ : ℝ) (p : E) (h : p.2.2 ∈ circle) : 0 < Q σ (0,p) := by
  change p.2.2.1^2+p.2.2.2^2=1 at h
  rw [q_zero]
  by_cases h₀ : p.2.2.2 = 0
  · simp only [h₀,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at h ⊢
    nlinarith
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₀) (sq_nonneg _)

private theorem smooth_cpow {p : Space} {f : Space → ℝ}
    (h : ContDiffAt ℝ ∞ f p) (hp : 0 < f p) (k : ℂ) :
    ContDiffAt ℝ ∞ (fun z => (f z : ℂ)^k) p := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => z^k) Complex.slitPlane :=
    fun z hz => ((differentiableAt_id.cpow_const hz)).differentiableWithinAt
  have hg : ContDiffAt ℂ ∞ (fun z : ℂ => z^k) (f p : ℂ) :=
    (hd.analyticAt (Complex.isOpen_slitPlane.mem_nhds
      (Complex.ofReal_mem_slitPlane.mpr hp))).contDiffAt
  exact (hg.restrict_scalars ℝ).comp p (Complex.ofRealCLM.contDiff.contDiffAt.comp p h)

theorem smooth_U (σ : ℝ) (p : E) : ContDiffAt ℝ ∞ (U σ) (0,p) :=
  (InnerCenter.smooth σ p.1.1 p.1.2).1.comp (f := fun x : Space => (x.1,x.2.1)) (0,p)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)

set_option maxHeartbeats 500000 in
theorem smooth_Q (σ : ℝ) (p : E) : ContDiffAt ℝ ∞ (Q σ) (0,p) := by
  have ha : ContDiffAt ℝ ∞ (fun x : Space => x.2.1.1) (0,p) := contDiffAt_snd.fst.fst
  have hv : ContDiffAt ℝ ∞ (fun x : Space => x.2.1.2) (0,p) := contDiffAt_snd.fst.snd
  have hx : ContDiffAt ℝ ∞ (fun x : Space => x.2.2.1.1) (0,p) := contDiffAt_snd.snd.fst.fst
  have ht : ContDiffAt ℝ ∞ (fun x : Space => x.2.2.1.2) (0,p) := contDiffAt_snd.snd.fst.snd
  have hq : ContDiffAt ℝ ∞ (fun x : Space => x.1) (0,p) := contDiffAt_fst
  have hu := smooth_U σ p
  have hb := hq.mul (hu.mul hx)
  have hw := smooth_W (σ := σ) ha hv hb (hq.mul ht)
    (by simp [denom]) (by norm_num [T]) (by norm_num [T])
  let g := fun x : Space => coeffs σ x.1 x.2.1.1 x.2.1.2 x.2.2.1.1 (U σ x)
  have hg : ContDiffAt ℝ ∞ g (0,p) :=
    contDiffAt_snd.fst.prodMk (hb.prodMk ((contDiffAt_const.mul hq).mul hu))
  have hs : ContDiffAt ℝ ∞ (InnerSlope.S σ) (g (0,p)) := by
    rw [show g (0,p) = InnerSlope.tip p.1.1 p.1.2 by simp [g,coeffs,InnerSlope.tip]]
    exact (InnerSlope.slope _ _ _).1
  exact (contDiffAt_snd.snd.snd.snd.pow 2).add
    (((((contDiffAt_const.mul hu).mul contDiffAt_snd.snd.snd.fst).mul (hs.comp _ hg)).add
       ((ha.mul contDiffAt_snd.snd.snd.snd).mul hw)).pow 2)

theorem smooth_lift {H : Envelope} (hH : ContDiff ℝ ∞ H) (σ : ℝ) (k w : ℂ) (p : E)
    (h : p.2.2 ∈ circle) : ContDiffAt ℝ ∞ (lift H σ k w) (0,p) := by
  have hu := smooth_U σ p
  have hu' := smooth_cpow hu (by rw [center_zero];norm_num) w
  have hq := smooth_cpow (smooth_Q σ p) (q_pos σ p h) k
  have hf : ContDiffAt ℝ ∞
      (fun x : Space => (x.1,x.2.1,U σ x*x.2.2.1.1,x.2.2.1.2)) (0,p) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
      ((hu.mul contDiffAt_snd.snd.fst.fst).prodMk contDiffAt_snd.snd.fst.snd))
  exact (hu'.mul hq).mul (hH.contDiffAt.comp _ hf)

variable {σ q a v x t u : ℝ}

def Regular (σ q a v x : ℝ) :=
  let u := center σ q a v
  1/2 < u ∧ u < 2 ∧ adjust σ a v (-σ*q*u) = -σ*q ∧
    adjust σ a v (q*(u*x)) - adjust σ a v (-σ*q*u) =
      (q*(u*x) - -σ*q*u) * InnerSlope.S σ (coeffs σ q a v x u)

theorem regular (σ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ params, ∀ z ∈ region, ∀ q ∈ Icc 0 δ,
      Regular σ q b.1 b.2 z.1 := by
  have hc : IsCompact (params ×ˢ region) := (isCompact_Icc.prod isCompact_Icc).prod compact_region
  let f := fun y : ℝ × Z × Z => (y.1,y.2.1)
  let g := fun y : ℝ × Z × Z => coeffs σ y.1 y.2.1.1 y.2.1.2 y.2.2.1
    (center σ y.1 y.2.1.1 y.2.1.2)
  let V := fun y : ℝ × Z × Z => Regular σ y.1 y.2.1.1 y.2.1.2 y.2.2.1
  have hf : Continuous f := continuous_fst.prodMk continuous_snd.fst
  suffices h : ∀ p ∈ params ×ˢ region, ∀ᶠ y in 𝓝 ((0,p) : ℝ × Z × Z), V y by
    obtain ⟨δ,hδ,hd⟩ := InnerTaylor.tube hc h
    exact ⟨δ,hδ,fun b hb z hz => hd (b,z) ⟨hb,hz⟩⟩
  intro p _
  have hu : ContinuousAt (fun y : ℝ × Z × Z => center σ y.1 y.2.1.1 y.2.1.2) (0,p) :=
    ((InnerCenter.smooth σ p.1.1 p.1.2).1.comp (f := f) (0,p)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)).continuousAt
  have hg : ContinuousAt g (0,p) := continuousAt_snd.fst.prodMk_nhds
    ((continuousAt_fst.mul (hu.mul continuousAt_snd.snd.fst)).prodMk_nhds
      ((continuousAt_const.mul continuousAt_fst).mul hu))
  have ht : Tendsto g (𝓝 (0,p)) (𝓝 (InnerSlope.tip p.1.1 p.1.2)) := by
    rw [← show g (0,p) = InnerSlope.tip p.1.1 p.1.2 by simp [g,coeffs,InnerSlope.tip]]
    exact hg.tendsto
  filter_upwards [(hf.tendsto (0,p)).eventually (InnerCenter.smooth σ p.1.1 p.1.2).2.2,
    ht.eventually (InnerSlope.slope σ p.1.1 p.1.2).2.2] with y hy hy'
  exact ⟨hy.1,hy.2.1,hy.2.2,hy'⟩

private theorem centered (hs : σ = 1 ∨ σ = -1) (hq : 0 < q)
    (hh : Regular σ q a v x) (t : ℝ) :
    let u := center σ q a v
    inside σ a v q (u*x) t = im σ q a v x t u (1+σ*x) t := by
  intro u
  have hf : adjust σ a v (-σ*q*u) = -σ*q := hh.2.2.1
  have hd : adjust σ a v (q*(u*x)) - adjust σ a v (-σ*q*u) =
      (q*(u*x) - -σ*q*u) * InnerSlope.S σ (coeffs σ q a v x u) := hh.2.2.2
  have he : σ * adjust σ a v (q*(u*x)) + q =
      q*u*(1+σ*x) * InnerSlope.S σ (coeffs σ q a v x u) := by
    rw [hf] at hd
    rcases hs with rfl|rfl
    · linear_combination hd
    · linear_combination -hd
  apply mul_left_cancel₀ hq.ne'
  unfold inside im
  unfold adjust at he
  linear_combination -6*he

theorem norm_sq (hs : σ = 1 ∨ σ = -1) (hq : 0 < q)
    {b z : Z} (hh : Regular σ q b.1 b.2 z.1) (hz : 0 < radius σ z) :
    ‖model σ b.1 b.2 q (center σ q b.1 b.2 * z.1) z.2‖^2 =
      (z.2^2+(1+σ*z.1)^2) * Q σ (q,b,z,dir σ z) := by
  let u := center σ q b.1 b.2
  have hi : inside σ b.1 b.2 q (u*z.1) z.2 =
      radius σ z * im σ q b.1 b.2 z.1 z.2 u (dir σ z).1 (dir σ z).2 := by
    rw [centered hs hq hh]
    change im σ q b.1 b.2 z.1 z.2 u (1+σ*z.1) z.2 = _
    unfold im dir
    dsimp only
    field_simp
  have ht : z.2 = radius σ z * (dir σ z).2 := (mul_div_cancel₀ z.2 hz.ne').symm
  rw [← radius_sq,Complex.sq_norm,Complex.normSq_apply]
  change z.2*z.2 + inside σ b.1 b.2 q (u*z.1) z.2 * inside σ b.1 b.2 q (u*z.1) z.2 =
    radius σ z ^ 2 * ((dir σ z).2^2 + (im σ q b.1 b.2 z.1 z.2 u (dir σ z).1 (dir σ z).2)^2)
  rw [hi]
  conv_lhs => lhs; rw [ht]
  ring

def fixed (σ : ℝ) (k w : ℂ) := scaledKernel k w 1 (fun x => 1+σ*x)
def raw (H : Envelope) (σ : ℝ) (k w : ℂ) (q : ℝ) (b z : Z) :=
  (z.1:ℂ)^(w-1) * ((‖model σ b.1 b.2 q z.1 z.2‖^2:ℝ):ℂ)^k * H (q,b,z)

theorem factor (hs : σ = 1 ∨ σ = -1) (hq : 0 < q)
    {b z : Z} (hh : Regular σ q b.1 b.2 z.1) (hy : 0 < z.1) (hz : 0 < radius σ z)
    (H : Envelope) (k w : ℂ) :
    let u := center σ q b.1 b.2
    (u:ℂ) * raw H σ k w q b (u*z.1,z.2) =
      fixed σ k w z * lift H σ k w (q,b,z,dir σ z) := by
  intro u
  have hu : 0 < u := lt_trans (by norm_num) hh.1
  have ht : 0 ≤ Q σ (q,b,z,dir σ z) := by unfold Q positive; positivity
  have he : (u:ℂ)^(w-1) = (u:ℂ)^w / u := by
    rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hu.ne'),Complex.cpow_one]
  have hm : ‖model σ b.1 b.2 q (u*z.1) z.2‖^2 =
      (z.2^2+(1+σ*z.1)^2) * Q σ (q,b,z,dir σ z) := norm_sq hs hq hh hz
  simp only [raw,hm,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hu.le hy.le,
    Complex.mul_cpow_ofReal_nonneg (show 0 ≤ z.2^2+(1+σ*z.1)^2 by positivity) ht,
    fixed,scaledKernel,fibre,one_mul,lift,
    show U σ (q,b,z,dir σ z) = u from rfl,he]
  field_simp [Complex.ofReal_ne_zero.mpr hu.ne']

end Cue.InnerFactor

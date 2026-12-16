import Cue.ConeBounds
import Cue.OuterRemainder

/-!
# Outer integral of the actual transformed cone factor

Take a fixed direction on the outer semicircle. The smooth envelope
may include cutoffs, Jacobians, and the nonsingular part of the weight.
The power of the cone polynomial is handled explicitly, including
the faces where the radial and ratio coordinates vanish.
-/
noncomputable section
namespace Cue.ConeOuter

open Set Filter MeasureTheory Metric MixedTaylor OuterRemainder ConeBounds
open TripleCone hiding T
open scoped Topology ContDiff

variable {σ u t a v ρ ξ C δ L r : ℝ} {k w w₀ : ℂ} {H : Amplitude}

/-- An open set of allowed cutoff coordinates, including both faces. -/
def Valid (σ u t : ℝ) (x : Space) :=
  let a := x.1.1
  let v := x.1.2
  let ρ := x.2.1
  let ξ := x.2.2
  denom σ a (ρ*u) ≠ 0 ∧ 0 < TripleCone.T σ a (ρ*u) 0 ∧
    0 < TripleCone.T σ a (ρ*u) (ρ*t) ∧ 0 < ‖normalized σ a v ρ ξ u t‖

theorem valid_box (hs : σ = 1 ∨ σ = -1) (ha : |a| ≤ 1/48)
    (hv : v ∈ Icc (0:ℝ) 2) (hr : ρ ∈ Icc (0:ℝ) (1/4))
    (hξ : ξ ∈ Icc (0:ℝ) (1/4)) (hu : 0 ≤ u) (ht : u^2+t^2 = 1) :
    Valid σ u t ((a,v),ρ,ξ) := by
  have hc (y : ℝ) (hy : y^2 ≤ 1) : |ρ*y| ≤ 1/4 := by
    rw [abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 (show |y| ≤ 1 by nlinarith [sq_abs y])).trans hr.2
  have hb := hc u (by nlinarith [sq_nonneg t])
  obtain ⟨hd,hT⟩ := box hs ha hb (hc t (by nlinarith [sq_nonneg u]))
  have h₀ := (box hs ha hb (show |(0:ℝ)| ≤ 1/4 by norm_num)).2
  exact ⟨ne_of_gt (lt_of_lt_of_le (by norm_num) hd),lt_of_lt_of_le (by norm_num) h₀.1,
    lt_of_lt_of_le (by norm_num) hT.1,lt_of_lt_of_le (by norm_num)
      (ConeBounds.uniform hs ha hv hr hξ hu ht)⟩

def factor (σ u t : ℝ) (k : ℂ) (x : Space) :=
  power σ x.1.1 x.1.2 x.2.1 x.2.2 u t k

theorem smooth_factor {p : Space} (hp : Valid σ u t p) (k : ℂ) :
    ContDiffAt ℝ ∞ (factor σ u t k) p := by
  have ha : ContDiffAt ℝ ∞ (fun x : Space => x.1.1) p := contDiffAt_fst.fst
  have hv : ContDiffAt ℝ ∞ (fun x : Space => x.1.2) p := contDiffAt_fst.snd
  have hr : ContDiffAt ℝ ∞ (fun x : Space => x.2.1) p := contDiffAt_snd.fst
  have hx : ContDiffAt ℝ ∞ (fun x : Space => x.2.2) p := contDiffAt_snd.snd
  have hb := smooth_B (σ := σ) ha hv (hr.mul (contDiffAt_const (c := u))) hp.1 hp.2.1
  have hw := smooth_W (σ := σ) ha hv (hr.mul (contDiffAt_const (c := u)))
    (hr.mul (contDiffAt_const (c := t))) hp.1 hp.2.2.1 hp.2.1
  have hD : ContDiffAt ℝ ∞ (fun x : Space =>
      direction σ x.1.1 x.1.2 x.2.1 x.2.2 u t) p :=
    (contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_const.add
      ((((contDiffAt_const.mul ha).mul hr).mul contDiffAt_const).mul hb))).add hx)).add
      ((ha.mul contDiffAt_const).mul hw)
  let f := fun x : Space => ‖normalized σ x.1.1 x.1.2 x.2.1 x.2.2 u t‖^2
  have hf : ContDiffAt ℝ ∞ f p := by
    unfold f normalized
    simp_rw [Complex.sq_norm, Complex.normSq_apply]
    exact contDiffAt_const.add (hD.mul hD)
  have h : 0 < f p := sq_pos_of_pos hp.2.2.2
  have hd : DifferentiableOn ℂ (fun z : ℂ => z^k) Complex.slitPlane :=
    fun z hz => ((differentiableAt_id.cpow_const hz)).differentiableWithinAt
  have hg : ContDiffAt ℂ ∞ (fun z : ℂ => z^k) (f p : ℂ) :=
    (hd.analyticAt (Complex.isOpen_slitPlane.mem_nhds
      (Complex.ofReal_mem_slitPlane.mpr h))).contDiffAt
  exact (hg.restrict_scalars ℝ).comp p (Complex.ofRealCLM.contDiff.contDiffAt.comp p hf)

def amplitude (H : Amplitude) (σ u t : ℝ) (k : ℂ) : Amplitude :=
  fun p => H p * factor σ u t k p.2

theorem smooth (hh : ContDiff ℝ ∞ H)
    (hs : ∀ p ∈ tsupport H, Valid σ u t p.2) (k : ℂ) :
    ContDiff ℝ ∞ (amplitude H σ u t k) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases h : p ∈ tsupport H
  · exact hh.contDiffAt.mul ((smooth_factor (hs p h) k).comp p contDiffAt_snd)
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with x hx
    simp [amplitude,hx]

def raw (H : Amplitude) (σ u t C δ : ℝ) (k w : ℂ) (x : ℝ × ℝ) :=
  ∫ ρ in Ioc (C * (x.1*x.2)) δ,
    (ρ:ℂ)^w * H (w,x,ρ,x.1*x.2/ρ) *
      ((‖G σ x.1 x.2 (ρ*u) (ρ*t) (x.1*x.2)‖^2 : ℝ) : ℂ)^k

theorem raw_eq (H : Amplitude) (σ u t δ : ℝ) (k w : ℂ) {x : ℝ × ℝ}
    (hC : 1 ≤ C) (hx : x ∈ Outer.corner L) :
    raw H σ u t C δ k w x = main (amplitude H σ u t k) C δ (Cone.d w k) w x := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ρ hρ
  have hp : 0 < ρ := lt_trans (mul_pos (by linarith : 0 < C) (mul_pos hx.1.1 hx.2.1)) hρ.1
  have hr := Complex.ofReal_ne_zero.mpr hp.ne'
  have he := power_scale σ x.1 x.2 ρ (x.1*x.2/ρ) u t k
  rw [mul_div_cancel₀ _ hp.ne'] at he
  have hpow : ((↑(ρ^2:ℝ) : ℂ)^k) = (ρ:ℂ)^(2*k) := by
    rw [sq,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hp.le hp.le,two_mul,
      Complex.cpow_add _ _ hr]
  dsimp only
  rw [he,hpow]
  have hx' : (w,base x) + ρ • ((0:ℂ),eρ) + (x.1*x.2/ρ) • ((0:ℂ),eξ) =
      (w,x,ρ,x.1*x.2/ρ) := by simp [base,eρ,eξ]
  rw [hx',Cone.d,add_sub_cancel_right,Complex.cpow_add _ _ hr]
  simp only [amplitude,factor]
  ring

def difference (H : Amplitude) (σ u t : ℝ) (m n : ℕ) (C δ : ℝ)
    (k w : ℂ) (x : ℝ × ℝ) :=
  raw H σ u t C δ k w x - OuterAsymptotic.expansion (0,eρ) (0,eξ) m n C δ
    (x.1*x.2) (Cone.d w k) (amplitude H σ u t k) (w,base x)

/-- The complete weighted error for the cone polynomial, with an
arbitrary smooth envelope supported in the regular coordinate chart. -/
theorem integrated (hh : ContDiff ℝ ∞ H)
    (hs : ∀ p ∈ tsupport H, Valid σ u t p.2)
    (hg : ∀ x, DifferentiableOn ℂ (fun w => H (w,x)) (ball w₀ r))
    (hr : 0 < r) (k : ℂ) (hd : ∀ i : ℤ, Cone.d w₀ k ≠ (i:ℂ))
    (hC : 1 ≤ C) (hL : C * (2*L) ≤ δ) (hL' : 2*L ≤ 1/2) (hδ : δ ≤ 1) (hδ' : 0 < δ)
    (N : ℕ) :
    ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
      AnalyticAt ℂ (fun w => ∫ x in Outer.corner L,
        Outer.weighted (Cone.radial w k) x.1 x.2 (difference H σ u t m n C δ k w x)) w₀ ∧
      ∀ᶠ w in 𝓝 w₀, IntegrableOn (fun x => Outer.weighted (Cone.radial w k) x.1 x.2
        (difference H σ u t m n C δ k w x)) (Outer.corner L) := by
  have hh' (x : Space) : DifferentiableOn ℂ
      (fun w => amplitude H σ u t k (w,x)) (ball w₀ r) :=
    (hg x).mul_const (factor σ u t k x)
  obtain ⟨m,n,hm,hn,ha,hi⟩ := OuterRemainder.integrated (smooth hh hs k) hh'
    hr k hd hC hL hL' hδ hδ' N
  have hm' : MeasurableSet (Outer.corner L) := measurableSet_Ioo.prod measurableSet_Ioo
  have he (w : ℂ) : (fun x : ℝ × ℝ => Outer.weighted (Cone.radial w k) x.1 x.2
      (difference H σ u t m n C δ k w x)) =ᵐ[volume.restrict (Outer.corner L)]
      (fun x => Outer.weighted (Cone.radial w k) x.1 x.2
        (error (amplitude H σ u t k) m n C δ k w x)) := by
    filter_upwards [ae_restrict_mem hm'] with x hx
    rw [difference,error,raw_eq H σ u t δ k w hC hx]
  refine ⟨m,n,hm,hn,?_,hi.mono (fun w h => h.congr (he w).symm)⟩
  exact ha.congr (Eventually.of_forall fun w => integral_congr_ae (he w).symm)

/-- Uniform remainder on the entire open corner, for one fixed direction.
The raw integral includes the complex power of the transformed derivative. -/
theorem expansion (hh : ContDiff ℝ ∞ H)
    (hs : ∀ p ∈ tsupport H, Valid σ u t p.2)
    (hg : ∀ x, DifferentiableOn ℂ (fun w => H (w,x)) (ball w₀ r))
    (hr : 0 < r) (k : ℂ) (hd : ∀ i : ℤ, Cone.d w₀ k ≠ (i:ℂ))
    (hC : 1 ≤ C) (hL : C * (2*L) ≤ δ) (hδ : δ ≤ 1) (hδ' : 0 < δ) (N : ℕ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ ball w₀ s, ∀ x ∈ Outer.corner L,
        ‖difference H σ u t m n C δ k w x‖ ≤
          M * (x.1*x.2)^((N:ℝ) + min 0 (Cone.d w k).re) * (1 + |Real.log (x.1*x.2)|) := by
  have hb : Continuous base := by unfold base; fun_prop
  let K := base '' (Icc (0:ℝ) L ×ˢ Icc (0:ℝ) 2)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hb
  have hz : Differentiable ℂ (fun w => Cone.d w k) := by unfold Cone.d; fun_prop
  have hh' (x : Space) : DifferentiableOn ℂ
      (fun w => amplitude H σ u t k (w,x)) (ball w₀ r) :=
    (hg x).mul_const (factor σ u t k x)
  obtain ⟨s,hs₁,hs₂,m,n,hm,hn,_,_,M,hM,hb'⟩ :=
    OuterAsymptotic.analytic_asymptotic (smooth hh hs k) hh' eρ eξ hK hC hδ hδ'
      N hr hz.differentiableOn hd
  refine ⟨s,hs₁,hs₂,m,n,hm,hn,M,hM,?_⟩
  intro w hw x hx
  have hq := mul_pos hx.1.1 hx.2.1
  have hq' : x.1*x.2 ≤ 2*L := by
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul hx.1.2.le hx.2.2.le hx.2.1.le (hx.1.1.trans hx.1.2).le
  have hqδ := (mul_le_mul_of_nonneg_left hq' (by linarith : 0 ≤ C)).trans hL
  have hx' : base x ∈ K :=
    ⟨x,⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩,rfl⟩
  have h := hb' w hw _ hx' _ hq hqδ
  rw [OuterAsymptotic.integral,OuterFaces.J,intervalIntegral.integral_of_le hqδ] at h
  rw [difference,raw_eq H σ u t δ k w hC hx]
  exact h

end Cue.ConeOuter

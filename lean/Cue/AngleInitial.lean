import Cue.AngleJet

/-! # Holomorphy and radial regularity in the initial half-planes -/
noncomputable section
namespace Cue.AngleInitial
open ZeroLocus Torus Complex AngleSmooth AngleCubic AnglePower AngleShift AngleJet
open MeasureTheory Filter Set Metric
open scoped ContDiff ComplexConjugate Topology

variable {R : ℝ → ℝ} {W : Weight} {k : ℂ} {n : ℕ}

theorem initial (h : Path R) (hw : Nice W) (hk : 0 < k.re) (t : ℝ) :
    AnalyticAt ℂ (fun z => moment R W z t) k := by
  simp only [moment,pair,integrate,value]
  exact Haar.analytic_power cube_compact
    (((nice h).smooth.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2)
    (angular_integrable cube_compact hw.smooth.continuous t) (Or.inl hk)

theorem basic (h : Path R) (hw : Nice W) (hk : 0 < k.re) :
    Basic (moment R W) k := by
  refine ⟨initial h hw hk,?_⟩
  intro t
  let S := {p : ℂ × ℝ | 0 < p.1.re}
  let f (p : ℂ × ℝ) (a : Angles) := ((‖P R (p.2,a)‖^2 : ℝ):ℂ)^p.1 * W (p.2,a)
  have ho : IsOpen S := isOpen_lt continuous_const (continuous_re.comp continuous_fst)
  obtain ⟨d,hd,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (show (k,t) ∈ S from hk))
  have hf (p : ℂ × ℝ) (hp : p ∈ S) (a : Angles) :
      ContinuousAt (Function.uncurry f) (p,a) := by
    have hm : Continuous (fun x : (ℂ × ℝ) × Angles => (x.1.2,x.2)) :=
      continuous_fst.snd.prodMk continuous_snd
    have hb := (((nice h).smooth.continuous.comp hm).norm.pow 2).prodMk continuous_fst.fst
    exact ((Complex.continuousAt_ofReal_cpow _ _ (Or.inl hp)).comp
      (f := fun x : (ℂ × ℝ) × Angles => (‖P R (x.1.2,x.2)‖^2,x.1.1)) (x := (p,a))
      (hb.continuousAt (x := (p,a)))).mul (hw.smooth.continuous.comp hm).continuousAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ _).prod cube_compact).exists_bound_of_continuousOn
    (f := Function.uncurry f) (fun p hp => (hf p.1 (hs hp.1) p.2).continuousWithinAt)
  simp only [moment,pair,integrate,value]
  apply continuousAt_of_dominated (F := f) (bound := fun _ => C)
  · filter_upwards [ho.mem_nhds (show (k,t) ∈ S from hk)] with p hp
    have hc : Continuous (f p) := continuous_iff_continuousAt.mpr fun a =>
      (hf p hp a).comp (f := fun a => (p,a)) (continuous_const.prodMk continuous_id).continuousAt
    exact hc.aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds (k,t) hd] with p hp
    exact (ae_restrict_mem cube_compact.measurableSet).mono fun a ha => hC (p,a) ⟨hp,ha⟩
  · exact integrableOn_const cube_compact.measure_lt_top.ne
  · exact Eventually.of_forall fun a => (hf (k,t) hk a).comp (f := fun p => (p,a))
      (continuous_id.prodMk continuous_const).continuousAt

def speed (R : ℝ → ℝ) (p : Point) :=
  dt (P R) p * conj (P R p) + P R p * conj (dt (P R) p)

theorem speed_nice (h : Path R) : Nice (speed R) :=
  ((nice h).time.mul (nice h).star).add ((nice h).mul (nice h).time.star)

theorem radial (h : Path R) (hw : Nice W) (hk : 1 < k.re) :
    deriv (moment R W k) =
      fun t => k * moment R (fun p => speed R p * W p) (k-1) t + moment R (dt W) k t := by
  have hc : ContDiff ℝ 1 (K R k) := smooth (m := 1) h (by norm_num; linarith)
  have ha : 0 < (k-1).re := by rw [sub_re,one_re]; linarith
  have hb := (smooth (m := 0) h
    (k := k-1) (by rw [Nat.cast_zero];linarith)).continuous
  have he (p : Point) :
      dt (fun q => K R k q * W q) p =
        k * (K R (k-1) p * (speed R p * W p)) + K R k p * dt W p := by
    have h₁ := direction h ha p (1,0)
    rw [sub_add_cancel] at h₁
    change dt (K R k * W) p = _
    simp only [dt,speed,fderiv_mul (hc.differentiable_one p) (hw.diff p),
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,h₁]
    ring
  funext t
  have h₁ := (angular_integrable cube_compact (hb.mul ((speed_nice h).mul hw).smooth.continuous) t).const_mul k
  have h₂ := angular_integrable cube_compact (hc.continuous.mul hw.time.smooth.continuous) t
  simp only [Pi.mul_apply] at h₁ h₂
  unfold moment pair integrate
  rw [(hasDerivAt_integral cube_compact (F := fun p => K R k p * W p) (hc.mul hw.one) t).deriv]
  simp only [he,integral_add h₁ h₂,integral_const_mul]

theorem cd (h : Path R) (hw : Nice W) (hk : (n:ℝ) < k.re) :
    ContDiff ℝ n (moment R W k) :=
  contDiff_integral cube_compact ((smooth (m := n) h
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (n:ℝ) < 2*k.re)).mul
    (contDiff_infty.mp hw.smooth n))

theorem reg (h : Path R) (hw : Nice W) (hk : (n:ℝ) < k.re) :
    Reg n (moment R W) k := by
  have hs {l : ℕ} {V : Weight} {y : ℂ} (hv : Nice V) (hy : (l:ℝ) < y.re) :
      ∀ᶠ z in 𝓝 y, ContDiff ℝ l (moment R V z) :=
    (show ∀ᶠ z in 𝓝 y, (l:ℝ) < z.re from
      (isOpen_lt continuous_const continuous_re).mem_nhds hy).mono fun _ hz => cd h hv hz
  induction n generalizing W k with
  | zero =>
    have hu := basic h hw (by simpa using hk)
    refine ⟨hs hw hk,fun j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj]
    simpa only [AngleJet.jet,iteratedDeriv_zero] using hu
  | succ n ih =>
    apply AngleJet.succ (hs hw hk) (basic h hw (lt_of_le_of_lt (Nat.cast_nonneg _) hk))
    rw [Nat.cast_succ] at hk
    have hx : 1 < k.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h₁ := ih (k := k-1) ((speed_nice h).mul hw) (by rw [sub_re,one_re]; linarith)
    have h₂ := ih (k := k) hw.time (by linarith)
    apply (((h₁.change (c := fun z => z-1) (analyticAt_id.sub analyticAt_const)).mul
      (c := fun z => z) analyticAt_id).add h₂).congr
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hx] with z hz
    exact (radial h hw hz).symm

end Cue.AngleInitial

import Cue.IContClear

/-! # Integrands for the cleared and continued corner remainder -/
noncomputable section
namespace Cue.IContControl

open IContBase IContActual IContNear IContExpansion IContDecomp IContClear IContMeas InnerFactor
open Set Filter Mellin MeasureTheory
open scoped Topology ContDiff

variable {K V : Set ℂ} {H : Envelope} {σ : ℝ} {k : ℂ} {b : Z} {m : ℕ}

theorem analytic (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hK : IsCompact K)
    (ho : IsOpen V) (hi : V ⊆ K) (m : ℕ) (hp : ∀ w ∈ K, 0 < w.re + m) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params, AnalyticOnNhd ℂ (F H σ k m q b) V := by
  let W : InnerParameters.Weight := fun p => far m H p.2
  let P := fun w : ℂ => (k,w+(m:ℂ))
  have hc : IsCompact (P '' K) := hK.image (continuous_const.prodMk
    (continuous_id.add continuous_const))
  have hd : P '' K ⊆ InnerMajorant.Domain := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨hk,by simpa [P] using hp w hw⟩
  have hm := InnerHolomorphic.analytic
    (show ContDiff ℝ ∞ W from (smooth_far m hH).comp contDiff_snd)
    (fun _ _ => support_far m h) hs hc hd ho
    (show MapsTo P V (P '' K) from fun _ hw => mem_image_of_mem _ (hi hw))
    (show DifferentiableOn ℂ P V by unfold P; fun_prop)
    (fun x => differentiableOn_const (far m H x))
  filter_upwards [hm,(gd (IContNear.good hH hs k) m).row_smooth] with q hq hq'
  intro b hb w hw
  apply AnalyticAt.add _ ((diff m).analyticAt w |>.mul (hq b hb w hw))
  have ha := Endpoint.ac_pos (smooth_profile (hq' b hb)) (s := w + m)
    (by simpa using hp w (hi hw))
  have hh : AnalyticAt ℂ (fun z : ℂ => z + m) w := analyticAt_id.add analyticAt_const
  exact (analyticAt_const (v := (-1:ℂ)^m)).mul (ha.comp (f := fun z : ℂ => z + m) hh)

theorem coeff_analytic (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hK : IsCompact K)
    (ho : IsOpen V) (hi : V ⊆ K) (m : ℕ) (hp : ∀ w ∈ K, 0 < w.re + m)
    (hb : b ∈ params) (j : ℕ) : DifferentiableOn ℂ (G H σ k m j b) V := by
  apply InnerAnalytic.extract ho (f := fun q => F H σ k m q b) (c := fun j => G H σ k m j b)
  · filter_upwards [analytic hH h hs hk hK ho hi m hp] with q hq
    exact (hq b hb).differentiableOn
  intro N
  obtain ⟨C,hC,he⟩ := IContClear.uniform hH h hs hk hK m hp N
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with q hq
  exact fun w hw => hq b hb w (hi hw)

def error (H : Envelope) (σ : ℝ) (k : ℂ) (m N : ℕ) (w : ℂ) (b : Z) :=
  F H σ k m (b.1*b.2) b w -
    ∑ j ∈ Finset.range N, ((b.1*b.2:ℝ):ℂ)^j * G H σ k m j b w

def weight (k w : ℂ) (b : Z) (u : ℂ) :=
  Outer.weighted (Cone.radial w k) b.1 b.2 (((b.1*b.2:ℝ):ℂ)^(Cone.d w k) * u)

def weighted (H : Envelope) (σ : ℝ) (k : ℂ) (m N : ℕ) (w : ℂ) (b : Z) :=
  weight k w b (error H σ k m N w b)

theorem measurable (hH : ContDiff ℝ ∞ H) (hs : σ = 1 ∨ σ = -1)
    (k : ℂ) (m : ℕ) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ w : ℂ, 0 < w.re + m →
      ∀ N : ℕ, M L (weighted H σ k m N w) := by
  let R := D^[m] (trunc H σ k)
  have hg : Good R := gd (IContNear.good hH hs k) m
  filter_upwards [value_meas hg 0,coeff_meas hg 0] with L hL hL'
  intro w hw N
  let W : InnerParameters.Weight := fun p => far m H p.2
  have hW : ContDiff ℝ ∞ W := (smooth_far m hH).comp contDiff_snd
  have hF : M L (fun b => F H σ k m (b.1*b.2) b w) :=
    ((hL (w+m) (by simpa using hw)).const_mul ((-1:ℂ)^m)).add
      ((InnerCorner.measurable_value hW σ (k,w+m)).aestronglyMeasurable.const_mul (rise m w))
  have hG (j : ℕ) : M L (fun b => G H σ k m j b w) :=
    ((hL' j (w+m)).const_mul ((-1:ℂ)^m)).add
      ((InnerCorner.measurable_coeff hW σ (k,w+m) j).aestronglyMeasurable.const_mul (rise m w))
  have hE : M L (error H σ k m N w) := by
    apply hF.sub
    apply Finset.aestronglyMeasurable_fun_sum
    exact fun j _ => AEStronglyMeasurable.mul (by fun_prop) (hG j)
  have hm : Measurable (fun b : Z => (b.1:ℂ)^(Cone.radial w k) *
      (Real.sqrt (b.2*(2-b.2)):ℂ)) := by fun_prop
  have ht : Measurable (fun b : Z => ((b.1*b.2:ℝ):ℂ)^(Cone.d w k)) := by fun_prop
  exact hm.aestronglyMeasurable.mul (ht.aestronglyMeasurable.mul hE)

theorem bound {w : ℂ} {n : ℕ} {u : ℂ}
    (hd : 0 ≤ (Cone.d w k).re + n) (hr : 0 ≤ (Cone.radial w k).re + n)
    (hb : b ∈ params) (ha : 0 < b.1) (hv : 0 < b.2)
    {C : ℝ} (hC : 0 ≤ C) (hu : ‖u‖ ≤ C*(b.1*b.2)^(n+n)) :
    ‖weight k w b u‖ ≤ C*2^n := by
  have hq := mul_pos ha hv
  have hq' : b.1*b.2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hb.2.2 ha.le).trans (by linarith [hb.1.2])
  have hs : Real.sqrt (b.2*(2-b.2)) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (b.2-1)])
  have ha' : b.1^(Cone.radial w k).re * b.1^n ≤ 1 := by
    rw [← Real.rpow_natCast,← Real.rpow_add ha]
    exact Real.rpow_le_one ha.le (by linarith [hb.1.2]) hr
  have hd' : (b.1*b.2)^(Cone.d w k).re * (b.1*b.2)^n ≤ 1 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hq]
    exact Real.rpow_le_one hq.le hq' hd
  rw [weight,Outer.weighted,norm_mul,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ha,
    Complex.norm_cpow_eq_rpow_re_of_pos hq,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
    (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [pow_add]
  calc
    _ = (b.1^(Cone.radial w k).re * b.1^n) *
        ((b.1*b.2)^(Cone.d w k).re * (b.1*b.2)^n) * (C*b.2^n) := by rw [mul_pow]; ring
    _ ≤ 1 * (C * 2^n) := mul_le_mul (mul_le_one₀ ha' (by positivity) hd')
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hb.2.2 _) hC)
      (by positivity) zero_le_one
    _ = _ := one_mul _

end Cue.IContControl

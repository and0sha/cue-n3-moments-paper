import Cue.OriginPair

/-! # Analytic candidates in the radius and its square -/
noncomputable section
namespace Cue.OriginSeries
open Complex Filter Set OriginRecurrence OriginPair OriginTaylor FormalMultilinearSeries
open scoped Topology NNReal ENNReal

def F := series A
def H := series (fun k n => A k (2*n))
def realF (k : ℂ) (r : ℝ) := F k r

variable {z s k : ℂ}

theorem joint (k : ℂ) (hz : ‖z‖ < 1/3) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (k,z) := by
  obtain ⟨R,hr,hR⟩ := exists_between hz
  obtain ⟨L,hL⟩ := exists_gt ‖k‖
  obtain ⟨M,_,hm⟩ := OriginDisk.uniform ((norm_nonneg _).trans_lt hr) hR L
  exact OriginPair.joint entire hL hr hm

theorem square_joint (k : ℂ) (hs : ‖s‖ < 1/9) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => H p.1 p.2) (k,s) := by
  have h : Real.sqrt ‖s‖ < 1/3 := (Real.sqrt_lt (norm_nonneg _) (by norm_num)).mpr (by linarith)
  obtain ⟨R,hr,hR⟩ := exists_between h
  obtain ⟨L,hL⟩ := exists_gt ‖k‖
  have hp := (Real.sqrt_nonneg _).trans_lt hr
  obtain ⟨M,_,hm⟩ := OriginDisk.uniform hp hR L
  refine OriginPair.joint (f := fun k n => A k (2*n)) (M := M) (fun w n => entire w (2*n))
    hL ((Real.sqrt_lt (norm_nonneg _) hp.le).mp hr) ?_
  intro w hw n
  rw [← pow_mul]
  exact hm _ hw _

theorem radial (k : ℂ) (hz : ‖z‖ < 1/3) : AnalyticAt ℂ (F k) z :=
  (joint k hz).comp ((analyticAt_const (v := k)).prod analyticAt_id)

theorem parameter (k : ℂ) (hz : ‖z‖ < 1/3) : AnalyticAt ℂ (fun w => F w z) k :=
  (joint k hz).comp (f := fun w => (w,z)) (analyticAt_id.prod (analyticAt_const (v := z)))

theorem square (k : ℂ) (hs : ‖s‖ < 1/9) : AnalyticAt ℂ (H k) s :=
  (square_joint k hs).comp ((analyticAt_const (v := k)).prod analyticAt_id)

theorem summable (k : ℂ) (hz : ‖z‖ < 1/3) : Summable (fun n => A k n * z^n) := by
  obtain ⟨R,hr,hR⟩ := exists_between hz
  have hp := (norm_nonneg _).trans_lt hr
  obtain ⟨M,_,hm⟩ := OriginDisk.uniform hp hR ‖k‖
  refine (geom (M := M) (norm_nonneg _) hr).of_norm_bounded ?_
  intro n
  rw [norm_mul,norm_pow]
  calc
    _ = ‖A k n‖ * R^n * (‖z‖/R)^n := by rw [div_pow];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hm _ le_rfl n) (by positivity)

theorem even (k : ℂ) (hz : ‖z‖ < 1/3) : H k (z^2) = F k z := by
  have hf := summable k hz
  have he := hf.comp_injective (i := fun n => 2*n) (by intro i j h;dsimp at h;omega)
  have ho := hf.comp_injective (i := fun n => 2*n+1) (by intro i j h;dsimp at h;omega)
  have ht := tsum_even_add_odd (f := fun n => A k n * z^n) he ho
  simpa only [H,F,series,OriginRecurrence.odd k (odd_two_mul_add_one _),zero_mul,
    tsum_zero,add_zero,pow_mul] using ht

theorem expansion (k : ℂ) : HasFPowerSeriesAt (F k) (ofScalars ℂ (A k)) 0 := by
  let p := ofScalars ℂ (A k)
  obtain ⟨M,_,hm⟩ := OriginDisk.uniform (q := 1/4) (by norm_num) (by norm_num) ‖k‖
  have hp : (↑(1/4:ℝ≥0):ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound M
    intro n
    simpa only [p,ofScalars_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hm k le_rfl n
  have he : F k = p.sum := by
    funext x
    change F k x = ofScalarsSum (A k) x
    rw [ofScalars_sum_eq]
    simp only [smul_eq_mul,F,series]
  rw [he]
  exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hp)).hasFPowerSeriesAt

theorem coefficients (k : ℂ) : a (realF k) = A k := by
  have hf := (expansion k).analyticAt
  have he := ofScalars_series_injective ℂ ℂ
    (hf.hasFPowerSeriesAt.eq_formalMultilinearSeries (expansion k))
  funext n
  exact (OriginTaylor.trace hf n).trans (congrFun he n)

end Cue.OriginSeries

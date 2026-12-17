import Cue.OriginDisk
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # A Banach-space pairing for normally convergent parameter series

At an intermediate radius q, store the coefficients times qⁿ in a
bounded sequence. Evaluation at z is a convergent sum of coordinate
functionals with factors (z/q)ⁿ. Both maps are analytic in one complex
variable, and the continuous bilinear pairing gives joint analyticity. -/
noncomputable section
namespace Cue.OriginPair
open Complex Filter Set Metric
open scoped Topology BoundedContinuousFunction

abbrev Seq := ℕ →ᵇ ℂ
abbrev Dual := Seq →L[ℂ] ℂ
def ev (n : ℕ) : Dual := BoundedContinuousFunction.evalCLM ℂ n

def basis (n : ℕ) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun m : ℕ => if n = m then (1:ℂ) else 0) 1
    (by intro m;by_cases h : n = m <;> simp [h])

theorem ev_bound (n : ℕ) : ‖ev n‖ ≤ 1 :=
  (ev n).opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact x.norm_coe_le_norm n

theorem basis_bound (n : ℕ) : ‖basis n‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro m
  change ‖if n = m then (1:ℂ) else 0‖ ≤ 1
  split <;> simp

def entry (f : ℂ → ℕ → ℂ) (q : ℝ) (n : ℕ) (k : ℂ) : Seq :=
  (f k n * (q:ℂ)^n) • basis n

def functional (q : ℝ) (n : ℕ) (z : ℂ) : Dual :=
  (z/(q:ℂ))^n • ev n

def left (f : ℂ → ℕ → ℂ) (q : ℝ) (k : ℂ) := ∑' n : ℕ, entry f q n k
def right (q : ℝ) (z : ℂ) := ∑' n : ℕ, functional q n z
def series (f : ℂ → ℕ → ℂ) (k z : ℂ) := ∑' n : ℕ, f k n * z^n

variable {f : ℂ → ℕ → ℂ} {q R M L r : ℝ} {k z : ℂ}

theorem geom (h : 0 ≤ q) (hr : q < R) :
    Summable (fun n : ℕ => M * (q/R)^n) := by
  have hR := lt_of_le_of_lt h hr
  exact (hasSum_geometric_of_lt_one (by positivity : 0 ≤ q/R)
    ((div_lt_one hR).mpr hr)).summable.mul_left _

theorem entry_bound (hq : 0 < q) (hR : 0 < R) {n : ℕ} (h : ‖f k n‖ * R^n ≤ M) :
    ‖entry f q n k‖ ≤ M * (q/R)^n := by
  rw [entry,norm_smul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hq]
  calc
    _ ≤ ‖f k n‖ * q^n * 1 := by gcongr; exact basis_bound _
    _ = ‖f k n‖ * R^n * (q/R)^n := by rw [div_pow];field_simp
    _ ≤ _ := by gcongr

theorem functional_bound (hq : 0 < q) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖functional q n z‖ ≤ (r/q)^n := by
  rw [functional,norm_smul,norm_pow,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hq]
  exact (mul_le_of_le_one_right (by positivity) (ev_bound n)).trans (by gcongr)

theorem coord (h : Summable (fun n => entry f q n k)) (n : ℕ) :
    ev n (left f q k) = f k n * (q:ℂ)^n := by
  rw [left,(ev n).map_tsum h,tsum_eq_single n]
  · change (f k n * (q:ℂ)^n) • (if n = n then (1:ℂ) else 0) = _
    simp
  · intro m hm
    change (f k m * (q:ℂ)^m) • (if m = n then (1:ℂ) else 0) = _
    simp [hm]

theorem pair (hq : 0 < q) (h : Summable (fun n => entry f q n k))
    (h' : Summable (fun n => functional q n z)) :
    right q z (left f q k) = series f k z := by
  let e : Dual →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (left f q k)
  change e (∑' n, functional q n z) = _
  rw [e.map_tsum h',series]
  apply tsum_congr
  intro n
  change (z/(q:ℂ))^n * ev n (left f q k) = _
  rw [coord h,div_pow]
  have hne : (q:ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  field_simp

theorem joint_pair {u : ℂ → Seq} {v : ℂ → Dual} (ha : AnalyticAt ℂ u k)
    (hb : AnalyticAt ℂ v z) : AnalyticAt ℂ (fun p : ℂ × ℂ => v p.2 (u p.1)) (k,z) := by
  let e : Seq →L[ℂ] Dual →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ
  have h₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => u p.1) (k,z) := ha.comp analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun p : ℂ × ℂ => v p.2) (k,z) := hb.comp analyticAt_snd
  exact (e.analyticAt_bilinear _).comp (h₁.prod h₂)

theorem joint (hf : ∀ k n, AnalyticAt ℂ (fun w => f w n) k)
    (hL : ‖k‖ < L) (hz : ‖z‖ < R)
    (hm : ∀ w : ℂ, ‖w‖ ≤ L → ∀ n, ‖f w n‖ * R^n ≤ M) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => series f p.1 p.2) (k,z) := by
  obtain ⟨q,hzq,hqR⟩ := exists_between hz
  obtain ⟨r,hzr,hrq⟩ := exists_between hzq
  have hr := lt_of_le_of_lt (norm_nonneg _) hzr
  have hq := hr.trans hrq
  have hR := hq.trans hqR
  have hs := geom (M := M) hq.le hqR
  have ht := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ r/q)
    ((div_lt_one hq).mpr hrq)).summable
  have he (n : ℕ) (w : ℂ) (hw : ‖w‖ < L) : ‖entry f q n w‖ ≤ M * (q/R)^n :=
    entry_bound hq hR (hm w hw.le n)
  have hu (n : ℕ) (w : ℂ) (hw : ‖w‖ < r) : ‖functional q n w‖ ≤ (r/q)^n :=
    functional_bound hq hw.le n
  have h₁ : AnalyticAt ℂ (left f q) k := by
    have hd (n : ℕ) : DifferentiableOn ℂ (entry f q n) {w | ‖w‖ < L} := by
      intro w _
      exact (((hf w n).mul (analyticAt_const (v := (q:ℂ)^n))).smul
        (analyticAt_const (v := basis n))).differentiableAt.differentiableWithinAt
    have ho : IsOpen {w : ℂ | ‖w‖ < L} := isOpen_lt continuous_norm continuous_const
    exact (differentiableOn_tsum_of_summable_norm hs hd ho he).analyticAt (ho.mem_nhds hL)
  have h₂ : AnalyticAt ℂ (right q) z := by
    have hd (n : ℕ) : DifferentiableOn ℂ (functional q n) {w | ‖w‖ < r} := by
      intro w _
      have hf : AnalyticAt ℂ (fun x : ℂ => x/(q:ℂ)) w :=
        analyticAt_id.div analyticAt_const (ofReal_ne_zero.mpr hq.ne')
      exact ((hf.pow n).smul (analyticAt_const (v := ev n))).differentiableAt.differentiableWithinAt
    have ho : IsOpen {w : ℂ | ‖w‖ < r} := isOpen_lt continuous_norm continuous_const
    exact (differentiableOn_tsum_of_summable_norm (F := functional q) ht hd ho (fun n w hw => hu n w hw)).analyticAt (ho.mem_nhds hzr)
  refine (joint_pair h₁ h₂).congr ?_
  filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds
    (show ‖(k,z).1‖ < L from hL), (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
    (show ‖(k,z).2‖ < r from hzr)] with p hp h'p using
    pair hq (hs.of_norm_bounded (fun n => he n _ hp)) (ht.of_norm_bounded (fun n => hu n _ h'p))

end Cue.OriginPair

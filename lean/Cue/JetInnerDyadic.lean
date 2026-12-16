import Cue.JetInnerSecond

/-! Integrable majorant after the dyadic cancellation in v.
The endpoint density √(2−v) is retained exactly. -/
noncomputable section
namespace Cue.JetInnerDyadic

open JetInnerControl InnerFactor JetInnerIntegral JetInnerFactor Cone Complex
open Set Filter MeasureTheory IContMeas
open scoped Topology ContDiff

variable {σ L C M ε a v : ℝ} {k w u t : ℂ} {b : Z} {f : ℝ → ℂ}

def halfV : Z ≃ₗ[ℝ] Z where
  toFun x := (x.1,x.2/2)
  invFun x := (x.1,x.2*2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_div]
  map_smul' r x := by simp [mul_div_assoc]

theorem half_mem (hb : b ∈ Outer.corner L) : halfV b ∈ Outer.corner L :=
  ⟨hb.1,half_pos hb.2.1,(half_le_self hb.2.1.le).trans_lt hb.2.2⟩

theorem half_meas {F : Z → ℂ} (hf : IContMeas.M L F) : IContMeas.M L (F ∘ halfV) :=
  hf.comp_quasiMeasurePreserving
    ((Measure.LinearMap.quasiMeasurePreserving volume (halfV : Z →ₗ[ℝ] Z)
      halfV.isUnit_det'.ne_zero).restrict (fun _ hb => half_mem hb))

def block (f : ℝ → ℂ) (σ : ℝ) (k : ℂ) (m : ℕ) (w : ℂ) (b : Z) :=
  term f σ k m w b - (2:ℂ)^(w-w₂ k) * term f σ k m w (halfV b)

theorem angular (hv : 0 < v) (hv' : v ≤ 2)
    (hu : ‖u‖ ≤ C*a*v) (hd : ‖u-2*t‖ ≤ C*a*v^2) :
    ‖(Real.sqrt (2-v):ℂ) * u - 2*(Real.sqrt (2-v/2):ℂ)*t‖ ≤ 3*C*a*v^2 := by
  let l := Real.sqrt (2-v)
  let r := Real.sqrt (2-v/2)
  have h₁ : 0 ≤ l := Real.sqrt_nonneg _
  have h₂ : 0 ≤ r := Real.sqrt_nonneg _
  have h₃ : l^2 = 2-v := Real.sq_sqrt (by linarith)
  have h₄ : r^2 = 2-v/2 := Real.sq_sqrt (by linarith)
  have hr : 1 ≤ r := by nlinarith
  have ht : r ≤ 2 := by nlinarith
  have hl : l ≤ r := by nlinarith
  have hh : r-l ≤ v := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  have he : ‖(l:ℂ)-r‖ ≤ v := by
    rw [← ofReal_sub,norm_real,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact hh
  change ‖(l:ℂ)*u - 2*r*t‖ ≤ _
  rw [show (l:ℂ)*u - 2*r*t = ((l:ℂ)-r)*u + r*(u-2*t) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₂]
  apply (add_le_add (mul_le_mul he hu (norm_nonneg _) hv.le)
    (mul_le_mul ht hd (norm_nonneg _) (by norm_num))).trans
  exact le_of_eq (by ring)

theorem term_eq (ha : 0 < a) (hv : 0 < v) (m : ℕ) :
    term f σ k m w (a,v) =
      f a * ((a:ℂ)^(A k 0 w-1) * (v:ℂ)^(w-w₂ k-1)) *
      ((Real.sqrt (2-v):ℂ) * err σ k m w (a,v)) := by
  have he := JetInnerFactor.split ha hv (fun _ => 1) k 0 (err σ k m w (a,v)) w
  simp only [separated,ra,av,B,pow_zero,one_mul,mul_one,Nat.cast_zero,add_zero] at he
  rw [term,he]
  ring

theorem block_eq (ha : 0 < a) (hv : 0 < v) (m : ℕ) :
    block f σ k m w (a,v) =
      f a * ((a:ℂ)^(A k 0 w-1) * (v:ℂ)^(w-w₂ k-1)) *
      ((Real.sqrt (2-v):ℂ) * err σ k m w (a,v) -
        2*(Real.sqrt (2-v/2):ℂ)*err σ k m w (a,v/2)) := by
  have he : (2:ℂ)^(w-w₂ k) * ((v/2:ℝ):ℂ)^(w-w₂ k-1) =
      2*(v:ℂ)^(w-w₂ k-1) := by
    have ht := mul_cpow_ofReal_nonneg (show (0:ℝ) ≤ 2 by norm_num)
      (half_pos hv).le (w-w₂ k-1)
    rw [← ofReal_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),ofReal_ofNat] at ht
    rw [ht,cpow_sub (w-w₂ k) 1 (by norm_num : (2:ℂ) ≠ 0),cpow_one]
    ring
  rw [block,term_eq ha hv,show halfV (a,v) = (a,v/2) from rfl,term_eq ha (half_pos hv)]
  linear_combination -f a * (a:ℂ)^(A k 0 w-1) *
    (Real.sqrt (2-v/2):ℂ) * err σ k m w (a,v/2) * he

def major (ε M C : ℝ) (b : Z) :=
  C * (2:ℝ)^M * (‖(b.1:ℂ)^((1/2:ℂ)-1)‖ * ‖(b.2:ℂ)^((ε:ℂ)-1)‖)

theorem integrable (he : 0 < ε) (hl : 0 < L) (M C : ℝ) : IntegrableOn (major ε M C) (Outer.corner L) := by
  have hi {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
      IntegrableOn (fun t : ℝ => (t:ℂ)^(z-1)) (Ioo 0 x) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le]
    exact intervalIntegral.intervalIntegrable_cpow' (by norm_num; linarith)
  rw [IntegrableOn,Outer.corner,Measure.volume_eq_prod,← Measure.prod_restrict]
  exact ((hi hl (z := 1/2) (by norm_num)).norm.mul_prod
    (hi (show (0:ℝ)<2 by norm_num) (z := ε) he).norm).const_mul _

theorem estimate {P : ℝ} (hP : ‖f a‖ ≤ P) (ha : 0 < a) (ha' : a ≤ 1) (hv : 0 < v)
    (hv' : v ≤ 2) (hC : 0 ≤ C) (h₁ : -(1/2) ≤ (A k 0 w).re)
    (h₂ : ε ≤ (w-w₂ k).re + 2) (h₃ : (w-w₂ k).re + 2 - ε ≤ M)
    (hu : ‖u‖ ≤ 3*C*a*v^2) :
    ‖f a * ((a:ℂ)^(A k 0 w-1) * (v:ℂ)^(w-w₂ k-1)) * u‖ ≤ major ε M (3*C*P) (a,v) := by
  have hP' := (norm_nonneg _).trans hP
  have hr : a^(A k 0 w-1).re * a ≤ a^((1/2:ℂ)-1).re := by
    nth_rw 2 [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    apply Real.rpow_le_rpow_of_exponent_ge ha ha'
    norm_num
    linarith
  have ht : v^(w-w₂ k-1).re * v^2 ≤ (2:ℝ)^M * v^((ε:ℂ)-1).re := by
    have hh := (Real.rpow_le_rpow hv.le hv' (sub_nonneg.mpr h₂)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) h₃)
    apply (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hv.le ((ε:ℂ)-1).re)).trans' _
    rw [← Real.rpow_natCast,← Real.rpow_add hv,← Real.rpow_add hv]
    apply le_of_eq
    congr 1
    norm_num
    ring
  rw [major,norm_mul,norm_mul,norm_mul,
    norm_cpow_eq_rpow_re_of_pos ha,norm_cpow_eq_rpow_re_of_pos hv,
    norm_cpow_eq_rpow_re_of_pos ha,norm_cpow_eq_rpow_re_of_pos hv]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hP (by positivity))
    hu (norm_nonneg _) (by positivity)).trans
  convert mul_le_mul_of_nonneg_left (mul_le_mul hr ht (by positivity) (by positivity))
    (show 0 ≤ 3*C*P by positivity) using 1 <;> ring

theorem bound {m : ℕ} {P : ℝ} (hP : ‖f a‖ ≤ P) (ha : 0 < a) (ha' : a ≤ 1) (hv : 0 < v)
    (hv' : v ≤ 2) (hC : 0 ≤ C) (h₁ : -(1/2) ≤ (A k 0 w).re)
    (h₂ : ε ≤ (w-w₂ k).re + 2) (h₃ : (w-w₂ k).re + 2 - ε ≤ M)
    (hu : ‖err σ k m w (a,v)‖ ≤ C*a*v)
    (hd : ‖err σ k m w (a,v)-2*err σ k m w (a,v/2)‖ ≤ C*a*v^2) :
    ‖block f σ k m w (a,v)‖ ≤ major ε M (3*C*P) (a,v) := by
  rw [block_eq ha hv]
  exact estimate hP ha ha' hv hv' hC h₁ h₂ h₃ (angular hv hv' hu hd)

theorem shell_bound {m : ℕ} {P : ℝ} (hP : ‖f a‖ ≤ P) (ha : 0 < a) (ha' : a ≤ 1) (hv : 0 < v)
    (hv' : v ≤ 2) (hC : 0 ≤ C) (h₁ : -(1/2) ≤ (A k 0 w).re)
    (h₂ : ε ≤ (w-w₂ k).re + 2) (h₃ : (w-w₂ k).re + 2 - ε ≤ M)
    (hu : ‖err σ k m w (a,v)‖ ≤ C*a*v)
    (h : 1 ≤ v) :
    ‖term f σ k m w (a,v)‖ ≤ major ε M (3*C*P) (a,v) := by
  rw [term_eq ha hv]
  apply estimate hP ha ha' hv hv' hC h₁ h₂ h₃
  have hl := angular (t := 0) hv hv' hu
    (by simp; exact hu.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)))
  simpa only [mul_zero,sub_zero] using hl

end Cue.JetInnerDyadic

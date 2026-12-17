import Cue.JetBase

/-! # Bounded coefficients in each row of the recurrence
Divide the numerator and denominator by n^6 and use continuity at
1/n = 0. There are only finitely many j and m in the recurrence. -/
noncomputable section
namespace Cue.JetGrowth
open JetBase EdgeData EdgeFactors ResidueParameter Filter
open scoped Topology
variable {k z : ℂ} {m j n : ℕ}

def den (k z u : ℂ) := c k * (-z*u-1) * ((1-z)*u-1) * ((2-z)*u-1) *
  ((3*k-z+5)*u-1) * ((4*k-z+9)*u-1) * ((4*k-2*z+5)*u-2)

theorem den_nonzero_of_nonresonant (hk : Cone.Nonresonant k) (z : ℂ) : den k z 0 ≠ 0 := by
  simp [den,c_ne_of_nonresonant hk]

theorem den_nonzero (hk : k ∈ domain) (z : ℂ) : den k z 0 ≠ 0 :=
  den_nonzero_of_nonresonant hk.2 z

theorem den_eq (k z : ℂ) (hn : 0 < n) :
    den k z (n:ℂ)⁻¹ = ind k (-(z+n)) / (n:ℂ)^6 := by
  have hh : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold den ind
  field_simp
  ring

def num (z : ℂ) (j m : ℕ) (u : ℂ) :=
  (∏ i ∈ Finset.range j, (1 + (z-m-i)*u)) * u^(6-j)

theorem num_eq (z : ℂ) (hj : j ∈ Finset.range 7) (hm : m ≤ n) (hn : 0 < n) :
    num z j m (n:ℂ)⁻¹ = falling (z+↑(n-m)) j / (n:ℂ)^6 := by
  have hh : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h (i : ℕ) : 1 + (z-m-i)*(n:ℂ)⁻¹ = (z+↑(n-m)-i)*(n:ℂ)⁻¹ := by
    rw [Nat.cast_sub hm]
    field_simp
    ring
  have hj' : j ≤ 6 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp_rw [num,h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,
    mul_assoc,← pow_add,Nat.add_sub_of_le hj',falling,div_eq_mul_inv,inv_pow]

theorem bound_of_nonresonant (hk : Cone.Nonresonant k) (z : ℂ) (hj : j ∈ Finset.range 7) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, ‖falling (z+↑(n-m)) j / ind k (-(z+n))‖ ≤ C := by
  have hd : Continuous (den k z) := by unfold den;fun_prop
  have hN : Continuous (num z j m) := by unfold num;fun_prop
  have ht : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h : Tendsto (fun n : ℕ => falling (z+↑(n-m)) j / ind k (-(z+n))) atTop
      (𝓝 (num z j m 0 / den k z 0)) := by
    refine (((hN.tendsto 0).comp ht).div ((hd.tendsto 0).comp ht) (den_nonzero_of_nonresonant hk z)).congr' ?_
    filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with n hm hn
    simp only [Pi.div_apply,Function.comp_apply,num_eq z hj hm hn,den_eq k z hn]
    exact div_div_div_cancel_right₀ (pow_ne_zero 6 (Nat.cast_ne_zero.mpr hn.ne')) _ _
  obtain ⟨C,hC⟩ := h.norm.bddAbove_range
  exact ⟨C,fun n => hC (Set.mem_range_self n)⟩

theorem bound (hk : k ∈ domain) (z : ℂ) (hj : j ∈ Finset.range 7) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, ‖falling (z+↑(n-m)) j / ind k (-(z+n))‖ ≤ C :=
  bound_of_nonresonant hk.2 z hj m

end Cue.JetGrowth

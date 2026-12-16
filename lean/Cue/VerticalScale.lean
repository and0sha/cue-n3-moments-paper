import Cue.VerticalBeta

/-! # Factorized solutions of rational shift equations -/
noncomputable section
namespace Cue.VerticalScale
open Complex VerticalBeta

variable {z : ℂ} {a b c d e r u : ℝ}

theorem analytic_gamma (hz : 0 < z.re) : AnalyticAt ℂ Gamma z := by
  have h := (differentiable_one_div_Gamma.analyticAt z).inv
    (inv_ne_zero (Gamma_ne_zero_of_re_pos hz))
  change AnalyticAt ℂ (Gamma⁻¹)⁻¹ z at h
  rwa [inv_inv] at h

def Good (F : ℂ → ℂ) :=
  (∀ z : ℂ, -1 < z.re → AnalyticAt ℂ F z ∧ F z ≠ 0) ∧ Moderate F

theorem Good.mul {F G : ℂ → ℂ} (hf : Good F) (hg : Good G) :
    Good (fun z => F z * G z) :=
  ⟨fun z hz => ⟨(hf.1 z hz).1.mul (hg.1 z hz).1,mul_ne_zero (hf.1 z hz).2 (hg.1 z hz).2⟩,
    hf.2.mul hg.2⟩

theorem base (hr : 0 < r) : Good (fun z => (r:ℂ)^z) := by
  have he := ofReal_ne_zero.mpr hr.ne'
  have h : Differentiable ℂ (fun z : ℂ => (r:ℂ)^z) :=
    fun _ => DifferentiableAt.const_cpow (by fun_prop) (.inl he)
  exact ⟨fun z _ => ⟨h.analyticAt _,cpow_ne_zero_iff.mpr (.inl he)⟩,Moderate.base hr⟩

theorem quotient (ha : 0 ≤ a) (hb : 0 ≤ b) : Good (Q a b) := by
  refine ⟨fun z hz => ?_,moderate ha hb⟩
  have h (x : ℝ) (hx : 0 ≤ x) :
      AnalyticAt ℂ (fun k => Gamma (k+x+1)) z ∧ Gamma (z+x+1) ≠ 0 := by
    have hp : 0 < (z+x+1).re := by simp only [add_re,ofReal_re,one_re];linarith
    exact ⟨(analytic_gamma hp).comp (f := fun k : ℂ => k+x+1) (x := z)
      ((analyticAt_id.add analyticAt_const).add analyticAt_const),Gamma_ne_zero_of_re_pos hp⟩
  exact ⟨(h a ha).1.div (h b hb).1 (h b hb).2,div_ne_zero (h a ha).2 (h b hb).2⟩

theorem step (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z.re) :
    Q a b z * (z+b) = Q a b (z-1) * (z+a) := by
  have he (x : ℝ) (hx : 0 ≤ x) : z+x ≠ 0 := by
    intro hh
    have h := congrArg re hh
    rw [add_re,ofReal_re,zero_re] at h
    linarith
  unfold Q
  rw [Gamma_add_one _ (he _ ha),Gamma_add_one _ (he _ hb),
    show z-1+a+1 = z+a by ring,show z-1+b+1 = z+b by ring]
  rw [div_mul_eq_mul_div,mul_comm _ (z+b),mul_div_mul_left _ _ (he _ hb)]
  ring

def family (r a b c d e u : ℝ) (z : ℂ) :=
  (r:ℂ)^z * Q a b z * Q c d z * Q e u z

theorem combine (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hu : 0 ≤ u) :
    Good (family r a b c d e u) ∧ ∀ z : ℂ, 0 < z.re →
      family r a b c d e u z * ((z+b)*(z+d)*(z+u)) =
        family r a b c d e u (z-1) * ((r:ℂ)*(z+a)*(z+c)*(z+e)) := by
  refine ⟨(((base hr).mul (quotient ha hb)).mul (quotient hc hd)).mul
    (quotient he hu),fun z hz => ?_⟩
  have ht : (r:ℂ)^z = (r:ℂ)^(z-1)*r := by
    exact (congrArg ((r:ℂ)^·) (sub_add_cancel z 1).symm).trans
      ((cpow_add _ _ (ofReal_ne_zero.mpr hr.ne')).trans (by rw [cpow_one]))
  unfold family
  rw [ht]
  calc
    _ = (r:ℂ)^(z-1)*r * (Q a b z * (z+b)) * (Q c d z * (z+d)) *
        (Q e u z * (z+u)) := by ring
    _ = _ := by rw [step ha hb hz,step hc hd hz,step he hu hz];ring

end Cue.VerticalScale

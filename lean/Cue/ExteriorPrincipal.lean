import Cue.ExteriorSpectrum

/-! # Extract every negative Laurent coefficient by divided differences

An analytic germ U divided by the m-th power of the local coordinate
has the finite principal part below. The order bound m need not be sharp. -/
noncomputable section
namespace Cue.ExteriorPrincipal
open Complex Filter Set Function PrincipalPart Laurent
open scoped Topology

def rest (p : ℂ) (m : ℕ) (U : ℂ → ℂ) := (swap dslope p)^[m] U

def part (p : ℂ) (m : ℕ) (U : ℂ → ℂ) (w : ℂ) :=
  ∑ j ∈ Finset.range m, coeff p j U / (w-p)^(m-j)

variable {p w : ℂ} {U G V : ℂ → ℂ} {m : ℕ}

theorem analytic (hu : AnalyticAt ℂ U p) (m : ℕ) : AnalyticAt ℂ (rest p m U) p := by
  obtain ⟨_,h⟩ := hu
  exact (h.has_fpower_series_iterate_dslope_fslope m).analyticAt

theorem taylor (U : ℂ → ℂ) (p w : ℂ) (m : ℕ) :
    (∑ j ∈ Finset.range m, coeff p j U * (w-p)^j) + (w-p)^m * rest p m U w = U w := by
  induction m with
  | zero => simp [rest]
  | succ m ih =>
    have h := sub_smul_dslope (rest p m U) p w
    rw [smul_eq_mul] at h
    have he : rest p (m+1) U = dslope (rest p m U) p := by
      rw [rest,Function.iterate_succ_apply']
      rfl
    rw [Finset.sum_range_succ,he,pow_succ,mul_assoc _ (w-p),h]
    change _ + coeff p m U * (w-p)^m + (w-p)^m * (rest p m U w - coeff p m U) = U w
    linear_combination ih

theorem expansion (U : ℂ → ℂ) (m : ℕ) (hw : w ≠ p) :
    U w / (w-p)^m = part p m U w + rest p m U w := by
  have hn := sub_ne_zero.mpr hw
  rw [div_eq_iff (pow_ne_zero _ hn),add_mul,part,Finset.sum_mul]
  have he (j : ℕ) (hj : j ∈ Finset.range m) :
      coeff p j U / (w-p)^(m-j) * (w-p)^m = coeff p j U * (w-p)^j := by
    have hj' := (Finset.mem_range.mp hj).le
    rw [pow_sub₀ _ hn hj']
    field_simp
  rw [Finset.sum_congr rfl he,mul_comm (rest p m U w)]
  exact (taylor U p w m).symm

theorem split (hu : AnalyticAt ℂ U p) (hv : AnalyticAt ℂ V p)
    (hg : ∀ᶠ w in 𝓝[≠] p, G w = U w / (w-p)^m + V w) :
    Regular p (fun w => G w - part p m U w) := by
  refine ⟨fun w => rest p m U w + V w,(analytic hu m).add hv,?_⟩
  filter_upwards [hg,self_mem_nhdsWithin] with w he hw
  rw [he,expansion U m (show w ≠ p from hw)]
  abel

theorem divisible (hu : AnalyticAt ℂ U p) (hv : AnalyticAt ℂ V p)
    (he : ∀ᶠ w in 𝓝[≠] p, U w = (w-p)^m * V w) :
    ∀ j < m, coeff p j U = 0 := by
  induction m generalizing U with
  | zero => simp
  | succ m ih =>
    have ha : AnalyticAt ℂ (fun w => (w-p)^(m+1)*V w) p :=
      ((analyticAt_id.sub analyticAt_const).pow _).mul hv
    have h₀ : U p = 0 := by
      have h := ((hu.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        ha.continuousAt).mp he).eq_of_nhds
      simpa using h
    intro j hj
    cases j with
    | zero => exact h₀
    | succ j =>
      rw [coeff,Function.iterate_succ_apply]
      apply ih (show AnalyticAt ℂ (dslope U p) p from analytic hu 1) _ j (Nat.lt_of_succ_lt_succ hj)
      filter_upwards [he,self_mem_nhdsWithin] with z hz hn
      have h := sub_smul_dslope U p z
      rw [smul_eq_mul,h₀,sub_zero,hz,pow_succ',mul_assoc] at h
      exact mul_left_cancel₀ (sub_ne_zero.mpr (show z ≠ p from hn)) h

theorem criterion (hu : AnalyticAt ℂ U p) (hv : AnalyticAt ℂ V p)
    (hg : ∀ᶠ w in 𝓝[≠] p, G w = U w / (w-p)^m + V w) :
    Regular p G ↔ ∀ j < m, coeff p j U = 0 := by
  constructor
  · rintro ⟨H,ha,he⟩
    apply divisible hu (show AnalyticAt ℂ (fun w => H w - V w) p from ha.sub hv)
    filter_upwards [he,hg,self_mem_nhdsWithin] with w hw hx hn
    have hd := sub_ne_zero.mpr (show w ≠ p from hn)
    rw [← hw,hx,add_sub_cancel_right,mul_div_cancel₀ _ (pow_ne_zero _ hd)]
  intro he
  have h : part p m U = fun _ => 0 := by
    funext w
    exact Finset.sum_eq_zero fun j hj => by rw [he j (Finset.mem_range.mp hj),zero_div]
  simpa only [h,sub_zero] using split hu hv hg

end Cue.ExteriorPrincipal

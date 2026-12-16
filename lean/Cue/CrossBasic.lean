import Cue.PrincipalFinal
import Cue.EdgeResonance

/-! # Removable parameter poles and isolated resonances -/
noncomputable section
namespace Cue.CrossBasic
open Filter Set Metric Complex PrincipalPart ResidueParameter
open scoped Topology Real

variable {k : ℂ} {F : ℂ → ℂ}

theorem removable (hm : MeromorphicAt F k)
    (hb : ∃ B : ℝ, ∀ᶠ x in 𝓝[≠] k, ‖F x‖ ≤ B) : Regular k F := by
  obtain ⟨B,hb⟩ := hb
  obtain ⟨s,hs,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hm.eventually_analyticAt.and hb)
  have hi := differentiableOn_update_limUnder_of_bddAbove (f := F) hs
    (fun _ hx => (h hx).1.differentiableAt.differentiableWithinAt)
    ⟨B,by rintro _ ⟨x,hx,rfl⟩; exact (h hx).2⟩
  refine ⟨_,hi.analyticAt hs,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (Function.update_of_ne (show x ≠ k from hx) _ _).symm

theorem nearby (hk : -1 < k.re) : ∀ᶠ z in 𝓝[≠] k, z ∈ domain := by
  have h (a : ℂ) (ha : a ≠ 0) :
      ∀ᶠ z in 𝓝[≠] k, ∀ n : ℤ, a*z ≠ (n:ℂ) := by
    let g (z : ℂ) := sin (a*z*π)
    have hd : Differentiable ℂ g := by unfold g;fun_prop
    have he : ∀ᶠ z in 𝓝[≠] k, g z ≠ 0 := by
      refine (hd.analyticAt k).meromorphicAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
      intro hn
      have hx : g =ᶠ[𝓝 k] fun _ => 0 :=
        (hd.analyticAt k).frequently_zero_iff_eventually_zero.mp hn.frequently
      have han : AnalyticOnNhd ℂ g univ := fun x _ => hd.analyticAt x
      have h₀ := han.eqOn_of_preconnected_of_eventuallyEq
        (g := fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_univ
        (mem_univ k) hx (mem_univ ((1/2:ℂ)/a))
      simp only [g,mul_div_cancel₀ _ ha,one_div,← div_eq_inv_mul,Complex.sin_pi_div_two] at h₀
      exact one_ne_zero h₀
    filter_upwards [he] with z hz n h'
    exact hz (by simp only [g,h',sin_int_mul_pi])
  filter_upwards [h 4 (by norm_num),h 3 (by norm_num),mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const continuous_re).mem_nhds hk)] with z h₄ h₃ hz
  exact ⟨hz,h₄,h₃⟩

end Cue.CrossBasic

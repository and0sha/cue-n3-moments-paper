import Cue.BasisCoordinates

/-! # Constancy of the coordinates of an actual solution
Differentiate all six Cramer identities. The differential equation supplies
the missing seventh identity, so all derivatives of the coordinates vanish. -/
noncomputable section
namespace Cue.BasisSpan
open BasisRoots BasisCoordinates Matrix OrdEuler Filter Set
open scoped Topology

variable {a : ℕ → ℝ → ℂ} {t : ℝ} {y : Family} {f : ℝ → ℂ}

def Regular (a : ℕ → ℝ → ℂ) (y : Family) (f : ℝ → ℂ) (t : ℝ) :=
  (wronskian y t).det ≠ 0 ∧ a 6 t ≠ 0 ∧ Solves a f t ∧ ∀ i, Solves a (y i) t

theorem extend (h : Regular a y f t) {j : ℕ} (hj : j ≤ 6) :
    ∑ i, iteratedDeriv j (y i) t * coord y f i t = iteratedDeriv j f t := by
  rcases hj.eq_or_lt with rfl | hlt
  · obtain ⟨hn,ha,hf,hy⟩ := h
    have he : (∑ j ∈ Finset.range 7, a j t *
        ∑ i, iteratedDeriv j (y i) t * coord y f i t) =
        ∑ j ∈ Finset.range 7, a j t * iteratedDeriv j f t := by
      simp_rw [Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm,hf.2]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_mul,(hy i).2,zero_mul]
    simp only [show 7 = 6+1 by rfl,Finset.sum_range_succ _ 6] at he
    have hl : (∑ j ∈ Finset.range 6, a j t *
        ∑ i, iteratedDeriv j (y i) t * coord y f i t) =
        ∑ j ∈ Finset.range 6, a j t * iteratedDeriv j f t :=
      Finset.sum_congr rfl fun _ hj => congrArg (_ * ·) (represents hn f (Finset.mem_range.mp hj))
    rw [hl] at he
    exact mul_left_cancel₀ ha (add_left_cancel he)
  · exact represents h.1 f hlt

theorem stationary (h : ∀ᶠ x in 𝓝 t, Regular a y f x) :
    (fun i => deriv (coord y f i) t) = 0 := by
  have hr := h.self_of_nhds
  apply eq_zero_of_mulVec_eq_zero hr.1
  ext1 j
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((deriv_at (hr.2.2.2 i).1 j.isLt).hasDerivAt.fun_mul
      (coord_diff hr.1 hr.2.2.1.1 (fun l => (hr.2.2.2 l).1) i).hasDerivAt))
  have he : iteratedDeriv j.val f =ᶠ[𝓝 t] fun x =>
      ∑ i, iteratedDeriv j.val (y i) x * coord y f i x := by
    filter_upwards [h] with x hx using (represents hx.1 f j.isLt).symm
  have hh := (hd.congr_of_eventuallyEq he).unique (deriv_at hr.2.2.1.1 j.isLt).hasDerivAt
  simp only [← iteratedDeriv_succ,Finset.sum_add_distrib] at hh
  rw [extend hr j.isLt,add_eq_left] at hh
  exact hh

theorem span (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Regular a y f t) :
    ∃ v : Fin 6 → ℂ, ∀ᶠ t in 𝓝[>] (0:ℝ), f t = ∑ i, y i t * v i := by
  obtain ⟨δ,hδ,hreg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < δ at hδ
  obtain ⟨u,hu⟩ := nonempty_Ioo.mpr hδ
  refine ⟨fun i => coord y f i u,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hr : ∀ x ∈ Ioo 0 δ, Regular a y f x := fun _ hx => hreg hx
  have he (i : Fin 6) : coord y f i u = coord y f i t := by
    apply isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) δ).isPreconnected _ _ hu ht
    · intro x hx
      have hr' := hr x hx
      exact (coord_diff hr'.1 hr'.2.2.1.1 (fun l => (hr'.2.2.2 l).1) i).differentiableWithinAt
    · intro x hx
      exact congrFun (stationary (a := a) (y := y) (f := f)
        ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hx)).mono hr)) i
  simp_rw [he]
  simpa using (represents (hr t ht).1 f (show 0 < 6 by decide)).symm

end Cue.BasisSpan

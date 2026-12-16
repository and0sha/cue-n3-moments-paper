import Cue.MixedTaylor

/-!
# Uniform Taylor estimates requiring only smooth germs over a compact set

There is no support or smooth extension assumption off the zero section.
-/
noncomputable section
namespace Cue.InnerTaylor

open MixedTaylor Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem tube {K : Set E} {U : ℝ × E → Prop} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ p in 𝓝 ((0,x) : ℝ × E), U p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ q ∈ Icc 0 δ, U (q,x) := by
  have hin : {(0:ℝ)} ×ˢ K ⊆ interior {p | U p} := by
    rintro ⟨q,x⟩ hq
    have he : q = 0 := hq.1
    subst q
    exact mem_interior_iff_mem_nhds.mpr (h x hq.2)
  obtain ⟨u,w,ho,_,h₀,hk,hU⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hin
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (h₀ (mem_singleton (0:ℝ))))
  refine ⟨r,hr,?_⟩
  intro x hx q hq
  have hb : q ∈ Metric.closedBall (0:ℝ) r := by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hq.1]
    exact hq.2
  exact interior_subset (hU (show (q,x) ∈ u ×ˢ w from ⟨hr' hb,hk hx⟩))

theorem iterAt {F : E → ℂ} {p : E} (hf : ContDiffAt ℝ ∞ F p) (v : E) (n : ℕ) :
    ContDiffAt ℝ ∞ ((D v)^[n] F) p := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiffAt_const

private theorem bound {F : E → ℂ} (v p : E) (n : ℕ) {t M : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hd : ∀ x ∈ Icc 0 t, ∀ i : ℕ, i < n → DifferentiableAt ℝ ((D v)^[i] F) (p+x • v))
    (h : ∀ x ∈ Icc 0 t, ‖(D v)^[n] F (p + x • v)‖ ≤ M) :
    ‖R v n t F p‖ ≤ M * t^n := by
  induction n generalizing F t with
  | zero => simpa [R,T] using h t (right_mem_Icc.mpr ht)
  | succ n ih =>
    have h0 : R v (n+1) 0 F p = 0 := by
      simp [R,T,Finset.sum_range_succ', coeff]
    have hb (x : ℝ) (hx : x ∈ Icc 0 t) :
        ‖R v n x (D v F) p‖ ≤ M * t^n := by
      rw [Function.iterate_succ_apply] at h
      refine (ih hx.1 ?_ (fun y hy => h y ⟨hy.1,hy.2.trans hx.2⟩)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) hM)
      intro y hy i hi
      exact hd y ⟨hy.1,hy.2.trans hx.2⟩ (i+1) (by omega)
    have hh (x : ℝ) (hx : x ∈ Icc 0 t) :
        HasDerivWithinAt (fun z => R v (n+1) z F p) (R v n x (D v F) p) (Icc 0 t) x := by
      have ha : HasDerivAt (fun z : ℝ => p + z • v) v x := by
        simpa using (((hasDerivAt_id' x).smul_const v).const_add p)
      exact (((hd x hx 0 (by omega)).hasFDerivAt.comp_hasDerivAt x ha).sub
        (T_deriv F v p n x)).hasDerivWithinAt
    have hi := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hh hb
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    simpa [h0, Real.norm_of_nonneg ht, pow_succ, mul_assoc] using hi

theorem uniform {K : Set E} {F : ℝ × E → ℂ} (hK : IsCompact K)
    (hF : ∀ x ∈ K, ContDiffAt ℝ ∞ F (0,x)) (N : ℕ) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧
      (∀ j : ℕ, ContinuousOn (fun x : E => (D ((1,0) : ℝ × E))^[j] F (0,x)) K) ∧
      ∀ x ∈ K, ∀ q ∈ Icc 0 δ, ‖F (q,x) - T (1,0) N q F (0,x)‖ ≤ M*q^N := by
  let e : ℝ × E := (1,0)
  let U := fun p => ∀ j ∈ Finset.range (N+1), ContDiffAt ℝ 1 ((D e)^[j] F) p
  have hs (x : E) (hx : x ∈ K) : ∀ᶠ p in 𝓝 ((0,x) : ℝ × E), U p := by
    unfold U
    refine (eventually_all_finset _).mpr ?_
    intro j _
    have hj : ContDiffAt ℝ 1 ((D e)^[j] F) (0,x) := (iterAt (hF x hx) e j).of_le (by simp)
    exact hj.eventually (by simp)
  obtain ⟨δ,hδ,hh⟩ := tube hK hs
  have hc : ContinuousOn ((D e)^[N] F) (Icc 0 δ ×ˢ K) :=
    fun p hp => (hh _ hp.2 _ hp.1 N (by simp)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  refine ⟨δ,max M 0,hδ,le_max_right _ _,?_,?_⟩
  · intro j x hx
    exact ((iterAt (hF x hx) e j).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  intro x hx q hq
  have he (y : ℝ) : (0,x) + y • e = (y,x) := by simp [e]
  suffices ‖R e N q F (0,x)‖ ≤ max M 0 * q^N by rwa [R,he] at this
  refine bound e (0,x) N hq.1 (le_max_right _ _) ?_ ?_
  · intro y hy j hj
    rw [he]
    exact (hh x hx y ⟨hy.1,hy.2.trans hq.2⟩ j (by simp; omega)).differentiableAt one_ne_zero
  · intro y hy
    rw [he]
    exact (hM (y,x) ⟨⟨hy.1,hy.2.trans hq.2⟩,hx⟩).trans (le_max_left _ _)

end Cue.InnerTaylor

import Cue.EdgeRec

/-! # Meromorphic continuation of the actual CUE Mellin transform
The weak ODE controls both signs for all Re k > −1, without assuming
a chart decomposition or a Frobenius expansion. -/
noncomputable section
namespace Cue.EdgeMellin
open Filter Set MeasureTheory EdgeForm EdgeTranspose EdgeWeak EdgeData EdgeRec
open ResiduePhysical WeylCutoff Cone
open scoped Topology ContDiff

def profile (i : Bool) : Space i := by
  let g (s : ℝ) := χ (EdgeSeq.t (sign i) s)
  have hg : ContDiff ℝ ∞ g := smooth.comp (t_cont _)
  have hz : g =ᶠ[𝓝 (endpt i)] 0 := by
    have hc : 1/2 < EdgeSeq.t (sign i) (endpt i) := by
      cases i <;> norm_num [EdgeSeq.t,endpt,sign]
    filter_upwards [(t_cont _).continuous.continuousAt.eventually (lt_mem_nhds hc)]
      with s hs using away (le_of_lt hs)
  exact ⟨fun _ => g, .rad hg,fun _ => ⟨hg,hz,hz⟩⟩

def ray (i : Bool) (u : ℝ) := 1 + sign i*u

theorem ray_image (i : Bool) : ray i '' Ioo 0 (3/4) = I i := by
  ext s
  constructor
  · rintro ⟨x,⟨ha,hb⟩,rfl⟩
    cases i <;> norm_num [ray,I,l,r,endpt,sign] <;> constructor <;> linarith
  · intro hs
    refine ⟨EdgeSeq.t (sign i) s,?_,?_⟩
    · cases i <;> norm_num [ray,I,l,r,endpt,sign,EdgeSeq.t] at hs ⊢ <;> constructor <;> linarith
    · cases i <;> simp [ray,EdgeSeq.t,sign]

theorem initial_eq (i : Bool) (k w : ℂ) :
    initial k (profile i) (w-1) = mellin (physical i χ k) w := by
  have hd (u : ℝ) (_ : u ∈ Ioo (0:ℝ) (3/4)) :
      HasDerivWithinAt (ray i) (sign i) (Ioo 0 (3/4)) u := by
    apply HasDerivAt.hasDerivWithinAt
    simpa only [mul_one,ray] using (((hasDerivAt_id' u).const_mul (sign i)).const_add 1)
  have hi : InjOn (ray i) (Ioo 0 (3/4)) :=
    fun _ _ _ _ h => mul_left_cancel₀ (show sign i ≠ 0 by cases i <;> simp [sign]) (add_left_cancel h)
  have hs : |sign i| = 1 := by cases i <;> simp [sign]
  let f (u : ℝ) := (u:ℂ)^(w-1) • physical i χ k u
  have hz (u : ℝ) (hu : u ∉ Ioo (0:ℝ) (3/4)) : (Ioi 0).indicator f u = 0 := by
    by_cases h : 0 < u
    · have h' : 1/2 ≤ u := by
        have : 3/4 ≤ u := le_of_not_gt fun ha => hu ⟨h,ha⟩
        linarith
      rw [indicator_of_mem (show u ∈ Ioi 0 from h)]
      simp [f,physical,Strip.physical,away h']
    exact indicator_of_notMem h _
  rw [initial,M,← ray_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi,
    mellin,← integral_indicator measurableSet_Ioi,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  simp only [indicator_of_mem (show u ∈ Ioi 0 from hu.1),hs,one_smul]
  have he : EdgeSeq.t (sign i) (ray i u) = u := by
    cases i <;> simp [ray,EdgeSeq.t,sign]
  change Physical.original k (ray i u) * (weight (sign i) (w-1) (ray i u) *
    χ (EdgeSeq.t (sign i) (ray i u))) = _
  rw [weight,he]
  simp only [f,smul_eq_mul,physical,Strip.physical,ray]
  ring

def transform (i : Bool) (k w : ℂ) := continued k (profile i) (w-1)

variable {i : Bool} {k w : ℂ}

theorem agreement (i : Bool) (k : ℂ) (hw : 1 < w.re) :
    transform i k w = mellin (physical i χ k) w := by
  have hz : 0 < (w-1).re := by rw [Complex.sub_re,Complex.one_re]; linarith
  rw [transform,continued,Glue.agreement _ _ _ _ _ hz,initial_eq]

theorem meromorphic (i : Bool) (hk : -1 < k.re) : Meromorphic (transform i k) :=
  fun w => (EdgeRec.meromorphic hk (profile i) (w-1)).comp_analyticAt
    (g := fun w => w-1) (analyticAt_id.sub analyticAt_const)

theorem ind_zero (hk : -1 < k.re) (h : ind k w = 0) :
    w = 0 ∨ w = -1 ∨ w = -2 ∨ w = w₃ k ∨ w = w₄ k ∨ w = w₂ k := by
  unfold ind c at h
  simp only [mul_eq_zero] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h
  · norm_num at h
  · have h' := congrArg Complex.re h;norm_num at h';linarith
  · have h' := congrArg Complex.re h;norm_num at h';linarith
  · have h' := congrArg Complex.re h;norm_num at h';linarith
  · exact .inl h
  · exact .inr (.inl (by linear_combination h))
  · exact .inr (.inr (.inl (by linear_combination h)))
  · exact .inr (.inr (.inr (.inl (by unfold w₃;linear_combination h))))
  · exact .inr (.inr (.inr (.inr (.inl (by unfold w₄;linear_combination h)))))
  · exact .inr (.inr (.inr (.inr (.inr (by unfold w₂;linear_combination h/2)))))

theorem candidate (hk : -1 < k.re) (h : ¬AnalyticAt ℂ (transform i k) w) :
    ∃ j : ℕ, w+j = 0 ∨ w+j = w₄ k ∨ w+j = w₃ k ∨ w+j = w₂ k := by
  have hn : ¬AnalyticAt ℂ (continued k (profile i)) (w-1) :=
    fun ha => h (ha.comp (f := fun v : ℂ => v-1) (analyticAt_id.sub analyticAt_const))
  obtain ⟨j,hj⟩ := EdgeRec.pole hk _ hn
  rw [show w-1+j+1 = w+j by ring] at hj
  rcases ind_zero hk hj with he|he|he|he|he|he
  · exact ⟨j,.inl he⟩
  · exact ⟨j+1,.inl (by push_cast;linear_combination he)⟩
  · exact ⟨j+2,.inl (by push_cast;linear_combination he)⟩
  · exact ⟨j,.inr (.inr (.inl he))⟩
  · exact ⟨j,.inr (.inl he)⟩
  · exact ⟨j,.inr (.inr (.inr he))⟩

theorem analytic (i : Bool) (hk : -1 < k.re) (hw : 0 < w.re) :
    AnalyticAt ℂ (transform i k) w := by
  by_contra h
  obtain ⟨j,hj⟩ := candidate hk h
  have hpos : 0 < (w+j).re := by simpa using add_pos_of_pos_of_nonneg hw (Nat.cast_nonneg j)
  rcases hj with h|h|h|h <;> rw [h] at hpos <;> norm_num [w₄,w₃,w₂] at hpos <;> linarith

theorem continuation (i : Bool) (hk : -1 < k.re) :
    ∃ G : ℂ → ℂ, Meromorphic G ∧ (∀ w : ℂ, 0 < w.re → AnalyticAt ℂ G w) ∧
      (∀ w : ℂ, 1 < w.re → G w = mellin (physical i χ k) w) :=
  ⟨transform i k,meromorphic i hk,fun _ hw => analytic i hk hw,fun _ => agreement i k⟩

end Cue.EdgeMellin

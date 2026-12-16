import Cue.JetInnerFrozen

/-! A mixed estimate for the dyadic angular difference. One power of
the radial variable survives the gain of two angular powers. -/
noncomputable section
namespace Cue.JetInnerDifference

open Set InnerFactor MixedTaylor
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def delta (H : Z → ℂ) (a v : ℝ) :=
  H (a,v) - H (0,v) - (H (a,0) - H (0,0))

def diff (H : Z → ℂ) (a v : ℝ) :=
  delta H a v - 2 * delta H a (v/2)

def Bound (C : ℝ) (H : Z → ℂ) (a v : ℝ) :=
  ‖delta H a v‖ ≤ C*a*v ∧ ‖diff H a v‖ ≤ C*a*v^2

theorem mv {t C : ℝ} {F G : ℝ → ℂ} (ht : 0 ≤ t)
    (hd : ∀ u ∈ Icc 0 t, HasDerivAt F (G u) u) (hb : ∀ u ∈ Icc 0 t, ‖G u‖ ≤ C) :
    ‖F t - F 0‖ ≤ C*t := by
  have hh := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) hb (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [Real.norm_of_nonneg ht] using hh

theorem vertical {F G H : ℝ → ℂ} {v C : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ C)
    (hd : ∀ t ∈ Icc 0 v, HasDerivAt F (G t) t)
    (he : ∀ t ∈ Icc 0 v, HasDerivAt G (H t) t)
    (hg : ∀ t ∈ Icc 0 v, ‖G t‖ ≤ C) (hh : ∀ t ∈ Icc 0 v, ‖H t‖ ≤ C) :
    ‖F v - F 0‖ ≤ C*v ∧ ‖(F v - F 0) - 2*(F (v/2) - F 0)‖ ≤ (C+C)*v^2 := by
  refine ⟨mv hv hd hg,?_⟩
  let P := fun t => (F t - F 0) - 2*(F (t/2) - F 0)
  let Q := fun t => G t - G (t/2)
  have ht {t : ℝ} (h : t ∈ Icc 0 v) : t/2 ∈ Icc 0 v :=
    ⟨div_nonneg h.1 (by norm_num),(half_le_self h.1).trans h.2⟩
  have hp (t : ℝ) (h : t ∈ Icc 0 v) : HasDerivAt P (Q t) t := by
    have ha := ((hd _ (ht h)).scomp t ((hasDerivAt_id' t).div_const 2))
    apply (((hd t h).sub_const _).sub ((ha.sub_const (F 0)).const_mul 2)).congr_deriv
    simp only [Q,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  have hq (t : ℝ) (h : t ∈ Icc 0 v) : ‖Q t‖ ≤ (C+C)*v := by
    have hr (x : ℝ) (hx : x ∈ Icc 0 v) : ‖G x - G 0‖ ≤ C*v :=
      (mv hx.1 (fun y hy => he y ⟨hy.1,hy.2.trans hx.2⟩)
        (fun y hy => hh y ⟨hy.1,hy.2.trans hx.2⟩)).trans (mul_le_mul_of_nonneg_left hx.2 hc)
    rw [add_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (G 0) _).trans
    rw [norm_sub_rev (G 0)]
    exact add_le_add (hr t h) (hr _ (ht h))
  simpa [P,pow_two,mul_assoc] using mv hv hp hq

theorem estimate {S : Set X} (hs : IsCompact S) {F : Z × X → ℂ}
    (hf : ∀ p ∈ params ×ˢ S, ContDiffAt ℝ ∞ F p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ (a v : ℝ), 0 ≤ a → a ≤ 1/48 → 0 ≤ v → v ≤ 2 →
      Bound C (fun b => F (b,x)) a v := by
  let u : Z × X := ((1,0),0)
  let t : Z × X := ((0,1),0)
  let F₁ := D u F
  let G := D t F₁
  let H := D t G
  have h₁ (p) (hp : p ∈ params ×ˢ S) : ContDiffAt ℝ ∞ F₁ p := InnerTaylor.iterAt (hf p hp) u 1
  have hg (p) (hp : p ∈ params ×ˢ S) : ContDiffAt ℝ ∞ G p := InnerTaylor.iterAt (h₁ p hp) t 1
  have hh (p) (hp : p ∈ params ×ˢ S) : ContDiffAt ℝ ∞ H p := InnerTaylor.iterAt (hg p hp) t 1
  have hc : IsCompact (params ×ˢ S) := (isCompact_Icc.prod isCompact_Icc).prod hs
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (f := G)
    (fun p hp => (hg p hp).continuousAt.continuousWithinAt)
  obtain ⟨N,hN⟩ := hc.exists_bound_of_continuousOn (f := H)
    (fun p hp => (hh p hp).continuousAt.continuousWithinAt)
  let C := max (max M N) 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C+C,by positivity,?_⟩
  intro x hx a v ha ha' hv hv'
  have hm {r y : ℝ} (hr : r ∈ Icc 0 a) (hy : y ∈ Icc 0 v) :
      ((r,y),x) ∈ params ×ˢ S :=
    ⟨⟨⟨by linarith [hr.1],hr.2.trans ha'⟩,hy.1,hy.2.trans hv'⟩,hx⟩
  have hu (r : ℝ) (hr : r ∈ Icc 0 a) (y : ℝ) (hy : y ∈ Icc 0 v) :
      HasDerivAt (fun r => F ((r,y),x)) (F₁ ((r,y),x)) r :=
    ((hf _ (hm hr hy)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_id' r).prodMk (hasDerivAt_const _ y)).prodMk (hasDerivAt_const _ x))
  have hd' (A : Z × X → ℂ) (hA : ∀ p ∈ params ×ˢ S, ContDiffAt ℝ ∞ A p)
      (r : ℝ) (hr : r ∈ Icc 0 a) (y : ℝ) (hy : y ∈ Icc 0 v) :
      HasDerivAt (fun y => A ((r,y),x)) (D t A ((r,y),x)) y :=
    ((hA _ (hm hr hy)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
      (((hasDerivAt_const _ r).prodMk (hasDerivAt_id' y)).prodMk (hasDerivAt_const _ x))
  have hV (r : ℝ) (hr : r ∈ Icc 0 a) :=
    vertical (F := fun y => F₁ ((r,y),x)) (G := fun y => G ((r,y),x))
      (H := fun y => H ((r,y),x)) hv hC
      (hd' F₁ h₁ r hr) (hd' G hg r hr)
      (fun _ hy => (hM _ (hm hr hy)).trans ((le_max_left _ N).trans (le_max_left _ _)))
      (fun _ hy => (hN _ (hm hr hy)).trans ((le_max_right M _).trans (le_max_left _ _)))
  let P := fun r y => delta (fun b => F (b,x)) r y
  let Q := fun r y => F₁ ((r,y),x) - F₁ ((r,0),x)
  have hd (r) (hr : r ∈ Icc 0 a) (y) (hy : y ∈ Icc 0 v) :
      HasDerivAt (fun r => P r y) (Q r y) r :=
    ((hu r hr y hy).sub_const _).sub ((hu r hr 0 (left_mem_Icc.mpr hv)).sub_const _)
  have h₀ : ∀ y, P 0 y = 0 := by simp [P,delta]
  have hy := right_mem_Icc.mpr hv
  have hy' : v/2 ∈ Icc 0 v := ⟨div_nonneg hv (by norm_num),half_le_self hv⟩
  constructor
  · have h := mv ha (fun r hr => hd r hr v hy) (fun r hr => (hV r hr).1)
    rw [h₀,sub_zero,mul_right_comm] at h
    exact h.trans (by gcongr; linarith)
  · have h := mv ha (fun r hr => (hd r hr v hy).sub ((hd r hr _ hy').const_mul 2))
      (fun r hr => (hV r hr).2)
    simp only [Pi.sub_apply,h₀,mul_zero,sub_zero] at h
    rw [mul_right_comm]
    exact h

end Cue.JetInnerDifference

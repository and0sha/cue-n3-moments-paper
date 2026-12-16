import Cue.ConeBounds

/-!
# Persistence of the simple zero for small positive scale

The parameter q remains independent of (a,v) throughout. Compactness
gives a single interval of invertibility up to the corner a=v=0, and
the zero on the minus side stays strictly inside the scaled half-disk.
-/
noncomputable section
namespace Cue.ConeInner
open Cue.TripleCone Cue.ConeBounds Set Filter
open scoped Topology ContDiff

def F (σ : ℝ) (p : ℝ × ℝ × ℝ) := adjust σ p.2.1 p.2.2 p.1
def D (σ : ℝ) (p : ℝ × ℝ × ℝ) := (fderiv ℝ (F σ) p) (1,0,0)

theorem at_tip (σ a v : ℝ) : ContDiffAt ℝ 1 (F σ) (0,a,v) := by
  have h : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => B σ p.2.1 p.2.2 p.1) (0,a,v) :=
    smooth_B contDiffAt_snd.fst contDiffAt_snd.snd contDiffAt_fst
      (by simp [denom]) (by norm_num [T])
  exact contDiffAt_fst.add (((contDiffAt_const.mul contDiffAt_snd.fst).mul
    (contDiffAt_fst.pow 2)).mul h)

variable {σ a v b q y t : ℝ}

theorem partial_b (h : ContDiffAt ℝ 1 (F σ) (b,a,v)) :
    HasDerivAt (adjust σ a v) (D σ (b,a,v)) b := by
  have h' := (hasDerivAt_id' b).prodMk (hasDerivAt_const b (a,v))
  exact (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt b h'

theorem uniform_derivative (σ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ a v b : ℝ, |a| ≤ 1/48 → v ∈ Icc (0:ℝ) 2 → |b| ≤ δ →
      HasDerivAt (adjust σ a v) (D σ (b,a,v)) b ∧ 1/2 < D σ (b,a,v) := by
  let K := Icc (-(1/48:ℝ)) (1/48) ×ˢ Icc (0:ℝ) 2
  let U := {p | ContDiffAt ℝ 1 (F σ) p ∧ 1/2 < D σ p}
  have h : {(0:ℝ)} ×ˢ K ⊆ interior U := by
    rintro ⟨b,a,v⟩ hp
    have hb : b = 0 := hp.1
    subst b
    have hs := at_tip σ a v
    have he : D σ (0,a,v) = 1 :=
      (partial_b hs).unique (adjust_derivative _ _ _)
    have hc : ContinuousAt (D σ) (0,a,v) :=
      (hs.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    apply mem_interior_iff_mem_nhds.mpr
    exact (hs.eventually (by simp)).and
      (hc.eventually (lt_mem_nhds (show (1:ℝ)/2 < D σ (0,a,v) by linarith)))
  obtain ⟨u,w,ho,_,h₀,hK,hU⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc.prod isCompact_Icc)
      isOpen_interior h
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (h₀ (mem_singleton (0:ℝ))))
  refine ⟨min r (1/4), lt_min hr (by norm_num), min_le_right _ _, ?_⟩
  intro a v b ha hv hb
  have hb' : b ∈ Metric.closedBall (0:ℝ) r := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hb.trans (min_le_left _ _)
  have hu : (b,a,v) ∈ U :=
    interior_subset (hU ⟨hr' hb', hK ⟨abs_le.mp ha,hv⟩⟩)
  exact ⟨partial_b hu.1, hu.2⟩

def model (σ a v q y t : ℝ) : ℂ := ⟨t, inside σ a v q y t⟩

theorem scale_zero (hq : 0 < q) :
    model σ a v q y t = 0 ↔ t = 0 ∧ σ*adjust σ a v (q*y) + q = 0 := by
  have he : q * inside σ a v q y 0 = -6 * (σ * adjust σ a v (q*y) + q) := by
    unfold inside adjust
    ring
  simp only [model, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨rfl,h⟩
    rw [h, mul_zero] at he
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl,h⟩
    refine ⟨rfl, (mul_eq_zero.mp ?_).resolve_left hq.ne'⟩
    rw [he,h,mul_zero]

theorem partial_y (hq : 0 < q)
    (hb : HasDerivAt (adjust σ a v) (D σ (q*y,a,v)) (q*y)) :
    HasDerivAt (fun x => inside σ a v q x 0) (-6*σ*D σ (q*y,a,v)) y := by
  have he : (fun x => inside σ a v q x 0) =
      fun x => -6 * (σ * adjust σ a v (q*x) + q) / q := by
    funext x
    rw [eq_div_iff hq.ne']
    unfold inside adjust
    ring
  rw [he]
  have hl := (hasDerivAt_id' y).const_mul q
  have hh := hb.comp y hl
  apply (((((hh.const_mul σ).add_const q).const_mul (-6)).div_const q)).congr_deriv
  field_simp

def disk (y t : ℝ) := 0 ≤ y ∧ y^2+t^2 ≤ 4^2

theorem plus (ha : |a| ≤ 1/48) (hv : v ∈ Icc (0:ℝ) 2)
    (hq : 0 < q) (h' : q ≤ 1/16) (hu : disk y t) :
    model 1 a v q y t ≠ 0 := by
  have hy : y ≤ 4 := by nlinarith [hu.2,sq_nonneg t]
  have hb : q*y ∈ Icc (0:ℝ) (1/4) :=
    ⟨mul_nonneg hq.le hu.1,
      (mul_le_mul h' hy hu.1 (by norm_num)).trans (by norm_num)⟩
  have hh := (adjustment_range (.inl rfl) ha hv hb).1
  intro h
  linarith [(scale_zero hq).mp h |>.2,hb.1]

/-- For all sufficiently small q > 0 the inner minus chart has one
simple zero. Its distance to either boundary is bounded from below
independently of q, a and v. The second coordinate is t, so the
absolute value of this derivative is the absolute real Jacobian. -/
theorem minus :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/16 ∧ ∀ a v q : ℝ,
      |a| ≤ 1/48 → v ∈ Icc (0:ℝ) 2 → 0 < q → q ≤ ε →
      ∃ u : ℝ, u ∈ Icc (1/2:ℝ) 2 ∧
        3 < deriv (fun x => inside (-1) a v q x 0) u ∧
        ∀ y t : ℝ, disk y t → (model (-1) a v q y t = 0 ↔ y=u ∧ t=0) := by
  obtain ⟨δ,hδ,hδ',hd⟩ := uniform_derivative (-1)
  refine ⟨δ/4, by positivity, by linarith, ?_⟩
  intro a v q ha hv hq he
  have h₄ : 4*q ≤ δ := by linarith
  have h₄' : 0 ≤ 4*q := by positivity
  have hh (b : ℝ) (hb : b ∈ Icc (0:ℝ) (4*q)) :=
    hd a v b ha hv (by rw [abs_of_nonneg hb.1]; exact hb.2.trans h₄)
  have hc : ContinuousOn (adjust (-1) a v) (Icc 0 (4*q)) :=
    fun b hb => (hh b hb).1.continuousAt.continuousWithinAt
  have hm : StrictMonoOn (adjust (-1) a v) (Icc 0 (4*q)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro b hb
    obtain ⟨h,h'⟩ := hh b (interior_subset hb)
    rw [h.deriv]
    linarith
  have h₀ : q ∈ Icc (adjust (-1) a v 0) (adjust (-1) a v (4*q)) := by
    rw [(tips _ _ _).1]
    have hh' := (adjustment_range (.inr rfl) ha hv ⟨h₄',h₄.trans hδ'⟩).1
    exact ⟨hq.le,by linarith⟩
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc h₄' hc h₀
  have hl : q * (b/q) = b := mul_div_cancel₀ _ hq.ne'
  obtain ⟨h₁,h₂⟩ := adjustment_range (.inr rfl) ha hv
    (show b ∈ Icc (0:ℝ) (1/4) from ⟨hb.1,hb.2.trans (h₄.trans hδ')⟩)
  refine ⟨b/q, ⟨(le_div_iff₀ hq).mpr (by linarith), (div_le_iff₀ hq).mpr (by linarith)⟩,
    ?_, ?_⟩
  · have hu : q * (b/q) ∈ Icc (0:ℝ) (4*q) := hl.symm ▸ hb
    rw [(partial_y hq (hh _ hu).1).deriv]
    linarith [(hh _ hu).2]
  · intro y t hy
    rw [scale_zero hq]
    constructor
    · rintro ⟨ht,h⟩
      have hy' : y ≤ 4 := by nlinarith [hy.2, sq_nonneg t]
      have hmem : q*y ∈ Icc (0:ℝ) (4*q) := ⟨mul_nonneg hq.le hy.1, by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hy' hq.le⟩
      refine ⟨(eq_div_iff hq.ne').mpr ?_,ht⟩
      rw [mul_comm]
      exact hm.injOn hmem hb (by linarith)
    · rintro ⟨rfl,rfl⟩
      rw [hl,hb']
      exact ⟨rfl,by ring⟩

end Cue.ConeInner

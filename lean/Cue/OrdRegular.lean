import Cue.OrdIdentity

/-! # Regularity and the classical equation by continuation

The Volterra identity gains one radial derivative at every step
on any common rectangle of nonvanishing leading coefficient.
Once the sixth jet is holomorphic, the differential equation
itself extends from the initial open half-plane. -/
noncomputable section
namespace Cue.OrdRegular
open OrdBase OrdJet OrdBoundary OrdPrimitive OrdKernel OrdLift OrdIdentity Filter Set Complex
open scoped Topology ContDiff

variable {k : ℂ} {s l b : ℝ} {U : Set ℂ}

theorem full (ho : IsOpen U) (hu : ∀ z ∈ U, b < z.re) (hb : -1 < b) (hb' : b < 0)
    (hl : 0 < l) (hg : ∀ t ∈ Ioo l 1, Good b t)
    (hne : ∀ z ∈ U, ∀ t ∈ Ioo l 1, q z 6 t ≠ 0) (n : ℕ) :
    Jet U l n Physical.original := by
  have hc : ∀ z ∈ U, ∀ t ∈ Ioo l 1, coef l z t ≠ 0 :=
    fun z hz t ht => mul_ne_zero (scale_ne ht.1) (hne z hz t ht)
  have step (m : ℕ) (h : Input U l m) : Jet U l m Physical.original := by
    have hr : Jet U l m (rhs l) :=
      boost ho (fun z hz => hb.trans (hu z hz)) hl (rect l) h
    apply (((coef_jet ho m).inv ho hc).mul ho hr).congr ho
    intro z hz t ht
    rw [extend hb hb' hl ht (hg t ht) (hu z hz),inv_mul_cancel_left₀ (hc z hz t ht)]
  induction n with
  | zero => exact step 0 True.intro
  | succ n ih => exact step (n+1) ih

theorem classical (ho : IsOpen U) (hc : IsPreconnected U) (h4 : (4:ℂ) ∈ U)
    (hl : 0 < l) (hj : Jet U l 6 Physical.original) (hk : k ∈ U) (hs : s ∈ Ioo l 1) :
    ContDiffAt ℝ 6 (Physical.original k) s ∧
      (∑ j ∈ Finset.range 7, q k j s * iteratedDeriv j (Physical.original k) s) = 0 := by
  refine ⟨(hj.contDiff hk).contDiffAt (isOpen_Ioo.mem_nhds hs),?_⟩
  have ha : AnalyticOnNhd ℂ
      (fun z => ∑ j ∈ Finset.range 7, q z j s * iteratedDeriv j (Physical.original z) s) U := by
    intro z hz
    refine Finset.analyticAt_fun_sum _ fun j h => ?_
    exact ((diagonal ho (coeff j) 0).par hz hs).mul
      (hj.analytic hz hs (Nat.le_of_lt_succ (Finset.mem_range.mp h)))
  apply ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
    (fun _ _ => analyticAt_const) hc h4 _ hk
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show 3 < (4:ℂ).re by norm_num)] with z hz
  exact (OrdFinal.original (k := z) (hl.trans hs.1) (.inl hz)).2

end Cue.OrdRegular

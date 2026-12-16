import Cue.PairScaled
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # A moving zero in the pair chart

Use (γ,q) as parameters and x = 1-y+i v as the transverse variable.
The inverse chart is joint in both parameters. The zero is an interior
point for all nearby parameters, on the minus side only.
-/
noncomputable section
namespace Cue.PairNext

open Filter Set Metric
open scoped Topology ContDiff NNReal

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {p : P} {f : P × ℂ → ℂ}

def lift (f : P × ℂ → ℂ) (a : P × ℂ) := (a.1,f a)

omit [FiniteDimensional ℝ P] in
theorem fiber (hf : ContDiffAt ℝ ω f (p,0)) (he : ∀ z, f (p,z) = z) (z : ℂ) :
    (fderiv ℝ f (p,0)) (0,z) = z := by
  have h := (hf.differentiableAt (by simp)).hasFDerivAt
  let i : ℂ →L[ℝ] P × ℂ := ContinuousLinearMap.inr ℝ P ℂ
  have hi : HasFDerivAt (fun x => (p,x)) i 0 :=
    (hasFDerivAt_const p (0:ℂ) (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
  have h' := h.comp (0:ℂ) hi
  rw [show f ∘ (fun x => (p,x)) = id from funext he] at h'
  exact DFunLike.congr_fun (h'.unique (hasFDerivAt_id _)) z

theorem lift_deriv (hf : ContDiffAt ℝ ω f (p,0)) (he : ∀ z, f (p,z) = z) :
    ∃ L : (P × ℂ) ≃L[ℝ] (P × ℂ), HasStrictFDerivAt (lift f) (L : _ →L[ℝ] _) (p,0) := by
  let D := (ContinuousLinearMap.fst ℝ P ℂ).prod (fderiv ℝ f (p,0))
  have hD : HasFDerivAt (lift f) D (p,0) :=
    hasFDerivAt_fst.prodMk (hf.differentiableAt (by simp)).hasFDerivAt
  have hker : D.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x,z⟩ hz
    change (x,(fderiv ℝ f (p,0)) (x,z)) = (0,0) at hz
    obtain ⟨rfl,hz⟩ := Prod.mk.inj hz
    rw [fiber hf he] at hz
    rw [hz]; rfl
  have hr := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker))
  letI := FiniteDimensional.complete ℝ P
  refine ⟨ContinuousLinearEquiv.ofBijective D hker hr, ?_⟩
  change HasStrictFDerivAt (lift f) D (p,0)
  rw [← hD.fderiv]
  exact (show ContDiffAt ℝ ω (lift f) (p,0) from
    contDiffAt_fst.prodMk hf).hasStrictFDerivAt (by simp)

/-- Inverting the transverse coordinates leaves the parameters unchanged. -/
theorem inverse (hf : ContDiffAt ℝ ω f (p,0)) (he : ∀ z, f (p,z) = z) :
    ∃ g : P × ℂ → ℂ, ContDiffAt ℝ ω g (p,0) ∧ g (p,0) = 0 ∧
      (∀ᶠ x : P × ℂ in 𝓝 (p,0), f (x.1,g x) = x.2) ∧
      (∀ᶠ x : P × ℂ in 𝓝 (p,0), g (x.1,f x) = x.2) := by
  letI := FiniteDimensional.complete ℝ P
  obtain ⟨L,hL⟩ := lift_deriv hf he
  let e := hL.toOpenPartialHomeomorph (lift f)
  have ho : lift f (p,0) = (p,0) := by simp [lift,he]
  have hx : (p,0) ∈ e.source := hL.mem_toOpenPartialHomeomorph_source
  have hy : (p,0) ∈ e.target := ho ▸ e.map_source hx
  have hxi : e.symm (p,0) = (p,0) :=
    calc
      _ = e.symm (e (p,0)) := congrArg e.symm ho.symm
      _ = _ := e.left_inv hx
  have hg : ContDiffAt ℝ ω e.symm (p,0) :=
    e.contDiffAt_symm (f₀' := L) hy (by rw [hxi]; exact hL.hasFDerivAt)
      (by rw [hxi]; exact contDiffAt_fst.prodMk hf)
  refine ⟨fun x => (e.symm x).2, hg.snd, by simp [hxi], ?_, ?_⟩
  · filter_upwards [e.open_target.mem_nhds hy] with x hx
    have hl : ((e.symm x).1,f (e.symm x)) = x := e.right_inv hx
    have hp : (e.symm x).1 = x.1 := (congrArg Prod.fst hl : (((e.symm x).1,f (e.symm x)) : P × ℂ).1 = x.1)
    rw [← hp, Prod.mk.eta]
    exact congrArg Prod.snd hl
  · filter_upwards [e.open_source.mem_nhds hx] with x h
    exact congrArg Prod.snd (e.left_inv h)

omit [FiniteDimensional ℝ P] in
theorem linearization (hf : ContDiffAt ℝ ω f (p,0)) (he : ∀ z, f (p,z) = z) :
    ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 (0:ℂ), ∀ a ∈ U, ∀ x ∈ V, ∀ y ∈ V,
      ‖f (a,x) - f (a,y) - (x-y)‖ ≤ (1/2:ℝ) * ‖x-y‖ := by
  obtain ⟨S,hS,h⟩ := (hf.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
    (c := 1/2) (.inr (by norm_num))
  rw [nhds_prod_eq, mem_prod_iff] at hS
  obtain ⟨U,hu,V,hv,hsub⟩ := hS
  refine ⟨U,hu,V,hv,fun a ha x hx y hy => ?_⟩
  have hb := h (a,x) (hsub ⟨ha,hx⟩) (a,y) (hsub ⟨ha,hy⟩)
  rw [show (a,x) - (a,y) = (0,x-y) by simp, fiber hf he] at hb
  simpa using hb

/-- A common transverse neighborhood and a smooth moving zero.
The same two-sided distance estimates hold for all nearby parameters. -/
theorem recenter (hf : ContDiffAt ℝ ω f (p,0)) (he : ∀ z, f (p,z) = z) :
    ∃ c : P → ℂ, c p = 0 ∧ ContDiffAt ℝ ω c p ∧ ∃ V ∈ 𝓝 (0:ℂ),
      ∀ᶠ a in 𝓝 p, c a ∈ V ∧ ‖c a‖ < 1/2 ∧ f (a,c a) = 0 ∧
        ∀ z ∈ V, (f (a,z) = 0 ↔ z = c a) ∧
          ‖z - c a‖/2 ≤ ‖f (a,z)‖ ∧ ‖f (a,z)‖ ≤ 2 * ‖z-c a‖ := by
  obtain ⟨g,hg,hg₀,hr,_⟩ := inverse hf he
  obtain ⟨U,hu,V,hv,hl⟩ := linearization hf he
  let c := fun a => g (a,0)
  have hi : ContDiffAt ℝ ω (fun x : P => (x,(0:ℂ))) p :=
    contDiffAt_id.prodMk contDiffAt_const
  have hc : ContDiffAt ℝ ω c p := hg.comp p hi
  have h₀ : c p = 0 := hg₀
  have ht : Tendsto c (𝓝 p) (𝓝 0) := h₀ ▸ hc.continuousAt.tendsto
  refine ⟨c,h₀,hc,V,hv,?_⟩
  filter_upwards [hu, ht.eventually hv, ht.eventually (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2)),
    hi.continuousAt.tendsto.eventually hr] with a ha hca hsmall hz
  change f (a,c a) = 0 at hz
  refine ⟨hca,by simpa [mem_ball] using hsmall,hz,fun z h => ?_⟩
  have hb := hl a ha z h (c a) hca
  rw [hz,sub_zero] at hb
  have hl' : ‖z-c a‖/2 ≤ ‖f (a,z)‖ := by
    linarith [abs_le.mp (abs_norm_sub_norm_le (f (a,z)) (z-c a))]
  refine ⟨⟨fun he' => ?_,by rintro rfl; exact hz⟩,hl',?_⟩
  · rw [he',norm_zero] at hl'
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  · linarith [norm_sub_norm_le (f (a,z)) (z-c a),norm_nonneg (z-c a)]

end Cue.PairNext

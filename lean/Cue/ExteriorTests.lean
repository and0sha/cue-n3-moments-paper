import Cue.AbsoluteInterval

/-! # Joint continuity of shifted test functions in k, w and the radius

The algebra below keeps parameter-dependent functions of k and smooth
functions of the radius together with continuous factors of (k,w).
Differentiation in the radius preserves the algebra. -/
noncomputable section
namespace Cue.ExteriorTests
open Filter ShiftTests EdgeData Lebesgue EdgeForm EdgeWeak EdgeRec ResiduePhysical
open scoped ContDiff Topology

abbrev Point := ℂ × ℂ

inductive Family : (Point → ℝ → ℂ) → Prop
  | first {G : ℂ → ℝ → ℂ} (h : Good G) : Family (fun x => G x.1)
  | par {a : Point → ℂ} (h : Continuous a) : Family (fun x _ => a x)
  | add {G H} (h : Family G) (h' : Family H) : Family (fun x t => G x t + H x t)
  | mul {G H} (h : Family G) (h' : Family H) : Family (fun x t => G x t * H x t)

variable {G H : Point → ℝ → ℂ} {V : Point → ℂ}

theorem Family.rad {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) : Family (fun _ => b) :=
  Family.first (.rad hb)

theorem Family.radial (h : Family G) (x : Point) : ContDiff ℝ ∞ (G x) := by
  induction h with
  | first ha => exact ha.radial _
  | par _ => exact contDiff_const
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

theorem Family.joint (h : Family G) : Continuous (fun p : Point × ℝ => G p.1 p.2) := by
  induction h with
  | first ha => exact ha.joint.comp (continuous_fst.fst.prodMk continuous_snd)
  | par ha => exact ha.comp continuous_fst
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

theorem Family.der (h : Family G) : Family (fun x => deriv (G x)) := by
  induction h with
  | first ha => exact Family.first ha.der
  | par =>
    simp only [deriv_const']
    exact .rad contDiff_const
  | @add F G hF hG ihF ihG =>
    convert ihF.add ihG using 1
    funext k t
    exact deriv_add ((contDiff_infty_iff_deriv.mp (hF.radial k)).1 t)
      ((contDiff_infty_iff_deriv.mp (hG.radial k)).1 t)
  | @mul F G hF hG ihF ihG =>
    convert (ihF.mul hG).add (hF.mul ihG) using 1
    funext k t
    exact deriv_mul ((contDiff_infty_iff_deriv.mp (hF.radial k)).1 t)
      ((contDiff_infty_iff_deriv.mp (hG.radial k)).1 t)

theorem Family.scale (h : Family G) (h' : Family H) :
    Family (fun x s => H x s * G x s) := h'.mul h

theorem Family.sum (n : ℕ) {A : ℕ → Point → ℝ → ℂ} (h : ∀ j, Family (A j)) :
    Family (fun x t => ∑ j ∈ Finset.range n, A j x t) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact .rad contDiff_const
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h n)

variable {g : Point → ℝ → ℂ}
private theorem split_go (hV : Continuous V) (j : ℕ) (hg : Family g) (hH : Family H)
    {A : Point → ℂ} (hA : Continuous A) :
    ∃ F, Family F ∧ ∀ z : Point, ∀ s : ℝ,
      go (V z) j (fun t => A z * g z t + δ t * H z t) s =
        (rise (V z+1) j * A z) * g z s + δ s * F z s := by
  induction j generalizing H A with
  | zero => exact ⟨H,hH,by simp [go,rise]⟩
  | succ j ih =>
    let b := fun z : Point => V z + (j:ℂ) + 1
    have hb : Continuous b := by unfold b; fun_prop
    let G (z : Point) (s : ℝ) := A z * g z s + δ s * H z s
    have hG : Family G := (hg.scale (.par hA)).add (hH.scale (.rad smoothδ))
    have hId : Family (fun _ s => (s:ℂ)) := .rad Complex.ofRealCLM.contDiff
    let H' (z : Point) (s : ℝ) := b z * (A z * g z s + (s:ℂ) * H z s) + transposeStep (G z) s
    have hH' : Family H' :=
      (((hg.scale (.par hA)).add (hH.scale hId)).scale (.par hb)).add (hG.scale hId).der
    obtain ⟨F,hF,he⟩ := ih hH' (hb.mul hA)
    refine ⟨F,hF,fun z s => ?_⟩
    have hstep : step (V z) j (G z) = fun t => (b z * A z) * g z t + δ t * H' z t := by
      funext t
      simp only [step,H']
      simp only [G,b,δ]
      ring
    change go (V z) j (step (V z) j (G z)) s = _
    rw [hstep]
    have hh := he z s
    simp only [Pi.mul_apply] at hh
    rw [hh,rise]
    unfold b
    ring

theorem split (hV : Continuous V) (hg : Family g) :
    ∃ F, Family F ∧ ∀ z : Point, ∀ s : ℝ,
      applyOp z.1 (V z) (g z) s = ind z.1 (V z+1) * g z s + δ s * F z s := by
  have hh (j : ℕ) := split_go hV j hg (hg.scale (.first (EdgeParams.ev_good (tail j))))
    (A := fun z => lead z.1 j) ((EdgeParams.lead_good j).continuous.comp continuous_fst)
  choose F hF he using hh
  refine ⟨_,Family.sum 7 (fun j => (hF j).scale (.rad (b := fun _ => (-1:ℂ)^j)
    contDiff_const)),fun z s => ?_⟩
  rw [applyOp,← indicial,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hstep : (fun t => R z.1 j t * g z t) =
      fun t => lead z.1 j * g z t + δ t * (ev z.1 t (tail j) * g z t) := by
    funext t
    rw [R]
    ring
  rw [hstep,he j z s]
  ring

theorem next_joint {f : Point → Space false} (hV : Continuous V)
    (h : Family (fun x => (f x).val (V x))) :
    Family (fun x => (EdgeRec.next x.1 (f x)).val (V x+1)) := by
  obtain ⟨F,hF,he⟩ := split hV h
  convert hF.scale (.rad (b := fun _ => (-1:ℂ)) contDiff_const) using 1
  funext x s
  let g := (EdgeRec.next x.1 (f x)).val (V x+1)
  let h' (y : ℝ) := (-1:ℂ) * F x y
  have hg : Continuous g := ((EdgeRec.next _ _).property.1.radial _).continuous
  have hh : Continuous h' := continuous_const.mul (hF.radial x).continuous
  have he' (y : ℝ) (hy : y ≠ 1) : g y = h' y := by
    have hn : δ y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy)
    have h₁ := (move x.1 (f x)).choose_spec (V x) y
    rw [he x y] at h₁
    apply mul_left_cancel₀ hn
    unfold h' g
    simp only [EdgeRec.next,EdgeSeq.t,δ,Complex.ofReal_sub,Complex.ofReal_one,
      sign,Bool.false_eq_true,if_false,one_mul] at *
    linear_combination h₁
  change g s = h' s
  by_cases hs : s = 1
  · subst s
    apply tendsto_nhds_unique ((hg.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {1}ᶜ)))
    exact ((hh.tendsto 1).mono_left nhdsWithin_le_nhds).congr'
      (show ∀ᶠ y in 𝓝[≠] (1:ℝ), h' y = g y from
        (show ∀ᶠ y in 𝓝[≠] (1:ℝ), y ≠ 1 from self_mem_nhdsWithin).mono fun y hy => (he' y hy).symm)
  exact he' s hs

theorem shifted (hV : Continuous V) (n : ℕ) :
    Family (fun x => ((EdgeRec.next x.1)^[n] (EdgeMellin.profile false)).val (V x + n)) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.cast_zero,add_zero]
    exact .rad (WeylCutoff.smooth.comp (EdgeTranspose.t_cont _))
  | succ n ih =>
    simp only [Function.iterate_succ_apply',Nat.cast_succ,← add_assoc]
    exact next_joint (f := fun x => (EdgeRec.next x.1)^[n] (EdgeMellin.profile false))
      (hV.add continuous_const) ih

end Cue.ExteriorTests

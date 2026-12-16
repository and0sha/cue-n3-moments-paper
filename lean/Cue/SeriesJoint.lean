import Cue.EdgeResidue

/-! # Joint control of shifts in the two parameters

The test amplitudes after descent are continuous in (k,w,s). This
allows a fixed compact contour in w when extracting coefficients in k. -/
noncomputable section
namespace Cue.SeriesJoint
open Filter EdgeData Lebesgue EdgeForm EdgeWeak EdgeRec ResiduePhysical
open scoped ContDiff Topology

abbrev Z := ℂ × ℂ

inductive Wide : (Z → ℝ → ℂ) → Prop
  | par {a : Z → ℂ} (ha : Continuous a) : Wide (fun z _ => a z)
  | base {a : ℂ → ℝ → ℂ} (ha : ShiftTests.Good a) : Wide (fun z => a z.1)
  | rad {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) : Wide (fun _ => b)
  | add {G H} (hG : Wide G) (hH : Wide H) : Wide (fun z s => G z s + H z s)
  | prod {G H} (hG : Wide G) (hH : Wide H) : Wide (fun z s => G z s * H z s)

variable {g H : Z → ℝ → ℂ} {V : Z → ℂ}

theorem Wide.mul (hg : Wide g) (hh : Wide H) : Wide (fun z s => H z s * g z s) := hh.prod hg

theorem Wide.radial (hg : Wide g) (z : Z) : ContDiff ℝ ∞ (g z) := by
  induction hg with
  | par _ => exact contDiff_const
  | base h => exact h.radial _
  | rad h => exact h
  | add _ _ h h' => exact h.add h'
  | prod _ _ h h' => exact h.mul h'

theorem Wide.cont (hg : Wide g) :
    Continuous (fun p : Z × ℝ => g p.1 p.2) := by
  induction hg with
  | par h => exact h.comp continuous_fst
  | base h => exact h.joint.comp (continuous_fst.fst.prodMk continuous_snd)
  | rad h => exact h.continuous.comp continuous_snd
  | add _ _ h h' => exact h.add h'
  | prod _ _ h h' => exact h.mul h'

theorem Wide.der (hg : Wide g) : Wide (fun z => deriv (g z)) := by
  induction hg with
  | @par a _ =>
    rw [show (fun z => deriv (fun _ : ℝ => a z)) =
      (fun _ : Z => fun _ : ℝ => (0:ℂ)) by funext z s; exact deriv_const _ _]
    exact .rad contDiff_const
  | base h => exact .base h.der
  | rad h => exact .rad (contDiff_infty_iff_deriv.mp h).2
  | @add g H hg hH ih ig =>
    convert ih.add ig using 1
    funext z t
    exact deriv_add ((contDiff_infty_iff_deriv.mp (hg.radial z)).1 t)
      ((contDiff_infty_iff_deriv.mp (hH.radial z)).1 t)
  | @prod g H hg hH ih ig =>
    convert (ih.prod hH).add (hg.prod ig) using 1
    funext z t
    exact deriv_mul ((contDiff_infty_iff_deriv.mp (hg.radial z)).1 t)
      ((contDiff_infty_iff_deriv.mp (hH.radial z)).1 t)

theorem Wide.sum (n : ℕ) {f : ℕ → Z → ℝ → ℂ} (h : ∀ i, Wide (f i)) :
    Wide (fun z t => ∑ i ∈ Finset.range n, f i z t) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty];exact .rad contDiff_const
  | succ n ih => simp only [Finset.sum_range_succ];exact ih.add (h n)

private theorem split_go (hV : Continuous V) (j : ℕ) (hg : Wide g) (hH : Wide H)
    {A : Z → ℂ} (hA : Continuous A) :
    ∃ F, Wide F ∧ ∀ z : Z, ∀ s : ℝ,
      go (V z) j (fun t => A z * g z t + δ t * H z t) s =
        (rise (V z+1) j * A z) * g z s + δ s * F z s := by
  induction j generalizing H A with
  | zero => exact ⟨H,hH,by simp [go,rise]⟩
  | succ j ih =>
    let b := fun z : Z => V z + (j:ℂ) + 1
    have hb : Continuous b := by unfold b; fun_prop
    let G (z : Z) (s : ℝ) := A z * g z s + δ s * H z s
    have hG : Wide G := (hg.mul (.par hA)).add (hH.mul (.rad smoothδ))
    have hId : Wide (fun _ s => (s:ℂ)) := .rad Complex.ofRealCLM.contDiff
    let H' (z : Z) (s : ℝ) := b z * (A z * g z s + (s:ℂ) * H z s) + transposeStep (G z) s
    have hH' : Wide H' :=
      (((hg.mul (.par hA)).add (hH.mul hId)).mul (.par hb)).add (hG.mul hId).der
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

theorem split (hV : Continuous V) (hg : Wide g) :
    ∃ F, Wide F ∧ ∀ z : Z, ∀ s : ℝ,
      applyOp z.1 (V z) (g z) s = ind z.1 (V z+1) * g z s + δ s * F z s := by
  have hh (j : ℕ) := split_go hV j hg (hg.mul (Wide.base (EdgeParams.ev_good (tail j)))) ((EdgeParams.lead_good j).continuous.comp continuous_fst)
  choose F hF he using hh
  refine ⟨_,Wide.sum 7 (fun j => (hF j).mul (.rad (b := fun _ => (-1:ℂ)^j)
    contDiff_const)),fun z s => ?_⟩
  rw [applyOp,← indicial,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hstep : (fun t => R z.1 j t * g z t) =
      fun t => lead z.1 j * g z t + δ t * (ev z.1 t (tail j) * g z t) := by
    funext t
    rw [R]
    ring
  simp only [Function.comp_apply] at he
  rw [hstep,he j z s]
  ring

/-- Uniqueness even at s = 1 follows by continuity in s. -/
theorem next_ready {i : Bool} {f : Z → Space i} (hV : Continuous V)
    (h : Wide (fun k => (f k).val (V k))) :
    Wide (fun k => (EdgeRec.next k.1 (f k)).val (V k+1)) := by
  obtain ⟨F,hF,he⟩ := split hV h
  convert hF.mul (.rad (b := fun _ => -(sign i:ℂ)) contDiff_const) using 1
  funext k s
  let g := (EdgeRec.next k.1 (f k)).val (V k+1)
  let h' (y : ℝ) := -(sign i:ℂ) * F k y
  have hg : Continuous g := ((EdgeRec.next _ _).property.1.radial _).continuous
  have hh : Continuous h' := continuous_const.mul (hF.radial k).continuous
  have he' (y : ℝ) (hy : y ≠ 1) : g y = h' y := by
    have hn : δ y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy)
    have h₁ := (move k.1 (f k)).choose_spec (V k) y
    rw [he k y] at h₁
    apply mul_left_cancel₀ hn
    unfold h' g
    simp only [EdgeRec.next,EdgeSeq.t,δ,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one] at *
    cases i <;> simp only [sign,if_true,Bool.false_eq_true,if_false,Complex.ofReal_one,Complex.ofReal_neg] at *
    · linear_combination h₁
    · linear_combination -h₁
  change g s = h' s
  by_cases hs : s = 1
  · subst s
    apply tendsto_nhds_unique ((hg.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {1}ᶜ)))
    exact ((hh.tendsto 1).mono_left nhdsWithin_le_nhds).congr'
      (show ∀ᶠ y in 𝓝[≠] (1:ℝ), h' y = g y from
        (show ∀ᶠ y in 𝓝[≠] (1:ℝ), y ≠ 1 from self_mem_nhdsWithin).mono fun y hy => (he' y hy).symm)
  exact he' s hs

theorem shifted (i : Bool) (hV : Continuous V) (n : ℕ) :
    Wide
      (fun k => ((EdgeRec.next k.1)^[n] (EdgeMellin.profile i)).val (V k + n)) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.cast_zero,add_zero]
    exact .rad ((EdgeMellin.profile i).property.1.radial 0)
  | succ n ih =>
    simp only [Function.iterate_succ_apply',Nat.cast_succ,← add_assoc]
    exact next_ready (f := fun k => (EdgeRec.next k.1)^[n] (EdgeMellin.profile i))
      (hV.add continuous_const) ih

end Cue.SeriesJoint

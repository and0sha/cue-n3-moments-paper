import Cue.EdgeMellin

/-! Parameter dependence of the indicial descent. Here k varies
and z is any entire function of k. -/
noncomputable section
namespace Cue.EdgeParams
open Filter ShiftTests EdgeData Lebesgue EdgeForm EdgeWeak EdgeRec ResiduePhysical
open scoped ContDiff Topology

variable {a : ℝ} {g H : ℂ → ℝ → ℂ} {V : ℂ → ℂ}

theorem ev_good (p : Poly) : Good (fun z s => ev z s p) := by
  unfold ev
  induction p.denote using MvPolynomial.induction_on with
  | C c =>
    simp only [Period.atPoint,MvPolynomial.eval₂Hom_C]
    exact .rad contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p m hp =>
    simp only [map_mul]
    apply hp.mul
    simp only [Period.atPoint,MvPolynomial.eval₂Hom_X',Gauge.coordinates]
    by_cases hu : m = 5
    · subst m; simp only [Function.update_self];exact .rad Complex.ofRealCLM.contDiff
    simp only [Function.update_of_ne hu]
    by_cases hk : m = 4
    · simp only [hk,if_true];exact .par differentiable_id
    simp only [if_neg hk]
    exact .rad contDiff_const

theorem lead_good (j : ℕ) : Differentiable ℂ (fun k => lead k j) := by
  cases j with
  | zero => exact differentiable_const _
  | succ j =>
    by_cases hj : j+1 ∈ Finset.range 7
    · have hh := (ev_good (start (j+1))).parameter 0
      simpa only [start_eq _ _ _ hj] using hh
    · have : 7 ≤ j+1 := Nat.le_of_not_gt (mt Finset.mem_range.mpr hj)
      obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le this
      rw [he,Nat.add_comm]
      exact differentiable_const _

private theorem split_go (hV : Differentiable ℂ V) (j : ℕ) (hg : Ready a a g) (hH : Ready a a H)
    {A : ℂ → ℂ} (hA : Differentiable ℂ A) :
    ∃ F, Ready a a F ∧ ∀ z : ℂ, ∀ s : ℝ,
      go (V z) j (fun t => A z * g z t + δ t * H z t) s =
        (rise (V z+1) j * A z) * g z s + δ s * F z s := by
  induction j generalizing H A with
  | zero => exact ⟨H,hH,by simp [go,rise]⟩
  | succ j ih =>
    let b := fun z : ℂ => V z + (j:ℂ) + 1
    have hb : Differentiable ℂ b := by unfold b; fun_prop
    let G (z : ℂ) (s : ℝ) := A z * g z s + δ s * H z s
    have hG : Ready a a G := (hg.mul (.par hA)).add (hH.mul (.rad smoothδ))
    have hId : Good (fun _ s => (s:ℂ)) := .rad Complex.ofRealCLM.contDiff
    let H' (z : ℂ) (s : ℝ) := b z * (A z * g z s + (s:ℂ) * H z s) + transposeStep (G z) s
    have hH' : Ready a a H' :=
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

theorem split (hV : Differentiable ℂ V) (hg : Ready a a g) :
    ∃ F, Ready a a F ∧ ∀ z : ℂ, ∀ s : ℝ,
      applyOp z (V z) (g z) s = ind z (V z+1) * g z s + δ s * F z s := by
  have hh (j : ℕ) := split_go hV j hg (hg.mul (ev_good (tail j))) (lead_good j)
  choose F hF he using hh
  refine ⟨_,Ready.sum 7 (fun j => (hF j).mul (.rad (b := fun _ => (-1:ℂ)^j)
    contDiff_const)),fun z s => ?_⟩
  rw [applyOp,← indicial,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hstep : (fun t => R z j t * g z t) =
      fun t => lead z j * g z t + δ t * (ev z t (tail j) * g z t) := by
    funext t
    rw [R]
    ring
  rw [hstep,he j z s]
  ring

/-- Uniqueness even at s = 1 follows by continuity in s. -/
theorem next_ready {i : Bool} {f : ℂ → Space i} (hV : Differentiable ℂ V)
    (h : Ready (endpt i) (endpt i) (fun k => (f k).val (V k))) :
    Ready (endpt i) (endpt i) (fun k => (EdgeRec.next k (f k)).val (V k+1)) := by
  obtain ⟨F,hF,he⟩ := split hV h
  convert hF.mul (.rad (b := fun _ => -(sign i:ℂ)) contDiff_const) using 1
  funext k s
  let g := (EdgeRec.next k (f k)).val (V k+1)
  let h' (y : ℝ) := -(sign i:ℂ) * F k y
  have hg : Continuous g := ((EdgeRec.next _ _).property.1.radial _).continuous
  have hh : Continuous h' := continuous_const.mul (hF.1.radial k).continuous
  have he' (y : ℝ) (hy : y ≠ 1) : g y = h' y := by
    have hn : δ y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy)
    have h₁ := (move k (f k)).choose_spec (V k) y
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

theorem shifted (i : Bool) (hV : Differentiable ℂ V) (n : ℕ) :
    Ready (endpt i) (endpt i)
      (fun k => ((EdgeRec.next k)^[n] (EdgeMellin.profile i)).val (V k + n)) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.cast_zero,add_zero]
    exact (EdgeMellin.profile i).property
  | succ n ih =>
    simp only [Function.iterate_succ_apply',Nat.cast_succ,← add_assoc]
    exact next_ready (f := fun k => (EdgeRec.next k)^[n] (EdgeMellin.profile i))
      (hV.add_const (n:ℂ)) ih

end Cue.EdgeParams

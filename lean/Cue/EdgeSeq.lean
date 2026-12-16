import Cue.EdgeForm

/-! Smooth truncation at the singular endpoint. Multiplying each
derivative by s−1 preserves bounds independent of the truncation. -/
noncomputable section
namespace Cue.EdgeSeq
open EdgeForm Filter Set
open scoped Topology ContDiff

def t (σ s : ℝ) := σ*(s-1)
def x (σ : ℝ) (n : ℕ) (s : ℝ) := (n:ℝ)*t σ s
def mask (u : ℝ) : ℂ := Real.smoothTransition (u-1)
def cut (σ : ℝ) (n : ℕ) (s : ℝ) := mask (x σ n s)

inductive Seq (σ : ℝ) : (ℕ → ℝ → ℂ) → (ℝ → ℂ) → Prop
  | const {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) : Seq σ (fun _ => g) g
  | dil {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (a : ℂ) (he : ∀ u : ℝ, 2 < u → g u = a) :
      Seq σ (fun n s => g (x σ n s)) (fun _ => a)
  | add {F G f g} (h : Seq σ F f) (h' : Seq σ G g) :
      Seq σ (fun n s => F n s + G n s) (fun s => f s + g s)
  | mul {F G f g} (h : Seq σ F f) (h' : Seq σ G g) :
      Seq σ (fun n s => F n s * G n s) (fun s => f s * g s)

variable {σ : ℝ} {F G : ℕ → ℝ → ℂ} {f g : ℝ → ℂ}

theorem seq_cut (σ : ℝ) : Seq σ (cut σ) (fun _ => 1) := by
  refine Seq.dil (g := mask) ?_ _ ?_
  · exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const))
  · intro u hu
    simp [mask,Real.smoothTransition.one_of_one_le (show 1 ≤ u-1 by linarith)]

theorem Seq.smooth (h : Seq σ F f) : ContDiff ℝ ∞ f ∧ ∀ n, ContDiff ℝ ∞ (F n) := by
  induction h with
  | const h => exact ⟨h,fun _ => h⟩
  | dil h a _ =>
    refine ⟨contDiff_const,fun n => h.comp ?_⟩
    unfold x t; fun_prop
  | add _ _ a b => exact ⟨a.1.add b.1,fun n => (a.2 n).add (b.2 n)⟩
  | mul _ _ a b => exact ⟨a.1.mul b.1,fun n => (a.2 n).mul (b.2 n)⟩

theorem Seq.limit (h : Seq σ F f) {s : ℝ} (hs : 0 < t σ s) :
    ∀ᶠ n in atTop, F n s = f s := by
  induction h with
  | const _ => exact Eventually.of_forall fun _ => rfl
  | dil h a he =>
    obtain ⟨N,hN⟩ := exists_nat_gt (2/t σ s)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact he _ ((div_lt_iff₀ hs).mp (hN.trans_le (Nat.cast_le.mpr hn)))
  | add _ _ a b => exact (a.and b).mono fun _ h => congrArg₂ (·+·) h.1 h.2
  | mul _ _ a b => exact (a.and b).mono fun _ h => congrArg₂ (·*·) h.1 h.2

theorem Seq.bound (h : Seq σ F f) {K : Set ℝ} (hk : IsCompact K) :
    ∃ C : ℝ, ∀ n s, s ∈ K → 0 ≤ t σ s → ‖F n s‖ ≤ C := by
  induction h with
  | const h =>
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn h.continuous.continuousOn
    exact ⟨C,fun _ _ hs _ => hC _ hs⟩
  | dil h a he =>
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
      h.continuous.continuousOn
    refine ⟨max C ‖a‖,fun n s _ ht => ?_⟩
    rcases le_or_gt (x σ n s) 2 with hx|hx
    · exact le_max_of_le_left (hC _ ⟨mul_nonneg (Nat.cast_nonneg _) ht,hx⟩)
    · dsimp only
      rw [he _ hx]
      exact le_max_right _ _
  | add _ _ a b =>
    obtain ⟨C,hC⟩ := a
    obtain ⟨D,hD⟩ := b
    exact ⟨C+D,fun n s hs ht => (norm_add_le _ _).trans (add_le_add (hC n s hs ht) (hD n s hs ht))⟩
  | mul _ _ a b =>
    obtain ⟨C,hC⟩ := a
    obtain ⟨D,hD⟩ := b
    refine ⟨C*D,fun n s hs ht => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hC n s hs ht) (hD n s hs ht) (norm_nonneg _) ((norm_nonneg _).trans (hC n s hs ht))

theorem Seq.euler (h : Seq σ F f) :
    Seq σ (fun n s => δ s * deriv (F n) s) (fun s => δ s * deriv f s) := by
  induction h with
  | const h => exact .const (smoothδ.mul (contDiff_infty_iff_deriv.mp h).2)
  | @dil g hg a he =>
    let d (u : ℝ) := (u:ℂ) * deriv g u
    have hd : ContDiff ℝ ∞ d := Complex.ofRealCLM.contDiff.mul (contDiff_infty_iff_deriv.mp hg).2
    have hz (u : ℝ) (hu : 2 < u) : d u = 0 := by
      have hh : g =ᶠ[𝓝 u] (fun _ => a) := by
        filter_upwards [lt_mem_nhds hu] with y hy using he _ hy
      unfold d
      rw [hh.deriv_eq,deriv_const,mul_zero]
    convert Seq.dil (σ := σ) hd 0 hz using 1
    · funext n s
      have hx : HasDerivAt (x σ n) ((n:ℝ)*σ) s := by
        unfold x t
        simpa using (((hasDerivAt_id' s).sub_const 1).const_mul σ).const_mul (n:ℝ)
      have h' := (((contDiff_infty_iff_deriv.mp hg).1 _).hasDerivAt.scomp s hx).deriv
      change δ s * deriv (g ∘ x σ n) s = _
      rw [h',Complex.real_smul]
      unfold δ d x t
      push_cast
      ring
    · funext s
      rw [deriv_const,mul_zero]
  | add h g a b =>
    convert a.add b using 1
    · funext n s
      rw [deriv_fun_add ((contDiff_infty_iff_deriv.mp (h.smooth.2 n)).1 s)
        ((contDiff_infty_iff_deriv.mp (g.smooth.2 n)).1 s),mul_add]
    · funext s
      rw [deriv_fun_add ((contDiff_infty_iff_deriv.mp h.smooth.1).1 s)
        ((contDiff_infty_iff_deriv.mp g.smooth.1).1 s),mul_add]
  | mul h g a b =>
    convert (a.mul g).add (h.mul b) using 1
    · funext n s
      rw [deriv_fun_mul ((contDiff_infty_iff_deriv.mp (h.smooth.2 n)).1 s)
        ((contDiff_infty_iff_deriv.mp (g.smooth.2 n)).1 s)]
      ring
    · funext s
      rw [deriv_fun_mul ((contDiff_infty_iff_deriv.mp h.smooth.1).1 s)
        ((contDiff_infty_iff_deriv.mp g.smooth.1).1 s)]
      ring

theorem Seq.steps (h : Seq σ F f) (z : ℂ) (j : ℕ) :
    Seq σ (fun n => go z j (F n)) (go z j f) := by
  induction j generalizing F f with
  | zero => exact h
  | succ j ih =>
    simp only [go]
    apply ih
    exact ((Seq.const (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul h).add
      ((Seq.const Complex.ofRealCLM.contDiff).mul h).euler

theorem Seq.operator (h : Seq σ F f) (k z : ℂ) :
    Seq σ (fun n => applyOp k z (F n)) (applyOp k z f) := by
  unfold applyOp
  generalize 7 = m
  induction m with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact .const contDiff_const
  | succ j ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add ((Seq.const contDiff_const).mul (((Seq.const (smoothR k j)).mul h).steps z j))

end Cue.EdgeSeq

import Cue.JetInnerPair

/-! The matched pair coefficient is forced by ordinary integrals on
an open strip. The exterior term used here is precisely the complementary
tail of the frozen model. -/
noncomputable section
namespace Cue.JetInnerMatched

open JetInnerFrozen InnerFactor IContCorner JetInnerPair
open Set Filter MeasureTheory Cone Mellin Endpoint
open scoped Topology ContDiff

variable {V : Set ℂ} {i : Bool} {L : ℝ} {k w : ℂ} {g : Jets} {f : ℝ → ℂ}

def outer (i : Bool) (k w : ℂ) := ∫ z, InnerPartition.tail i k w z ∂halfPlane

def input (f : ℝ → ℂ) (i : Bool) (k : ℂ) (L : ℝ) (w : ℂ) :=
  original f (InnerPartition.sign i) k L w +
    ∫ b in Outer.corner L, JetInnerFactor.separated f k 0 (outer i k w) w b

def sum (f : ℝ → ℂ) (i : Bool) (k : ℂ) (g : Jets) (m : ℕ) (L : ℝ) (w : ℂ) :=
  continued f (InnerPartition.sign i) k g m L w +
    JetInnerFactor.productM f L k 0 (tailM i k g) w

def Valid (f : ℝ → ℂ) (i : Bool) (k : ℂ) (L : ℝ) (V : Set ℂ) (F : ℂ → ℂ) :=
  MeromorphicOn F V ∧ ∀ w ∈ V, 0 < w.re → w.re < -2*k.re-1 → input f i k L w = F w

theorem valid (hf : ContDiff ℝ ∞ f) (hl : 0 < L) (hk : -1 < k.re)
    (hg : Ext (InnerPartition.sign i) k g) (m : ℕ)
    (hm : MeromorphicOn (continued f (InnerPartition.sign i) k g m L) V)
    (he : ∀ w ∈ V, 0 < w.re → original f (InnerPartition.sign i) k L w =
      continued f (InnerPartition.sign i) k g m L w) :
    Valid f i k L V (sum f i k g m L) := by
  refine ⟨fun w hw => (hm w hw).add ((JetInnerResidue.mer hf hl (tail_mer hg) k 0) w),?_⟩
  intro w hw hp ht
  unfold input sum outer
  rw [he w hw hp,(tail_integral hg hk hp ht).2]
  exact congrArg (_ + ·) (JetInnerFactor.integral hf hl hk hp 0 (tailM i k g)).2

theorem residue (hf : ContDiff ℝ ∞ f) (hl : 0 < L) (hk : -1 < k.re) (hn : Nonresonant k)
    (hg : Ext (InnerPartition.sign i) k g) (m : ℕ)
    (hr : HasResidue (continued f (InnerPartition.sign i) k g m L)
      (w₂ k) (value f L k (g 0 0 (w₂ k)))) :
    HasResidue (sum f i k g m L) (w₂ k) (value f L k (Models.continued i 6 k (w₂ k))) := by
  have h := hr.add (JetInnerResidue.residue_B_integral hf hl (tail_hol hg hn (.inl rfl)) hn hk)
  convert h using 1
  unfold value tailM
  ring

theorem sign (i : Bool) : InnerPartition.sign i = 1 ∨ InnerPartition.sign i = -1 := by
  cases i <;> simp [InnerPartition.sign]

theorem window (i : Bool) (hk : -1 < k.re) (hn : Nonresonant k)
    {x : ℝ} (hx : 0 < x) :
    ∃ (V : Set ℂ) (z : ℂ), IsOpen V ∧ IsPreconnected V ∧ w₂ k ∈ V ∧ z ∈ V ∧ z.re = x ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
      ∃ F, Valid f i k L V F ∧
        HasResidue F (w₂ k) (value f L k (Models.continued i 6 k (w₂ k))) := by
  let d := x-(w₂ k).re
  let z := w₂ k + (d:ℂ)
  have hd : 0 < d := by norm_num [d,w₂]; linarith
  have hz : z.re = x := by simp [z,d]
  have hr : 0 < d+1/4 := by linarith
  have hw : w₂ k ∈ Metric.ball z (d+1/4) := by
    rw [Metric.mem_ball,dist_comm,dist_eq_norm,show z-w₂ k=(d:ℂ) by simp [z],
      Complex.norm_of_nonneg hd.le]
    linarith
  have hv : ∀ w ∈ Metric.closedBall z (d+1/4), 0 ≤ (w-w₂ k).re + 1/2 := by
    intro w h
    rw [Metric.mem_closedBall,dist_eq_norm] at h
    have he := (neg_le_abs (w-z).re).trans ((Complex.abs_re_le_norm _).trans h)
    rw [Complex.sub_re,hz] at he
    rw [Complex.sub_re]
    unfold d at he
    linarith
  obtain ⟨g,hg,_,_⟩ := IContResult.moving (sign i) hk
  obtain ⟨m,hm⟩ := JetInnerPair.result (sign i) hk hg hn (isCompact_closedBall _ _)
    Metric.isOpen_ball Metric.ball_subset_closedBall hv hw
  refine ⟨_,z,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,hw,Metric.mem_ball_self hr,hz,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin] with L hL hl
  intro f hf
  obtain ⟨ha,he,hr⟩ := hL hf
  exact ⟨_,valid hf hl hk hg m ha (fun w h h' => (he w h h').2),residue hf hl hk hn hg m hr⟩

theorem unique (i : Bool) (hk : -1 < k.re) (hn : Nonresonant k) (ht : k.re < -1/2) :
    ∃ V : Set ℂ, IsOpen V ∧ IsPreconnected V ∧ w₂ k ∈ V ∧
      (∃ z ∈ V, 0 < z.re ∧ z.re < -2*k.re-1) ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
      (∃ F, Valid f i k L V F) ∧ ∀ F, Valid f i k L V F →
        HasResidue F (w₂ k) (value f L k (Models.continued i 6 k (w₂ k))) := by
  obtain ⟨V,z,ho,hc,hw,hz,hx,he⟩ := window i hk hn (x := -k.re-1/2) (by linarith)
  have h₁ : 0 < z.re := by linarith
  have h₂ : z.re < -2*k.re-1 := by linarith
  refine ⟨V,ho,hc,hw,⟨z,hz,h₁,h₂⟩,?_⟩
  filter_upwards [he] with L hL
  intro f hf
  obtain ⟨G,hG,hr⟩ := hL hf
  refine ⟨⟨G,hG⟩,fun F hF => Connection.congr_residue hr
    (ResidueWindow.continue_on hc hG.1 hF.1 hz ?_ hw)⟩
  filter_upwards [ho.mem_nhds hz,Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h₁),
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h₂)] with w h h₁' h₂'
  exact (hG.2 w h h₁' h₂').symm.trans (hF.2 w h h₁' h₂')

end Cue.JetInnerMatched

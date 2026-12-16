import Cue.CrossCenter

/-! # Removable radial residues at natural parameters -/
noncomputable section
namespace Cue.CrossNatPole
open Filter Metric Cone EdgeFactors EdgeResidue PrincipalPart CrossCircle
open CrossParam CrossCenter CrossRows
open scoped Topology

variable {k : ℂ} {j : ℕ}

theorem clean (n : ℕ) : Clean n := by
  intro j h
  have h' := congrArg Complex.re h
  norm_num [w₂,w₃] at h'
  have e : 2*(j:ℝ) = 2*(n:ℝ)+5 := by linarith
  have e' : 2*j = 2*n+5 := by exact_mod_cast e
  omega

theorem ordinary (n : ℕ) : w₃ n = -↑(3*n+5) := by unfold w₃;push_cast;ring

theorem regular (i : Bool) (hk : -1 < k.re) (hc : Clean k) (hp : w₃ k = -↑j)
    (hs : ∃ c, Endpoint.HasResidue (EdgeMellin.transform i k) (-↑j) c) :
    Regular k (amplitude i .radial) := by
  obtain ⟨R,hr,hR,hd⟩ := around hk hc hp
  have hh := center hk (f := .radial) hp hr hd.self_of_nhds hs
  obtain ⟨B,hB⟩ := uniform i hk hr hR hd
  obtain ⟨g,hg,he⟩ := hh
  have hlim : ∀ᶠ z in 𝓝 k, root .radial z ∈ closedBall (-(j:ℂ)) R ∧
      ‖g (root .radial z)‖ < ‖g (-↑j)‖ + 1 ∧
      (root .radial z ≠ -↑j → M i .radial (j+1) k (root .radial z) = g (root .radial z)) := by
    have ht : Tendsto (root .radial) (𝓝 k) (𝓝 (-↑j)) := by
      rw [← hp]
      exact (diff_root .radial).continuous.tendsto _
    exact ht.eventually ((eventually_mem_set.mpr (closedBall_mem_nhds _ hr)).and
      ((hg.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).and
        (eventually_nhdsWithin_iff.mp he)))
  apply CrossBasic.removable (EdgeResonance.meromorphic i .radial k hk)
  refine ⟨R*B/3 + (‖g (-↑j)‖+1),?_⟩
  filter_upwards [CrossBasic.nearby hk,hB,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hd.and hlim)] with z hz hb hz' hx
  obtain ⟨hD,hw,hu,hg'⟩ := hx
  have hn : root .radial z ≠ -↑j := fun e => (avoids .radial hz.2 j).1 (by rw [e,neg_add_cancel])
  have ha : ‖diff i .radial j k z (root .radial z)‖ ≤ R*B := by
    refine maximum (F := diff i .radial j k z) hr
      (CrossCenter.regular ⟨g,hg,he⟩ (off hz hr hD i)) ?_ ?_ hw hn
    · intro w hm hne
      have h := CrossCompare.half (closedBall_subset_closedBall hR hm)
      have h₁ : AnalyticAt ℂ (M i .radial (j+1) z) w :=
        (numerator_w i hz.1 h).div ((diff_w _ _ z).analyticAt w) (hD _ hm hne)
      have h₂ : AnalyticAt ℂ (M i .radial (j+1) k) w :=
        (numerator_w i hk h).div ((diff_w _ _ k).analyticAt w) (hd.self_of_nhds _ hm hne)
      exact (analyticAt_id.sub analyticAt_const).mul ((h₁.sub h₂).div_const)
    · intro w hm
      rw [diff,norm_mul,← dist_eq_norm,mem_sphere.mp hm]
      exact mul_le_mul_of_nonneg_left (hb _ hm) hr.le
  have hc' : M i .radial (j+1) z (root .radial z) = amplitude i .radial z :=
    (amp_eq i hz.1 (CrossCompare.half (closedBall_subset_closedBall hR hw))
      (nonzero .radial _ hz)).symm
  have hd' : root .radial z - (-↑j) = -3*(z-k) := by rw [← hp,root,w₃,w₃];ring
  rw [diff,hd',mul_assoc,mul_div_cancel₀ _ (sub_ne_zero.mpr hz'),hc',hg' hn,norm_mul] at ha
  norm_num at ha
  apply (norm_le_norm_sub_add _ (g (root .radial z))).trans
  linarith

theorem nat (i : Bool) (n : ℕ) : Regular n (amplitude i .radial) :=
  regular i (by rw [Complex.natCast_re];linarith [Nat.cast_nonneg (α := ℝ) n])
    (clean n) (ordinary n) (natural i n _)

end Cue.CrossNatPole

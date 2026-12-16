import Cue.PrincipalRatios
import Cue.JetInnerFinal

/-! # Cancellation at the pair face for the matched moving kernel
The actual moving inner integral is used here, with the complementary
tail of the frozen kernel. Adding the three exterior pair models gives
the prescribed residue. Identification with the full Weyl chart still
requires control of the other terms of that chart. -/
noncomputable section
namespace Cue.PrincipalPair
open Filter Set Cone Mellin Endpoint JetInnerWall JetInnerFinal JetInnerMatched
open PrincipalCharts PrincipalPart ResidueParameter ResidueTerms ResidueNormalized
open scoped Topology Real

variable {k A w : ℂ} {h : ℝ}

def remote (h : ℝ) (k : ℂ) (i : Bool) (w : ℂ) :=
  Models.continued i 1 k w * Frobenius.continued (w₂ k)
    (fun _ => K * ∫ t : ℝ in -Real.pi..Real.pi, (1-WallCut.ψ h t) * Chord.chordPower k t) w

theorem original (i : Bool) (hk : -1 < k.re) (hw : 0 < w.re) (hu : w.re < -2*k.re-1) :
    remote h k i w = 3 * WallJoined.pairModel h i k w := by
  have hp : 0 < (w - w₂ k).re := by norm_num [w₂];linarith
  rw [remote,Frobenius.continued,ac_eq_raw contDiff_const hp,
    WallJoined.pairModel,(Models.original i zero_lt_one hk hw hu).2,
    WallJoined.constant,WallJoined.constant (K/3 * _)]
  ring

theorem residue (i : Bool) (hk : k ∈ domain) :
    HasResidue (remote h k i) (w₂ k) (outside h k i) := by
  have hm : AnalyticAt ℂ (Models.continued i 1 k) (w₂ k) := by
    apply analyticAt_const.mul
    cases i
    · exact (Faces.regular hk.2 _ (.inl rfl)).1
    · exact (Faces.regular hk.2 _ (.inl rfl)).2
  unfold outside
  rw [mul_comm K,mul_assoc]
  unfold remote
  exact Connection.mul_residue (Frobenius.mode_residue _ contDiff_const) hm

theorem cancelled (i : Bool) (hk : k ∈ domain) (ht : k.re < -1/2) :
    ∃ V : Set ℂ, IsOpen V ∧ IsPreconnected V ∧ w₂ k ∈ V ∧
      (∃ z ∈ V, 0 < z.re ∧ z.re < -2*k.re-1) ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
        (∃ F, Valid (amplitude h k) i k L V F) ∧
        ∀ F, Valid (amplitude h k) i k L V F →
          Regular (w₂ k) (fun w => contribution k F w + remote h k i w -
            ResiduePhysical.model (profiles k A (WallCut.ψ h)) k i w) := by
  obtain ⟨V,ho,hc,hw,hz,he⟩ := pair i hk.1 hk.2 ht
  refine ⟨V,ho,hc,hw,hz,?_⟩
  filter_upwards [he] with L hL
  filter_upwards [hL] with h hh
  refine ⟨hh.1,fun F hF => ?_⟩
  have hx := (hh.2 F hF).add (residue (h := h) i hk)
  rw [sub_add_cancel] at hx
  exact (iff_zero (PrincipalPart.sub hx (model_part (h := h) (A := A) hk i .pair))).mpr (sub_self _)

end Cue.PrincipalPair

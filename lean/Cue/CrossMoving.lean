import Cue.CrossCompare

/-! # A fixed-circle criterion for cancellation of a moving residue -/
noncomputable section
namespace Cue.CrossMoving
open Filter Metric PrincipalPart EdgeFactors EdgeResidue SeriesMatch
open CrossCircle CrossCompare CrossBasic ResidueParameter EdgeMellin
open scoped Topology

variable {k : ℂ} {j n : ℕ} {E : ℂ → ℂ} {f : Face} {R : ℝ}

def defect (f : Face) (E : ℂ → ℂ) (k : ℂ) :=
  amplitude true f k - E (root f k) * amplitude false f k

theorem remove (hk : -1 < k.re) (hp : root f k = -↑j)
    (hE : AnalyticAt ℂ E (-↑j)) (he : E (-↑j) = (-1)^j)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hu₀ : r₀ ≤ 1/2)
    (hd : ∀ᶠ z in 𝓝 k, ∀ w ∈ closedBall (-(j:ℂ)) r₀, w ≠ -↑j → tailProd f (j+1) z w ≠ 0) :
    Regular k (defect f E) := by
  have hE' : AnalyticAt ℂ E (root f k) := hp.symm ▸ hE
  have hm : MeromorphicAt (defect f E) k :=
    (EdgeResonance.meromorphic true f k hk).sub
      ((hE'.comp ((diff_root f).analyticAt k)).meromorphicAt.mul
      (EdgeResonance.meromorphic false f k hk))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((eventually_mem_set.mpr (closedBall_mem_nhds (-(j:ℂ)) (by norm_num : (0:ℝ) < 1/2))).and
      hE.eventually_analyticAt)
  let R := min r r₀
  have hR : 0 < R := by unfold R; positivity
  have hR' : R ≤ r₀ := min_le_right _ _
  have hA : AnalyticOnNhd ℂ E (closedBall (-(j:ℂ)) R) :=
    fun _ hw => (hr' (closedBall_subset_closedBall (min_le_left _ _) hw)).2
  obtain ⟨B,hB⟩ := bound (f := f) hk hA hR (hR'.trans hu₀)
    (fun w hw hn => hd.self_of_nhds w (closedBall_subset_closedBall hR' hw) hn)
  apply removable hm
  refine ⟨B,?_⟩
  have hnear : ∀ᶠ z in 𝓝 k, root f z ∈ closedBall (-(j:ℂ)) R :=
    (diff_root f).continuous.continuousAt.eventually
      (show closedBall (-(j:ℂ)) R ∈ 𝓝 (root f k) from hp.symm ▸ closedBall_mem_nhds _ hR)
  filter_upwards [nearby hk,mem_nhdsWithin_of_mem_nhds (hd.and (hB.and hnear))]
    with z hz hx
  obtain ⟨hd',hb',hw⟩ := hx
  have hn := half (closedBall_subset_closedBall (hR'.trans hu₀) hw)
  have heq : defect f E z = Q f (j+1) E z (root f z) := by
    rw [defect,amp_eq true hz.1 hn (nonzero f _ hz),
      amp_eq false hz.1 hn (nonzero f _ hz),answer,answer,Q,sub_div,mul_div_assoc]
  have hx (w : ℂ) (hw : w ∈ closedBall (-(j:ℂ)) R) (hn : w ≠ -↑j) :=
    hd' w (closedBall_subset_closedBall hR' hw) hn
  rw [heq]
  apply maximum hR (clears hz hE he hR hx) _ hb' hw
  · exact fun e => (avoids f hz.2 j).1 (by rw [e,neg_add_cancel])
  · intro w hw hn'
    have h := half (closedBall_subset_closedBall (hR'.trans hu₀) hw)
    exact ((numerator_w true hz.1 h).sub ((hA w hw).mul (numerator_w false hz.1 h))).div
      ((diff_w f _ z).analyticAt _) (hx w hw hn')

end Cue.CrossMoving

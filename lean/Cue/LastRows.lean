import Cue.CrossCenter
import Cue.LimitPeriodic

/-! # Separation of the triple pole from all but one translate -/
noncomputable section
namespace Cue.LastRows
open Filter Metric EdgeFactors EdgeData EdgeResidue Cone
open scoped Topology

variable {k w : ℂ} {j : ℕ} {u : ℂ → ℂ}

def One (k : ℂ) (u : ℂ → ℂ) :=
  (∀ m : ℕ, w₄ k + m = w₂ k → ∀ z, u z = w₂ z - m) ∧
  (∀ m : ℕ, w₄ k + m = w₃ k → ∀ z, u z = w₃ z - m)

theorem exclude (a : ℂ → ℂ) (ha : Continuous a) (j : ℕ)
    (h : w₄ k + j = a k → ∀ z, u z = a z - j) :
    ∀ᶠ v : ℂ × ℂ in 𝓝 (k,w₄ k), v.2 ≠ u v.1 → v.2 + j ≠ a v.1 := by
  by_cases hs : w₄ k + j = a k
  · exact Eventually.of_forall fun v hn he => hn (by rw [h hs];exact eq_sub_of_add_eq he)
  have ht : Continuous (fun v : ℂ × ℂ => v.2 + j - a v.1) := by fun_prop
  filter_upwards [(ht.continuousAt (x := (k,w₄ k))).eventually_ne (sub_ne_zero.mpr hs)]
    with v hv _ using sub_ne_zero.mp hv

theorem tail (hk : -1 < k.re) (h : One k u) (n : ℕ) :
    ∀ᶠ v : ℂ × ℂ in 𝓝 (k,w₄ k), v.2 ≠ u v.1 → (∀ m : ℕ, v.2 + m ≠ 0) →
      tailProd .triple n v.1 v.2 ≠ 0 := by
  have hr (j : ℕ) : ∀ᶠ v : ℂ × ℂ in 𝓝 (k,w₄ k), v.2 ≠ u v.1 → (∀ m : ℕ, v.2 + m ≠ 0) →
      rest .triple v.1 (v.2+j) ≠ 0 := by
    have hc : c k ≠ 0 := by
      intro he
      apply EdgeRec.nz hk (show 0 < (1:ℂ).re by norm_num)
      simp [ind,he]
    have ht : Continuous (fun v : ℂ × ℂ => c v.1) := by unfold c;fun_prop
    filter_upwards [(ht.continuousAt (x := (k,w₄ k))).eventually_ne hc,
      exclude w₂ (diff_root .pair).continuous j (h.1 j),
      exclude w₃ (diff_root .radial).continuous j (h.2 j)] with v hc' h₂ h₃ hn hm
    have h1 := hm (j+1)
    have h2 := hm (j+2)
    push_cast at h1 h2
    rw [← add_assoc] at h1 h2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero hc') (hm j)) h1) h2)
      (sub_ne_zero.mpr (h₂ hn))) (sub_ne_zero.mpr (h₃ hn))
  have hh : ∀ᶠ a : ℂ × ℂ in 𝓝 (k,w₄ k), ∀ j ∈ Finset.range n,
      a.2 ≠ u a.1 → (∀ m : ℕ, a.2 + m ≠ 0) → ind a.1 (a.2+j+1) ≠ 0 := by
    apply (eventually_all_finset _).mpr
    intro j _
    have ht : Continuous (fun a : ℂ × ℂ => a.2+j+1-w₄ a.1) := by unfold w₄;fun_prop
    have hn : w₄ k+j+1-w₄ k ≠ 0 := by
      intro e
      have h' := congrArg Complex.re e
      norm_num at h'
      linarith [Nat.cast_nonneg (α := ℝ) j]
    filter_upwards [hr (j+1),(ht.continuousAt (x := (k,w₄ k))).eventually_ne hn] with a hu he hn' hm
    rw [factor .triple]
    apply mul_ne_zero he
    simpa [← add_assoc] using hu hn' hm
  filter_upwards [hr 0,hh] with a hu h' hn' hm
  exact mul_ne_zero (by simpa using hu hn' hm) (Finset.prod_ne_zero_iff.mpr fun i hi => h' i hi hn' hm)

theorem around (hk : -1 < k.re) (h : One k u) (hp : w₄ k = -↑j) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1/2 ∧
      ∀ᶠ z in 𝓝 k, ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → w ≠ u z → tailProd .triple (j+1) z w ≠ 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (tail hk h (j+1))
  let R := min r (1/2)
  have hu : R ≤ 1/2 := min_le_right _ _
  refine ⟨R,by unfold R;positivity,hu,?_⟩
  filter_upwards [closedBall_mem_nhds k hr] with z hz w hw hn hu'
  have hm : (z,w) ∈ closedBall (k,w₄ k) r := by
    rw [mem_closedBall,Prod.dist_eq,hp]
    exact max_le hz (le_trans (mem_closedBall.mp hw) (min_le_left _ _))
  exact hs hm hu' (CrossDen.punctured (closedBall_subset_closedBall hu hw) hn)

end Cue.LastRows

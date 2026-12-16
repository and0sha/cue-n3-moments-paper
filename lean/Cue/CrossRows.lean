import Cue.CrossDen

/-! # The other moving roots near the leading radial pole -/
noncomputable section
namespace Cue.CrossRows
open Filter Metric EdgeFactors EdgeData EdgeResidue Cone
open scoped Topology

variable {k w : ℂ} {j : ℕ}

def Clean (k : ℂ) := ∀ m : ℕ, w₃ k + m ≠ w₂ k

theorem tail (hk : -1 < k.re) (h : Clean k) (n : ℕ) :
    ∀ᶠ u : ℂ × ℂ in 𝓝 (k,w₃ k), (∀ m : ℕ, u.2 + m ≠ 0) →
      tailProd .radial n u.1 u.2 ≠ 0 := by
  have hr (j : ℕ) : ∀ᶠ u : ℂ × ℂ in 𝓝 (k,w₃ k), (∀ m : ℕ, u.2 + m ≠ 0) →
      rest .radial u.1 (u.2+j) ≠ 0 := by
    have hc : c k ≠ 0 := by
      intro he
      apply EdgeRec.nz hk (show 0 < (1:ℂ).re by norm_num)
      simp [ind,he]
    have h₄ : w₃ k + j ≠ w₄ k := by
      intro e
      have h' := congrArg Complex.re e
      norm_num [w₃,w₄] at h'
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have ht : Continuous (fun u : ℂ × ℂ => c u.1 * (u.2+j-w₄ u.1)*(u.2+j-w₂ u.1)) := by
      unfold c w₄ w₂;fun_prop
    filter_upwards [(ht.continuousAt (x := (k,w₃ k))).eventually_ne
      (mul_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr h₄)) (sub_ne_zero.mpr (h j)))] with u hu hm
    obtain ⟨hc',hw⟩ := mul_ne_zero_iff.mp hu
    have h1 := hm (j+1)
    have h2 := hm (j+2)
    push_cast at h1 h2
    rw [← add_assoc] at h1 h2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero (mul_ne_zero_iff.mp hc').1) (hm j)) h1) h2)
      (mul_ne_zero_iff.mp hc').2) hw
  have hh : ∀ᶠ u : ℂ × ℂ in 𝓝 (k,w₃ k), ∀ j ∈ Finset.range n,
      (∀ m : ℕ, u.2 + m ≠ 0) → ind u.1 (u.2+j+1) ≠ 0 := by
    apply (eventually_all_finset _).mpr
    intro j _
    have ht : Continuous (fun u : ℂ × ℂ => u.2+j+1-w₃ u.1) := by unfold w₃;fun_prop
    have hn : w₃ k+j+1-w₃ k ≠ 0 := by
      intro e
      have h' := congrArg Complex.re e
      norm_num at h'
      linarith [Nat.cast_nonneg (α := ℝ) j]
    filter_upwards [hr (j+1),(ht.continuousAt (x := (k,w₃ k))).eventually_ne hn] with u hu he hm
    rw [factor .radial]
    apply mul_ne_zero he
    simpa [← add_assoc] using hu hm
  filter_upwards [hr 0,hh] with u hu h' hm
  exact mul_ne_zero (by simpa using hu hm) (Finset.prod_ne_zero_iff.mpr fun i hi => h' i hi hm)

theorem around (hk : -1 < k.re) (h : Clean k) (hp : w₃ k = -↑j) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1/2 ∧
      ∀ᶠ z in 𝓝 k, ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd .radial (j+1) z w ≠ 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (tail hk h (j+1))
  let R := min r (1/2)
  have hu : R ≤ 1/2 := min_le_right _ _
  refine ⟨R,by unfold R;positivity,hu,?_⟩
  filter_upwards [closedBall_mem_nhds k hr] with z hz w hw hn
  have hm : (z,w) ∈ closedBall (k,w₃ k) r := by
    rw [mem_closedBall,Prod.dist_eq,hp]
    exact max_le hz (le_trans (mem_closedBall.mp hw) (min_le_left _ _))
  exact hs hm (CrossDen.punctured (closedBall_subset_closedBall hu hw) hn)

theorem regular (hk : -1 < k.re) (h : Clean k) (hn : ∀ n : ℕ, w₃ k + n ≠ 0) (i : Bool) :
    AnalyticAt ℂ (amplitude i .radial) k := by
  obtain ⟨n,hm⟩ := exists_nat_gt (-(root .radial k).re)
  have hp : 0 < (root .radial k).re + n := by linarith
  have ht := (diff_k .radial n).analyticAt k
  have hx : tailProd .radial n k (root .radial k) ≠ 0 := (tail hk h n).self_of_nhds hn
  have h' : AnalyticAt ℂ (answer i .radial n) k := (numerator_k i hk hp).div ht hx
  apply h'.congr
  have hs : ∀ᶠ w in 𝓝 k, 0 < (root .radial w).re + n :=
    (isOpen_lt continuous_const ((Complex.continuous_re.comp
      (diff_root .radial).continuous).add continuous_const)).mem_nhds hp
  filter_upwards [hs,ht.continuousAt.eventually_ne hx,
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hk] with w hw h₁ h₂
  exact (amp_eq i h₂ hw h₁).symm

end Cue.CrossRows

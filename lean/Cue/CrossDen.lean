import Cue.CrossBasic

/-! # Separation of the pair face from all other moving faces
In Re k > -1 only an ordinary pole can meet the leading pair pole. -/
noncomputable section
namespace Cue.CrossDen
open Filter Metric EdgeFactors EdgeData EdgeResidue Cone
open scoped Topology

variable {k w : ℂ} {j : ℕ}

theorem nonzero (hk : -1 < k.re) (hw : (w₂ k).re < w.re+1)
    (hn : ∀ n : ℕ, w + n ≠ 0) (m : ℕ) : tailProd .pair m k w ≠ 0 := by
  have hc : c k ≠ 0 := by
    intro h
    apply EdgeRec.nz hk (show 0 < (1:ℂ).re by norm_num)
    simp [ind,h]
  have hd (u : ℂ) (hu : w.re ≤ u.re) (h : ∀ n : ℕ, u + n ≠ 0) : rest .pair k u ≠ 0 := by
    have h₁ : u ≠ 0 := by simpa using h 0
    have h₂ : u+1 ≠ 0 := by simpa using h 1
    have h₃ : u+2 ≠ 0 := by simpa using h 2
    simp only [rest,left,right,ne_eq,mul_eq_zero,not_or]
    refine ⟨⟨⟨⟨⟨⟨two_ne_zero,hc⟩,h₁⟩,h₂⟩,h₃⟩,sub_ne_zero.mpr ?_⟩,sub_ne_zero.mpr ?_⟩
    all_goals intro he; have h' := congrArg Complex.re he; norm_num [w₂,w₃,w₄] at h' hw;linarith
  unfold tailProd CommonDen.denom
  refine mul_ne_zero (hd w le_rfl hn) (Finset.prod_ne_zero_iff.mpr ?_)
  intro j _
  rw [factor .pair]
  have hj : w.re+1 ≤ (w+(j:ℂ)+1).re := by simp
  refine mul_ne_zero (sub_ne_zero.mpr ?_) (hd _ (by linarith) ?_)
  · exact fun e => (ne_of_gt (hw.trans_le hj)) (congrArg Complex.re e)
  intro n
  convert hn (j+1+n) using 1
  push_cast
  ring

theorem punctured (h : w ∈ closedBall (-(j:ℂ)) (1/2)) (hne : w ≠ -↑j) (n : ℕ) :
    w + n ≠ 0 := by
  intro e
  rw [mem_closedBall,dist_eq_norm] at h
  have ht := (Complex.abs_re_le_norm _).trans h
  rw [show w = -↑n from eq_neg_of_add_eq_zero_left e] at ht hne
  obtain ⟨a,b⟩ := abs_le.mp ht
  norm_num at a b
  have h₁ : (n:ℝ) < (j:ℝ) + 1 := by linarith
  have h₂ : (j:ℝ) < (n:ℝ) + 1 := by linarith
  have h₁' : n < j+1 := by exact_mod_cast h₁
  have h₂' : j < n+1 := by exact_mod_cast h₂
  exact hne (by rw [show n=j by omega])

theorem nearby (hk : -1 < k.re) (hp : w₂ k = -↑j) :
    ∀ᶠ z in 𝓝 k, ∀ w ∈ closedBall (-(j:ℂ)) (1/2), w ≠ -↑j → tailProd .pair (j+1) z w ≠ 0 := by
  have ht : (w₂ k).re < (-(j:ℂ)).re + 1/2 := by rw [hp];linarith
  have hc : Continuous (fun z => (w₂ z).re) := Complex.continuous_re.comp (diff_root .pair).continuous
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht),
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hk] with z hz hz' u hu hn
  refine nonzero hz' ?_ (punctured hu hn) _
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hu
  have h := (Complex.re_le_norm _).trans hu
  rw [Complex.sub_re] at h
  change (w₂ z).re < (-(j:ℂ)).re + 1/2 at hz
  linarith

theorem regular (hk : -1 < k.re) (hn : ∀ n : ℕ, w₂ k + n ≠ 0) (i : Bool) :
    AnalyticAt ℂ (amplitude i .pair) k := by
  obtain ⟨n,hm⟩ := exists_nat_gt (-(root .pair k).re)
  have hp : 0 < (root .pair k).re + n := by linarith
  have ht := (diff_k .pair n).analyticAt k
  have hx : tailProd .pair n k (root .pair k) ≠ 0 :=
    nonzero (w := w₂ k) hk (by linarith) hn n
  have h : AnalyticAt ℂ (answer i .pair n) k := (numerator_k i hk hp).div ht hx
  apply h.congr
  have hs : ∀ᶠ w in 𝓝 k, 0 < (root .pair w).re + n :=
    (isOpen_lt continuous_const ((Complex.continuous_re.comp
      (diff_root .pair).continuous).add continuous_const)).mem_nhds hp
  filter_upwards [hs,ht.continuousAt.eventually_ne hx,
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hk] with w hw h₁ h₂
  exact (amp_eq i h₂ hw h₁).symm

end Cue.CrossDen

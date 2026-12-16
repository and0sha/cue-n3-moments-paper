import Cue.VerticalTransportStart

/-! # One-step transport and the exceptional scalar factors -/
noncomputable section
namespace Cue.VerticalTransportStep
open EdgeFactors EdgeResidue StepRate Filter Complex VerticalTransportStrip VerticalTransportStart
open scoped Topology

variable {f : Face} {k : ℂ} {m n : ℕ}

theorem step (hr : LimitDouble.Recurs false f) (hk : k ∈ strip)
    (hs : Order f (k-1) m n) {D N : ℂ → ℂ} (hd : AnalyticAt ℂ D k)
    (hn : AnalyticAt ℂ N k) (hz : N k ≠ 0) {p q : ℕ}
    (hD : ∀ z, den f z = (z-k)^q * D z)
    (hN : ∀ z, num false f z = (z-k)^p * N z) : Order f k (m+p) (n+q) := by
  obtain ⟨G,hg,he⟩ := hs
  have ha : AnalyticAt ℂ (fun z => G (z-1)) k :=
    hg.comp (f := fun z => z-1) (analyticAt_id.sub analyticAt_const)
  refine ⟨fun z => D z * G (z-1) / N z,(hd.mul ha).div hn hz,?_⟩
  have ht : Tendsto (fun z : ℂ => z-1) (𝓝[≠] k) (𝓝[≠] (k-1)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_id.sub continuous_const).tendsto k).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz'
    exact (show z-1 ≠ k-1 from fun e => hz' (sub_left_inj.mp e))
  filter_upwards [recurrence hr hk,ht.eventually he,
    mem_nhdsWithin_of_mem_nhds (hn.continuousAt.eventually_ne hz)] with z h e hz'
  rw [show z-1-(k-1)=z-k by ring] at e
  rw [hD,hN] at h
  simp only [pow_add]
  rw [← mul_div_assoc,eq_div_iff hz']
  linear_combination -(z-k)^m * h + (z-k)^q * D z * e

theorem plain (hr : LimitDouble.Recurs false f) (hk : k ∈ strip)
    (hz : num false f k ≠ 0) (hs : Order f (k-1) m n) : Order f k m n :=
  step (p := 0) (q := 0) hr hk hs ((den_diff f).analyticAt _) ((num_diff f).analyticAt _)
    hz (by simp) (by simp)

theorem double (hr : LimitDouble.Recurs false f)
    (hs : Order f (-1) m n) : Order f 0 m (n+2) := by
  have hz : num false f 0 ≠ 0 := by cases f <;> norm_num [num,ResiduePhysical.sign]
  have he : ∃ D : ℂ → ℂ, Differentiable ℂ D ∧ ∀ z, den f z = (z-0)^2 * D z := by
    cases f with
    | pair => exact ⟨fun z => 32*(2*z+3),by fun_prop,by intro z;rw [den];ring⟩
    | radial => exact ⟨fun z => 12*(z+3),by fun_prop,by intro z;rw [den];ring⟩
    | triple => exact ⟨fun z => 9*(2*z+7),by fun_prop,by intro z;rw [den];ring⟩
  obtain ⟨D,hd,hD⟩ := he
  exact step (p := 0) (q := 2) hr (by norm_num [strip]) (by simpa using hs)
    (hd.analyticAt _) ((num_diff f).analyticAt _) hz hD (by simp)

theorem simple (hr : LimitDouble.Recurs false .triple)
    (hs : Order .triple (-9/2) m n) : Order .triple (-7/2) m (n+1) :=
  step (p := 0) (q := 1) hr (by norm_num [strip]) (by convert hs using 1;norm_num)
    ((show Differentiable ℂ (fun z : ℂ => 18*z^2) by fun_prop).analyticAt _)
    ((num_diff .triple).analyticAt _) (by norm_num [num]) (by intro z;rw [den];ring) (by simp)

theorem pole (hr : LimitDouble.Recurs false .triple)
    (hk : k = -4 ∨ k = -9/4 ∨ k = -7/4) (hs : Order .triple (k-1) m n) :
    Order .triple k (m+1) n := by
  have he : ∃ N : ℂ → ℂ, Differentiable ℂ N ∧ N k ≠ 0 ∧
      ∀ z, num false .triple z = (z-k)^1 * N z := by
    rcases hk with rfl|rfl|rfl
    · exact ⟨fun z => 2*(4*z+7)*(4*z+9),by fun_prop,by norm_num,by intro z;rw [num];ring⟩
    · exact ⟨fun z => 8*(z+4)*(4*z+7),by fun_prop,by norm_num,by intro z;rw [num];ring⟩
    · exact ⟨fun z => 8*(z+4)*(4*z+9),by fun_prop,by norm_num,by intro z;rw [num];ring⟩
  obtain ⟨N,hn,hz,hN⟩ := he
  have hu : k ∈ strip := by rcases hk with rfl|rfl|rfl <;> norm_num [strip]
  exact step (p := 1) (q := 0) hr hu hs ((den_diff .triple).analyticAt _)
    (hn.analyticAt _) hz (by simp) hN

end Cue.VerticalTransportStep

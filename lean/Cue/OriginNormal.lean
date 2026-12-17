import Cue.OriginRadial
import Cue.OriginLead

/-! # Normalization on compact disks and Cauchy bounds -/
noncomputable section
namespace Cue.OriginNormal
open Complex Filter Set Metric OriginRadial AnglePhysical
open scoped Topology

def B (k : ℂ) (j : ℕ) (z : ℂ) := -Gauge.q k j (z^2) / Gauge.q k 6 (z^2)

structure Bounds (k : ℂ) (R C : ℝ) : Prop where
  pos : 0 < R
  small : R < 1/3
  one : 1 ≤ C
  nz : ∀ z : ℂ, ‖z‖ ≤ R → Gauge.q k 6 (z^2) ≠ 0
  le : ∀ j < 6, ∀ z : ℂ, ‖z‖ ≤ R → ‖B k j z‖ ≤ C

variable {R C r : ℝ} {k : ℂ}

theorem bound {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    (f : ℕ → X → ℂ) (h : ∀ j, ContinuousOn (f j) s) (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j < n, ∀ x ∈ s, ‖f j x‖ ≤ M := by
  induction n with
  | zero => exact ⟨1,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨K,hK⟩ := hs.exists_bound_of_continuousOn (h n)
    refine ⟨max M K,le_max_of_le_left hM,fun j hj x hx => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact le_max_of_le_left (hm j hlt x hx)
    · exact le_max_of_le_right (hK x hx)

theorem circle (hR : 0 < R) (hR' : R < 1/3) (L : ℝ) :
    ∃ T C : ℝ, L < T ∧ 0 < T ∧ ∀ k ∈ sphere (0:ℂ) T, Bounds k R C := by
  obtain ⟨T,hT,hp,hn⟩ := OriginLead.circle (less (by rwa [abs_of_pos hR])) L
  have hn' (k : ℂ) (hk : k ∈ sphere (0:ℂ) T) (z : ℂ) (hz : ‖z‖ ≤ R) :
      Gauge.q k 6 (z^2) ≠ 0 := hn k hk _ (by rw [norm_pow];gcongr)
  let s := sphere (0:ℂ) T ×ˢ closedBall (0:ℂ) R
  have hs : IsCompact s := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  have hc (j : ℕ) : ContinuousOn (fun p : ℂ × ℂ => B p.1 j p.2) s := by
    rintro ⟨k,z⟩ ⟨hk,hz⟩
    have he (i : ℕ) : AnalyticAt ℂ (fun p : ℂ × ℂ => Gauge.q p.1 i (p.2^2)) (k,z) :=
      InteriorEquation.poly analyticAt_fst (analyticAt_snd.pow 2) i
    exact (((he j).neg.div (he 6) (hn' _ hk _ (by simpa [mem_closedBall] using hz))).continuousAt
      ).continuousWithinAt
  obtain ⟨C,hC,hu⟩ := bound hs (fun j p => B p.1 j p.2) hc 6
  exact ⟨T,C,hT,hp,fun k hk => ⟨hR,hR',hC,hn' _ hk,fun j hj z hz =>
    hu j hj (k,z) ⟨hk,by simpa [mem_closedBall] using hz⟩⟩⟩

theorem Bounds.hol (h : Bounds k R C) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    AnalyticAt ℂ (B k j) z := by
  have hp (i : ℕ) : AnalyticAt ℂ (fun w : ℂ => Gauge.q k i (w^2)) z :=
    InteriorEquation.poly analyticAt_const (analyticAt_id.pow 2) i
  exact (hp j).neg.div (hp 6) (h.nz _ hz)

theorem Bounds.cauchy (h : Bounds k R C) {j : ℕ} (hj : j < 6) (n : ℕ) :
    ‖iteratedDeriv n (B k j) 0 / (n.factorial:ℂ)‖ * R^n ≤ C := by
  have hd : DifferentiableOn ℂ (B k j) (closedBall (0:ℂ) R) :=
    fun z hz => (h.hol j (by simpa [mem_closedBall] using hz)).differentiableAt.differentiableWithinAt
  have hu := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n h.pos
    (hd.diffContOnCl_ball (Subset.refl _)) (fun z hz => h.le j hj z
      (by rw [mem_sphere,dist_zero_right] at hz;exact hz.le))
  rw [norm_div,norm_natCast,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [mul_comm C]
  exact (le_div_iff₀ (pow_pos h.pos n)).mp hu

theorem Bounds.equation (h : Bounds k R C) (h₀ : 0 < r) (hr : r ≤ R) :
    powD (ray k) 6 r = ∑ j ∈ Finset.range 6, B k j r * powD (ray k) j r := by
  have he := OriginRadial.equation k h₀ (hr.trans_lt h.small)
  rw [Finset.sum_range_succ] at he
  have hn := h.nz r (by rwa [norm_real,Real.norm_eq_abs,abs_of_pos h₀])
  apply mul_left_cancel₀ hn
  rw [Finset.mul_sum,eq_neg_of_add_eq_zero_right he,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold B
  field_simp

end Cue.OriginNormal

import Cue.OriginData
import Cue.Gauge

/-! # The leading coefficient on large parameter circles

Reverse the degree-four polynomial in k. Its constant coefficient in
1/k is nonzero on the open disk of radius 1/9 in the s-plane. -/
noncomputable section
namespace Cue.OriginLead
open Filter Set Complex Metric
open scoped Topology

def A₀ (u : ℂ) := 3744*u^5 + 3483*u^4 + 423*u^3 - 110*u^2 - 53*u + 1
def A₁ (u : ℂ) := 4176*u^5 + 9432*u^4 + 56*u^3 - 446*u^2 + 316*u + 2
def A₂ (u : ℂ) := 1152*u^5 + 10860*u^4 - 5668*u^3 + 1244*u^2 - 364*u - 24
def A₃ (u : ℂ) := 5184*u^4 - 4784*u^3 + 872*u^2 - 160*u + 40
def A₄ (u : ℂ) := 16*(u-1)*(3*u+1)*(4*u-1)^2

def fixed (s : ℂ) := (s-1)^3*(3*s-1)*(4*s-1)*(9*s-1)
def rev (w s : ℂ) := fixed s * (w^4*A₀ s + w^3*A₁ s + w^2*A₂ s + w*A₃ s + A₄ s)

set_option maxHeartbeats 1400000 in
open Poly Period in
theorem top (z s : ℂ) :
    Gauge.q z 6 s = fixed s * (A₀ s+z*A₁ s+z^2*A₂ s+z^3*A₃ s+z^4*A₄ s) := by
  have h := congrArg (atPoint (Gauge.coordinates z s)) OriginData.top
  have h₀ : atPoint (Gauge.coordinates z s) (MvPolynomial.X 5) = s := by
    simp [atPoint,Gauge.coordinates]
  have h₁ : atPoint (Gauge.coordinates z s) (MvPolynomial.X 4) = z := by
    simp [atPoint,Gauge.coordinates]
  simp only [OriginData.leading,OriginData.a₀,OriginData.a₁,OriginData.a₂,OriginData.a₃,
    OriginData.a₄,u,Period.k,denote_mul,denote_pow,denote_add,denote_sub,denote_var,
    Period.nat_1,Period.nat_2,Period.nat_3,Period.nat_4,
    denote_ofNat 3744,denote_ofNat 3483,denote_ofNat 423,denote_ofNat 110,
    denote_ofNat 53,denote_ofNat 4176,denote_ofNat 9432,denote_ofNat 56,
    denote_ofNat 446,denote_ofNat 316,denote_ofNat 1152,denote_ofNat 10860,
    denote_ofNat 5668,denote_ofNat 1244,denote_ofNat 364,denote_ofNat 24,
    denote_ofNat 5184,denote_ofNat 4784,denote_ofNat 872,denote_ofNat 160,
    denote_ofNat 40,denote_ofNat 16,denote_ofNat 9,
    map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_natCast,h₀,h₁] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem invert {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    Gauge.q z 6 s = z^4 * rev z⁻¹ s := by
  rw [top,rev]
  field_simp

theorem joint : Continuous (fun p : ℂ × ℂ => rev p.1 p.2) := by
  unfold rev fixed A₀ A₁ A₂ A₃ A₄
  fun_prop

theorem leading {s : ℂ} (hs : ‖s‖ < 1/9) : rev 0 s ≠ 0 := by
  have h (a : ℂ) (ha : ‖a‖ ≤ 9) : a*s-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have ht := congrArg norm he
    rw [norm_mul,norm_one] at ht
    nlinarith [norm_nonneg s]
  have h₁ : s-1 ≠ 0 := by simpa using h 1 (by norm_num)
  have h₃ := h 3 (by norm_num)
  have h₄ := h 4 (by norm_num)
  have h₉ := h 9 (by norm_num)
  have hn : 3*s+1 ≠ 0 := by
    intro he
    apply h (-3) (by norm_num)
    linear_combination -he
  simp only [rev,zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,fixed,A₄]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₁) h₃) h₄) h₉)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h₁) hn) (pow_ne_zero _ h₄))

theorem uniform {r : ℝ} (hr : r < 1/9) :
    ∀ᶠ x : ℂ in 𝓝 0, ∀ s : ℂ, ‖s‖ ≤ r → rev x s ≠ 0 := by
  have he : ∀ᶠ x : ℂ in 𝓝 0, ∀ s ∈ closedBall (0:ℂ) r, rev x s ≠ 0 :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun s hs =>
      (joint.tendsto (0,s)).eventually (eventually_ne_nhds
        (leading (lt_of_le_of_lt (by simpa [mem_closedBall] using hs : ‖s‖ ≤ r) hr)))
  simpa only [mem_closedBall,dist_zero_right] using he

theorem circle {r : ℝ} (hr : r < 1/9) (B : ℝ) :
    ∃ T : ℝ, B < T ∧ 0 < T ∧ ∀ k ∈ sphere (0:ℂ) T, ∀ s : ℂ, ‖s‖ ≤ r → Gauge.q k 6 s ≠ 0 := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (uniform hr)
  obtain ⟨T,hT⟩ := exists_gt (max B d⁻¹)
  obtain ⟨hB,hu⟩ := max_lt_iff.mp hT
  have ht : 0 < T := lt_trans (by positivity) hu
  refine ⟨T,hB,ht,fun z hz s hs => ?_⟩
  rw [mem_sphere,dist_zero_right] at hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ ht.ne')
  have hsub : z⁻¹ ∈ ball (0:ℂ) d := by
    rw [mem_ball,dist_zero_right,norm_inv,hz]
    exact (inv_lt_comm₀ ht hd).mpr hu
  rw [invert hn]
  exact mul_ne_zero (pow_ne_zero _ hn) (h hsub s hs)

end Cue.OriginLead

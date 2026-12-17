import Cue.ExteriorSeparate

/-! # What replaces a single residue at a collision

The value after clearing the monic indicial product is T times the
regularized coefficient at a regular parameter. At a pole in k it is
T' times the residue in k. Here T is the remaining product evaluated
along the moving root. This description is valid even when T has
multiple zeros. -/
noncomputable section
namespace Cue.ExteriorClearing
open Complex Filter Set EdgeFactors ExteriorMonic ExteriorCircle ExteriorSeparate
open ExteriorOrders CompleteAbsolute AbsoluteForm Endpoint
open scoped Topology

def T (f : Face) (n : ℕ) (z : ℂ) := tail f n z (root f z)
def value (f : Face) (n : ℕ) (k : ℂ) :=
  if (term f k).order < 0 then deriv (T f n) k * (term f k).coeff
  else T f n k * ExteriorLimits.value f k

def sufficient (f : Face) (k : ℂ) :=
  max (ExteriorStrip.bound k) (threshold k - (root f k).re)

variable {k : ℂ} {f : Face} {n : ℕ}

theorem in_window (hn : sufficient f k < n) : root f k ∈ window k n :=
  show threshold k-n < (root f k).re by linarith [(max_lt_iff.mp hn).2]

theorem through (hn : sufficient f k < n) :
    T f n k ≠ 0 ↔ Isolated f k := by
  refine ⟨?_,fun h => remaining h n⟩
  intro h j
  obtain ⟨ho,hD⟩ := mul_ne_zero_iff.mp h
  have hu : other f k (root f k + j) ≠ 0 := by
    cases j with
    | zero => simpa using ho
    | succ j =>
      have he : poly k (root f k + 1 + j) ≠ 0 := by
        by_cases hj : j < n
        · exact (Finset.prod_ne_zero_iff.mp hD) j (Finset.mem_range.mpr hj)
        apply far
        have hx : ExteriorMellin.edge k < threshold k := ExteriorMellin.high k
        have hj' : (n:ℝ) ≤ j := by exact_mod_cast le_of_not_gt hj
        rw [add_re,add_re,natCast_re,one_re]
        linarith [(max_lt_iff.mp hn).2]
      rw [ExteriorMonic.factor f] at he
      rw [Nat.cast_succ,show root f k + ((j:ℂ)+1) = root f k+1+j by ring]
      exact (mul_ne_zero_iff.mp he).2
  unfold other at hu
  simp only [ne_eq,mul_eq_zero,sub_eq_zero] at hu
  tauto

theorem vanished (hn : sufficient f k < n) (hp : (term f k).order < 0) :
    T f n k = 0 := by
  by_contra hne
  have h := (through hn).mp hne
  exact (limit h).not_tendsto (Metric.disjoint_nhds_cobounded _) (ExteriorLimits.pole f k hp)

theorem multiplier (hp : (term f k).order < 0) :
    HasResidue (exterior f) k (term f k).coeff := by
  have he : (term f k).order = -1 := by linarith [ExteriorSimple.simple f k]
  obtain ⟨G,hg,_,hv,hu⟩ := leading f k
  refine ⟨G,hg,hv,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin] with z hz hn
  have h₁ := sub_ne_zero.mpr (show z ≠ k from hn)
  rw [hz,he,zpow_neg_one,← mul_assoc,mul_inv_cancel₀ h₁,one_mul]

theorem regularized (hn : sufficient f k < n) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H k ∧ H k = value f n k ∧
      ∀ᶠ z in 𝓝[≠] k, H z = T f n z * exterior f z := by
  have ha : AnalyticAt ℂ (T f n) k := (moving f n).analyticAt k
  by_cases hp : (term f k).order < 0
  · obtain ⟨U,hu,hc,he⟩ := multiplier hp
    have hv := vanished hn hp
    have hd : AnalyticAt ℂ (dslope (T f n) k) k := by
      obtain ⟨_,h⟩ := ha
      exact h.has_fpower_series_dslope_fslope.analyticAt
    refine ⟨fun z => dslope (T f n) k z * U z,hd.mul hu,?_,?_⟩
    · simp only [value,if_pos hp,dslope_same,hc]
    filter_upwards [he] with z hz
    have hx := sub_smul_dslope (T f n) k z
    rw [smul_eq_mul,hv,sub_zero] at hx
    rw [hz,mul_left_comm,← mul_assoc,hx]
  obtain ⟨U,hu,hc,he⟩ := ExteriorLimits.removable f k (le_of_not_gt hp)
  refine ⟨fun z => T f n z * U z,ha.mul hu,?_,?_⟩
  · simp only [value,if_neg hp,hc]
  filter_upwards [he] with z hz
  rw [hz]

theorem special (hn : sufficient f k < n) :
    ∃ R, Disc f k R ∧ ExteriorAverage.N f k R n (root f k) = value f n k := by
  obtain ⟨H,ha,hv,he⟩ := regularized hn
  obtain ⟨r,hr⟩ := exists_disc f k
  have hg : ∀ᶠ z in 𝓝[≠] k, H z = T f n z * B f z ∧ Q f z ≠ 0 ∧ scalar z ≠ 0 := by
    filter_upwards [he,ExteriorContinuation.nearby k,nearby k] with z hz hq hs
    exact ⟨by rw [hz,convert_formula hq],ExteriorTransfer.Q_ne hq f,hs⟩
  obtain ⟨R,hR,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((show ∀ᶠ z in 𝓝 k, z ∈ Metric.closedBall k r from Metric.closedBall_mem_nhds k hr.pos).and
      (ha.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp hg)))
  have h₀ (z : ℂ) (hz : z ∈ Metric.sphere k R) :=
    (hu (Metric.sphere_subset_closedBall hz)).2.2 (Metric.ne_of_mem_sphere hz hR.ne')
  have hh : Disc f k R :=
    ⟨hR,fun _ hz => hr.inside (hu hz).1,fun z hz => hr.shift z (hu hz).1,
      fun z hz => (h₀ z hz).2.2,fun hq z hz => hr.regular hq z (hu hz).1⟩
  refine ⟨R,hh,?_⟩
  rw [← hv]
  refine mean hR (show AnalyticOnNhd ℂ H (Metric.closedBall k R) from
    fun _ hz => (hu hz).2.1) ?_
  intro z hz
  obtain ⟨hx,hq,hs⟩ := h₀ z hz
  obtain ⟨hb,hc,_⟩ := ExteriorStrip.contains k
  have hh' := ExteriorTransfer.cleared hb hc (hh.inside (Metric.sphere_subset_closedBall hz))
    (show ExteriorStrip.bound k < n from (max_lt_iff.mp hn).1) f
  rw [scale_tail] at hh'
  rw [hx,ExteriorAverage.integrand,ExteriorEstimate.move,add_sub_cancel,T,B]
  field_simp
  linear_combination hh'

theorem cleared {R : ℝ} (hr : 0 < R) (hn : sufficient f k < n) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (root f k) ∧ H (root f k) = value f n k ∧
      ∀ᶠ w in 𝓝[≠] (root f k), H w = D (n+1) k w * ExteriorRaw.raw R k w := by
  obtain ⟨r,h,hv⟩ := special hn
  have hw := in_window hn
  let H (w : ℂ) := ExteriorAverage.N f k r n w + D (n+1) k w * ExteriorRaw.extra R k w
  refine ⟨H,(ExteriorAverage.analytic h hw).add (((entire _ _).analyticAt _).mul
    (ExteriorRaw.entire hr k _)),?_,?_⟩
  · unfold H
    rw [hv,ExteriorMonic.product f,sub_self,zero_mul,zero_mul,
      add_zero]
  filter_upwards [ExteriorAtlas.cleared h hw] with w he
  rw [ExteriorRaw.raw,mul_add,he]

end Cue.ExteriorClearing

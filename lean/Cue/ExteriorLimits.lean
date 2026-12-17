import Cue.ExteriorOrders

/-! # Removable values and poles of the three continued expressions -/
noncomputable section
namespace Cue.ExteriorLimits
open Filter EdgeFactors ExteriorLaurent ExteriorOrders CompleteAbsolute
open scoped Topology

def value (f : Face) (k : ℂ) :=
  if (term f k).order = 0 then (term f k).coeff else (0:ℂ)

theorem order (f : Face) (k : ℂ) :
    meromorphicOrderAt (exterior f) k = ((term f k).order : WithTop ℤ) :=
  (leading f k).order (ExteriorContinuation.meromorphic f k)

theorem limit (f : Face) (k : ℂ) :
    (term f k).coeff ≠ 0 ∧
    Tendsto (fun z => exterior f z / (z-k)^(term f k).order)
      (𝓝[≠] k) (𝓝 (term f k).coeff) :=
  (leading f k).limit

theorem removable (f : Face) (k : ℂ) (h : 0 ≤ (term f k).order) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U k ∧ U k = value f k ∧ exterior f =ᶠ[𝓝[≠] k] U := by
  obtain ⟨G,ha,_,hc,he⟩ := leading f k
  let n := (term f k).order.toNat
  have hn : (term f k).order = (n:ℤ) := (Int.toNat_of_nonneg h).symm
  refine ⟨fun z => (z-k)^n * G z,((analyticAt_id.sub analyticAt_const).pow n).mul ha,?_,?_⟩
  · by_cases hz : n = 0
    · simp only [value,hn,hz,Nat.cast_zero,if_true,pow_zero,one_mul,hc]
    · simp [value,hn,hz,zero_pow]
  filter_upwards [he] with z hz
  rw [hz,hn,zpow_natCast]

theorem finite (f : Face) (k : ℂ) (h : 0 ≤ (term f k).order) :
    Tendsto (exterior f) (𝓝[≠] k) (𝓝 (value f k)) := by
  obtain ⟨U,ha,hc,he⟩ := removable f k h
  rw [← hc]
  exact (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm

theorem pole (f : Face) (k : ℂ) (h : (term f k).order < 0) :
    Tendsto (exterior f) (𝓝[≠] k) (Bornology.cobounded ℂ) := by
  apply tendsto_cobounded_of_meromorphicOrderAt_neg
  rw [order]
  exact_mod_cast h

theorem at_depth (f : Face) {k : ℂ} {n : ℕ} (hn : ExteriorStrip.bound k < n) :
    meromorphicOrderAt (EdgeResidue.answer false f n) k = ((term f k).order : WithTop ℤ) ∧
    Tendsto (fun z => EdgeResidue.answer false f n z / (z-k)^(term f k).order)
      (𝓝[≠] k) (𝓝 (term f k).coeff) := by
  have he := ExteriorContinuation.shifted f hn
  refine ⟨(meromorphicOrderAt_congr he).trans (order f k), (limit f k).2.congr' ?_⟩
  filter_upwards [he] with z hz
  rw [hz]

end Cue.ExteriorLimits

import Cue.Bernstein
import Cue.UniformWeight

/-!
# Locally uniform distribution estimates

A common denominator and analytic numerator on each translated
half-plane. The numerator is linear in the physical test and bounded
by finitely many of its derivatives, uniformly on each compact
parameter set. Intervals may cross either or both walls.
-/
noncomputable section
namespace Cue.Distribution

open Bernstein ShiftIdentity UniformTest TestFamily ShiftTests Set Filter
open scoped Topology ContDiff

def start (φ : ℝ → ℂ) (k : ℂ) (t : ℝ) := Complex.exp (-2*k*(t:ℂ)) * WeylSub.pull φ t

def moved (n : ℕ) (φ : ℝ → ℂ) := (ShiftIdentity.next^[n]) (start φ)

theorem single {P : (ℝ → ℂ) → ℂ → ℝ → ℂ} (h : UJet P) :
    UJet (fun φ => ShiftIdentity.next (P φ)) := by
  have hx : ContDiff ℝ ∞ (fun t : ℝ => (Complex.exp t ^ 2)⁻¹) :=
    ((Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff).pow 2).inv
      (fun _ => pow_ne_zero _ (Complex.exp_ne_zero _))
  have ha : UJet (fun φ k => aux k (P φ (k-1))) := h.down.mul (.coefficient DescentData.Y)
  have hd : UJet (fun φ k => testD k (P φ (k-1))) :=
    ((h.down.mul (.coefficient DescentData.Z)).sub (UJet.sum 7
      (f := fun i φ k t => Lowering.coeff k (DescentData.Q i) t *
        iteratedDeriv i (aux k (P φ (k-1))) t)
      fun i => (ha.iter i).mul (.coefficient _))).mul (.rad hx)
  have hm : Differentiable ℂ DownField.dm := by unfold DownField.dm; fun_prop
  exact (UJet.sum 6 (f := fun i φ k t => (-1:ℂ)^i *
      iteratedDeriv i (fun x => Lowering.coeff k Input.dn.tail[i]! x * testD k (P φ (k-1)) x) t)
    fun i => (((hd.mul (.coefficient _)).iter i).mul (.rad contDiff_const))).mul (.par hm)

theorem moved_jet (n : ℕ) : UJet (moved n) := by
  induction n with
  | zero => exact UJet.initial
  | succ n ih =>
    unfold moved
    simp only [Function.iterate_succ_apply']
    exact single ih

def numerator (l r : ℝ) (n : ℕ) (φ : ℝ → ℂ) (z : ℂ) :=
  ∫ t in (-Real.log r)..(-Real.log l), WeakShift.raw (z+n) t * moved n φ (z+n) t

variable {l r : ℝ} {φ : ℝ → ℂ} {z : ℂ} {n : ℕ}

theorem as_integral (hl : 0 < l) (hlr : l ≤ r) (h : Test l r φ) (n : ℕ) (z : ℂ) :
    initial (step^[n] (input hl hlr ⟨φ,h⟩)) (z+n) = numerator l r n φ z := by
  have he : (step^[n] (input hl hlr ⟨φ,h⟩)).val = moved n φ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', moved, Function.iterate_succ_apply']
      exact congrArg ShiftIdentity.next ih
  rw [initial, he]
  rfl

theorem numerator_analytic (hl : 0 < l) (hlr : l ≤ r) (h : Test l r φ) (hz : 0 < z.re + n) :
    AnalyticAt ℂ (numerator l r n φ) z := by
  rw [← funext (as_integral hl hlr h n)]
  exact (Bernstein.product hl hlr n z hz).2 φ h

theorem clearing (hl : 0 < l) (hlr : l ≤ r) (hz : 0 < z.re + n) :
    ∀ᶠ w in 𝓝[≠] z, CommonDen.denom beta n w ≠ 0 ∧
      ∀ φ, Test l r φ → CommonDen.denom beta n w * (family hl hlr).eval w φ =
        numerator l r n φ w := by
  filter_upwards [(Bernstein.product hl hlr n z hz).1] with w hw
  exact ⟨hw.1,fun _ h => (hw.2 _ h).trans (as_integral hl hlr h n w)⟩

/-- The finite-order seminorm estimate in the original variable s. -/
theorem uniform (hl : 0 < l) (hlr : l ≤ r) (n : ℕ) {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ z ∈ K, 0 < z.re + (n:ℝ)) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (φ : ℝ → ℂ), ContDiff ℝ ∞ φ → ∀ M : ℝ, 0 ≤ M →
      (∀ j ≤ N, ∀ s ∈ Icc l r, ‖iteratedDeriv j φ s‖ ≤ M) →
      ∀ z ∈ K, ‖numerator l r n φ z‖ ≤ C*M := by
  let g := fun z : ℂ => z + n
  have hg : IsCompact (g '' K) := hK.image (continuous_id.add continuous_const)
  have hp : ∀ w ∈ g '' K, 0 < w.re := by
    rintro _ ⟨z,hz,rfl⟩
    simpa [g] using h z hz
  obtain ⟨N,C,hC,hb⟩ := (moved_jet n).integral_bound hl hlr hg WeakShift.raw
    (UniformWeight.continuous hg hp _ _)
  exact ⟨N,C,hC,fun φ hφ M hM hm z hz => hb φ hφ M hM hm (g z) ⟨z,hz,rfl⟩⟩

private theorem slice (f : ℂ → ℝ → ℂ) (w : ℂ) (a b : ℝ)
    (h : ContinuousOn (fun p : ℂ × ℝ => f p.1 p.2) ({w} ×ˢ Icc a b)) :
    ContinuousOn (f w) (Icc a b) :=
  h.comp ((continuous_const (y := w)).prodMk continuous_id).continuousOn
    (fun _ hx => ⟨rfl,hx⟩)

theorem linear (l r : ℝ) (n : ℕ) (hz : 0 < z.re + n) :
    (∀ φ ψ, Test l r φ → Test l r ψ →
      numerator l r n (fun t => φ t + ψ t) z = numerator l r n φ z + numerator l r n ψ z) ∧
    (∀ (c : ℂ) φ, Test l r φ →
      numerator l r n (fun t => c * φ t) z = c * numerator l r n φ z) := by
  have hj := (moved_jet n).jet (z+n)
  have hi : Continuous (WeakShift.raw (z+n)) := by
    have hp : 0 < (z+n).re := by simpa
    apply continuous_iff_continuousAt.mpr
    intro t
    have hct := UniformWeight.continuous (isCompact_singleton (x := z+(n:ℂ)))
      (by simpa using hp) (t-1) (t+1)
    have hh : ContinuousOn (WeakShift.raw (z+n)) (Icc (t-1) (t+1)) :=
      slice WeakShift.raw _ _ _ hct
    exact hh.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  constructor
  · intro φ ψ hφ hψ
    have he : moved n (fun t => φ t + ψ t) (z+n) = fun t =>
        moved n φ (z+n) t + moved n ψ (z+n) t := hj.additive hφ.1 hψ.1
    unfold numerator
    rw [he]
    simp only [mul_add]
    exact intervalIntegral.integral_add
      ((hi.mul (hj.smooth hφ.1).continuous).intervalIntegrable _ _)
      ((hi.mul (hj.smooth hψ.1).continuous).intervalIntegrable _ _)
  · intro c φ hφ
    have he : moved n (fun t => c * φ t) (z+n) = fun t => c * moved n φ (z+n) t := hj.scale c hφ.1
    unfold numerator
    rw [he, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    exact mul_left_comm _ _ _

end Cue.Distribution

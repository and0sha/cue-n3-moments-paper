import Cue.AngleInitial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # A global continuation obtained by lifting the exponent

The square of the reciprocal gamma factor is used provisionally.
A further cancellation at each negative integer will remove one copy. -/
noncomputable section
namespace Cue.AngleEntire
open Torus Complex AngleSmooth AngleCubic AnglePower AngleShift AngleJet
open MeasureTheory Filter Set
open scoped ContDiff Topology

def scale (k : ℂ) := (Gamma (k+1))⁻¹

theorem analytic (k : ℂ) : AnalyticAt ℂ scale k :=
  (differentiable_one_div_Gamma.analyticAt _).comp (analyticAt_id.add analyticAt_const)

theorem next (k : ℂ) : scale k = (k+1)*scale (k+1) :=
  one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (k+1)

theorem nz {k : ℂ} (hk : -1 < k.re) : scale k ≠ 0 :=
  inv_ne_zero (Gamma_ne_zero_of_re_pos (by rw [add_re,one_re];linarith))

def layer (R : ℝ → ℝ) : ℕ → Weight → Family
  | 0, W, k, t => scale k ^2 * moment R W k t
  | n+1, W, k, t =>
    (k+1)^2 * layer R n (a R (c R W)) (k+1) t -
    (k+1) * layer R n (b R (c R W)) (k+1) t -
    (k+1) * layer R n (a R (d R W)) (k+1) t +
    layer R n (b R (d R W)) (k+1) t

variable {R : ℝ → ℝ} {k : ℂ} {n j : ℕ} {W : Weight}

theorem regular (h : Path R) (hw : Nice W) (n : ℕ) (hj : (j:ℝ) < k.re + n) :
    Reg j (layer R n W) k := by
  induction n generalizing k W with
  | zero =>
    rw [show layer R 0 W = fun z t => scale z ^2 * moment R W z t by funext; rw [layer]]
    exact (AngleInitial.reg h hw (by simpa using hj)).mul ((analytic k).pow _)
  | succ n ih =>
    have hs : AnalyticAt ℂ (fun z => z+1) k := analyticAt_id.add analyticAt_const
    have hk : (j:ℝ) < (k+1).re + n := by rw [add_re,one_re]; push_cast at hj;linarith
    have hx {A : Weight} (ha : Nice A) : Reg j (fun z => layer R n A (z+1)) k :=
      (ih ha hk).change (c := fun z => z+1) hs
    rw [show layer R (n+1) W = fun z t =>
      (z+1)^2 * layer R n (a R (c R W)) (z+1) t -
      (z+1) * layer R n (b R (c R W)) (z+1) t -
      (z+1) * layer R n (a R (d R W)) (z+1) t +
      layer R n (b R (d R W)) (z+1) t by funext; rw [layer]]
    exact ((((hx (na h (nc h hw))).mul (hs.pow 2)).sub
      ((hx (nb h (nc h hw))).mul hs)).sub ((hx (na h (nd h hw))).mul hs)).add (hx (nb h (nd h hw)))

theorem right (h : Path R) (hw : Nice W) (n : ℕ) (hk : 1 < k.re) (t : ℝ) :
    layer R n W k t = scale k ^2 * moment R W k t := by
  induction n generalizing k W with
  | zero => rw [layer]
  | succ n ih =>
    have hh : 1 < (k+1).re := by rw [add_re,one_re];linarith
    rw [layer,ih (na h (nc h hw)) hh,ih (nb h (nc h hw)) hh,
      ih (na h (nd h hw)) hh,ih (nb h (nd h hw)) hh,next k]
    linear_combination -(scale (k+1))^2 * lower h hw hk t

theorem compatible (h : Path R) (hw : Nice W) {m : ℕ} (hn : 0 < k.re+n)
    (hm : 0 < k.re+m) (t : ℝ) : layer R n W k t = layer R m W k t := by
  let b := max (-(n:ℝ)) (-(m:ℝ))
  have hh : b < k.re := max_lt (by linarith) (by linarith)
  have hb : b < (2:ℂ).re := by
    norm_num [b]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) m]
  have hu (l : ℕ) (hl : -(l:ℝ) ≤ b) :
      AnalyticOnNhd ℂ (fun z => layer R l W z t) {z | b < z.re} :=
    fun z hz => (regular h hw l (j := 0)
      (k := z) (by rw [Nat.cast_zero]; linarith [hl.trans_lt (show b < z.re from hz)])).basic.par t
  apply (hu n (le_max_left _ _)).eqOn_of_preconnected_of_eventuallyEq (hu m (le_max_right _ _))
    (convex_halfSpace_gt Complex.reLm.isLinear b).isPreconnected hb _ hh
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show 1 < (2:ℂ).re by norm_num)] with z hz
  exact (right h hw n hz t).trans (right h hw m hz t).symm

theorem exists_depth (k : ℂ) : ∃ n : ℕ, 0 < k.re+n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-k.re)
  exact ⟨n,by linarith⟩

def E (R : ℝ → ℝ) (W : Weight) (k : ℂ) := layer R (exists_depth k).choose W k

theorem use_layer (h : Path R) (hw : Nice W) (hn : 0 < k.re+n) :
    E R W k = layer R n W k :=
  funext fun t => compatible h hw (exists_depth k).choose_spec hn t

theorem reg (h : Path R) (hw : Nice W) (k : ℂ) (j : ℕ) : Reg j (E R W) k := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((j:ℝ)-k.re)
  have hh : 0 < k.re+n := by linarith [Nat.cast_nonneg (α := ℝ) j]
  apply (regular h hw n (j := j) (k := k) (by linarith)).congr
  filter_upwards [(isOpen_lt continuous_const (continuous_re.add
    (continuous_const (y := (n:ℝ))))).mem_nhds hh] with z hz
  exact (use_layer h hw (n := n) hz).symm

theorem hol (h : Path R) (hw : Nice W) (t : ℝ) :
    Differentiable ℂ (fun k => E R W k t) :=
  fun k => ((reg h hw k 0).basic.par t).differentiableAt

theorem positive (h : Path R) (hw : Nice W) (hk : 0 < k.re) (t : ℝ) :
    E R W k t = scale k ^2 * moment R W k t := by
  rw [use_layer h hw (n := 0) (by simpa using hk),layer]

theorem shift (h : Path R) (hw : Nice W) (k : ℂ) (t : ℝ) :
    E R W k t = (k+1)^2 * E R (a R (c R W)) (k+1) t -
      (k+1) * E R (b R (c R W)) (k+1) t -
      (k+1) * E R (a R (d R W)) (k+1) t +
      E R (b R (d R W)) (k+1) t := by
  obtain ⟨n,hn⟩ := exists_depth (k+1)
  rw [use_layer h hw (n := n+1) (by rw [add_re,one_re] at hn;push_cast;linarith),
    layer,use_layer h (na h (nc h hw)) hn,use_layer h (nb h (nc h hw)) hn,
    use_layer h (na h (nd h hw)) hn,use_layer h (nb h (nd h hw)) hn]

end Cue.AngleEntire

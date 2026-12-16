import Cue.StepSymbol
import Cue.StepJet

/-! The Taylor coefficients of the normalized Euler equations. -/
noncomputable section
namespace Cue.StepRows
open StepSymbol StepTable StepPoly StepJet StepEuler EdgeFactors EdgeData
open scoped ContDiff Topology

def stage (k : ℂ) (c : Table) (b : Bool) (n : ℕ) : Table :=
  fun s x => ∑ j ∈ Finset.range n, q b j k x * layers k c j s x

variable {k x y w : ℂ} {c : Table}

theorem regular (p : Poly) (k : ℂ) : ContDiff ℝ ∞ (fun t : ℝ => ev k (1+t) p) := by
  simpa [Function.comp_def] using ((EdgeParams.ev_good p).radial k).comp (f := fun t : ℝ => 1+t)
    (contDiff_const.add contDiff_id)

theorem q_jet (b : Bool) (k : ℂ) (j : ℕ) :
    Has (q b j k) (ev k 0 (z b j 0)) (ev k 0 (z b j 1)) (ev k 0 (z b j 2)) :=
  StepJet.expand (regular (tail₃ b j) k)

theorem smooth (hc : Smooth c) (b : Bool) (k : ℂ) (n : ℕ) :
    Smooth (stage k c b n) := by
  intro s
  exact ContDiff.sum (fun j _ => (q_jet b k j).smooth.mul (good hc k j s))

def val (k x y w : ℂ) (p : Poly) := E k x y w p.denote

def Matches (k x y w : ℂ) (g : Fn) (t : Trio) (m : ℂ) :=
  Has g (m * val k x y w t.x) (m * val k x y w t.y) (m * val k x y w t.z)

theorem twice_val (f : Face) (k x y w : ℂ) :
    val k x y w (twice f) = 2*a k (some f) := by
  cases f <;> simp [val,E,twice,a,root,Cone.w₂,Cone.w₃,Cone.w₄,
    Period.k,Period.atPoint,Poly.denote_ofNat 8,Poly.denote_ofNat 10] <;> ring

theorem raised (f : Face) {g : Fn} (hg : Has g x y w) (k : ℂ) (j : ℕ) :
    Matches k x y w (layers k (fun _ => g) j (some f)) (iter f j) ((2:ℂ)^j)⁻¹ := by
  induction j with
  | zero =>
    simpa [Matches,val,E,layers,iter,Period.e₀,Period.e₁,Period.e₂,Period.atPoint] using hg
  | succ j ih =>
    apply (Has.raise ih (a k (some f)-j)).convert
    all_goals
      simp only [iter,lift,val,Poly.denote_reduce,Poly.denote_mul,Poly.denote_add,
        Poly.denote_sub,Poly.denote_cn,Period.nat_2,Period.nat_4,map_add,map_sub,map_mul,
        map_ofNat,E,Period.atPoint,MvPolynomial.eval₂Hom_C,Int.coe_castRingHom,
        Int.cast_natCast]
      have ht := twice_val f k x y w
      unfold val E Period.atPoint at ht
      rw [ht,pow_succ,mul_inv_rev]
      ring

theorem match_layers (f : Face) (k : ℂ) (j : ℕ)
    (h : Has (c (some f)) x y w) :
    Matches k x y w (layers k c j (some f)) (iter f j) ((2:ℂ)^j)⁻¹ := by
  have he (n : ℕ) : layers k c n (some f) = layers k (fun _ => c (some f)) n (some f) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [layers,ih]
  rw [he]
  exact raised f h _ j

theorem eval_mul {t : Trio} {g : Fn} {j : ℕ} (hj : j < 8) {b : Bool}
    (h : Matches k x y w g t ((2:ℂ)^j)⁻¹) :
    Matches k x y w (fun u => q b j k u * g u)
      (StepSymbol.mul (2^(7-j)) (times (atom b j) t)) ((128:ℂ)⁻¹) := by
  have he : ((2:ℂ)^j)⁻¹ = (128:ℂ)⁻¹ * (2:ℂ)^(7-j) := by
    interval_cases j <;> norm_num
  apply ((q_jet b k j).mul h).convert
  all_goals
    simp only [val,StepSymbol.mul,times,atom,Poly.denote_reduce,Poly.denote_mul,Poly.denote_pow,
      Poly.denote_add,map_add,map_mul,map_pow,Period.nat_2,map_ofNat,
      specialize b hj 0 (by decide),specialize b hj 1 (by decide),specialize b hj 2 (by decide),he]
    ring

theorem matching {f : Face} (k : ℂ) (b : Bool) (n : ℕ) (hn : n ≤ 8)
    (h : Has (c (some f)) x y w) :
    Matches k x y w (stage k c b n (some f)) (partialRow f b n) ((128:ℂ)⁻¹) := by
  induction n with
  | zero =>
    simpa [Matches,stage,partialRow,val] using C 0
  | succ j ih =>
    have hf := eval_mul (b := b) (show j < 8 from hn) (match_layers f k j h)
    have hm := Has.add (ih (by omega)) hf
    unfold stage
    simp_rw [Finset.sum_range_succ]
    apply hm.convert
    all_goals simp only [partialRow,StepSymbol.add,val,Poly.denote_reduce,
      Poly.denote_add,map_add,mul_add]

end Cue.StepRows

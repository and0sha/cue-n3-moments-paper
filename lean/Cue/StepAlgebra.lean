import Cue.StepRows

/-! Evaluation and cancellation of the nonzero scalar multipliers in
the three Taylor eliminations. -/
noncomputable section
namespace Cue.StepAlgebra
open StepPoly StepRows StepSymbol StepRate EdgeFactors StepTable

def target (f : Face) (t : Trio) := match f with
  | .triple => t.x
  | .radial => t.y
  | .pair => t.z

variable {k x y w : ℂ}

theorem positive (hk : 4 < k.re) : d k ≠ 0 := by
  simp only [d,ne_eq,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)]
  push Not
  repeat' constructor
  all_goals intro h;have he := congrArg Complex.re h;norm_num at he <;> linarith

theorem A_ne (hk : 4 < k.re) (x y w : ℂ) : val k x y w A ≠ 0 := by
  simp [val,A,E,Period.k,Period.atPoint,Poly.denote_ofNat 12,Poly.denote_ofNat 13]
  repeat' constructor
  all_goals intro h;have he := congrArg Complex.re h;norm_num at he;linarith

theorem BC_ne (hk : 4 < k.re) (x y w : ℂ) :
    val k x y w B * val k x y w C ≠ 0 := by
  simp [val,B,C,E,Period.k,Period.atPoint,Poly.denote_ofNat 6,Poly.denote_ofNat 11,
    Poly.denote_ofNat 13,Poly.denote_ofNat 144]
  repeat' constructor
  all_goals intro h;have he := congrArg Complex.re h;norm_num at he;linarith

theorem eliminate (hk : 4 < k.re) (f : Face)
    (hy : val k x y w (P f).y = 0) (hz : val k x y w (P f).z = 0) :
    val k x y w (R f) * val k x y w (target f (Q f)) = val k x y w (high f) := by
  cases f with
  | triple =>
    have hh := congrArg (E k x y w) triple
    rw [Poly.denote_mul,map_mul] at hh
    exact hh
  | radial =>
    have hh := congrArg (E k x y w) radial
    unfold val at hy
    rw [Poly.denote_mul,Poly.denote_sub,Poly.denote_mul,Poly.denote_mul,map_mul,
      map_sub,map_mul,map_mul,hy,mul_zero] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (A_ne hk x y w))
  | pair =>
    have hh := congrArg (E k x y w) pair
    unfold val at hy hz
    simp only [Poly.denote_mul,Poly.denote_reduce,Poly.denote_sub,map_mul,map_sub,
      hy,hz,mul_zero,sub_zero] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (BC_ne hk x y w))

theorem num_eval (k x y w : ℂ) (f : Face) :
    val k x y w (high f) = 128*9*d k*num true f k*x := by
  cases f <;> simp [val,E,high,d,scale,T,num,Period.k,Period.e₀,Period.atPoint,
    Poly.denote_ofNat 1152,Poly.denote_ofNat 128,Poly.denote_ofNat 13,
    Poly.denote_ofNat 7,ResiduePhysical.sign]

theorem den_eval (k x y w : ℂ) (f : Face) :
    val k x y w (R f) = den f k := by
  cases f <;> simp [val,E,R,den,Period.k,Period.atPoint,
    Poly.denote_ofNat 32,Poly.denote_ofNat 12,Poly.denote_ofNat 7]

def phase (i : Bool) : Face → ℂ
  | .radial => τ i
  | _ => 1

theorem transfer (hk : 4 < k.re) (i : Bool) (f : Face) (u : ℂ)
    (hy : val k x y w (P f).y = 0) (hz : val k x y w (P f).z = 0)
    (he : (128:ℂ)⁻¹ * val k x y w (target f (Q f)) =
      phase i f * (9 * d k * u)) :
    den f k * u = num i f k * x := by
  have hh := eliminate hk f hy hz
  rw [num_eval,den_eval] at hh
  have ht : num i f k = phase i f * num true f k := by
    cases f <;> simp [phase,num,τ,ResiduePhysical.sign,mul_assoc]
  have hs : phase i f * phase i f = 1 := by
    cases f <;> cases i <;> simp [phase,τ,ResiduePhysical.sign]
  rw [ht]
  apply mul_left_cancel₀ (positive hk)
  linear_combination phase i f * hh / 1152 - phase i f * den f k * he / 9 - (d k*den f k*u)*hs

end Cue.StepAlgebra

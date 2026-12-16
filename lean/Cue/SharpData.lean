import Cue.ShiftIdentity

/-!
# A polynomial lowering operator of order seven

Eliminate the radius denominator simultaneously by using L and θL.
The only parameter factors left have roots 0, -1, -2, -3/2,
-7/2 and -13/4. The integer multiplier is a harmless common scale.
-/
namespace Cue.SharpData
open Poly Input DualPoly

def source := include_str "../descent/sharp.json"
def parse : Read (List Poly) := do
  let ps := (← (← Lean.Json.parse source).getArr?).toList
  unless ps.length = 11 do throw "wrong certificate size"
  ps.mapM fun block => do return ⟨← matrix Exps.zero block true⟩
def data := value parse

def scale : ℕ := 5041914484992147108661885278460963459396570568220544693285731096151875840
def F := data[0]!
def G := data[1]!
def H (i : ℕ) := data[i+2]!
def d : Poly := (144 : Poly) * (Period.k + (2 : Poly)) * ((8 : Poly) * Period.k + (13 : Poly)) + Period.u * data[10]!
def b := -(cn scale)*(Period.k+1)*(Period.k+2)*(2*Period.k+3)*(4*Period.k+13)
def p (i : ℕ) : Poly := if i < 7 then P[i]! else 0
def q (i : ℕ) : Poly := if i < 6 then dn.tail[i]! else 0
def prev : ℕ → Poly
  | 0 => 0
  | i+1 => p i

theorem valid : ok parse = true := by native_decide

theorem denominator : dn[0]!.denote = (DescentData.den * Period.u^2 * d).denote :=
  Poly.sound _ _ (by native_decide)

private theorem identities : ∀ i : Fin 8, check (b * q i)
    (F * p i + G * (theta (p i) + prev i) + d * H i) = true := by
  native_decide

theorem identity (i : ℕ) (hi : i ∈ Finset.range 8) :
    (b * q i).denote = (F * p i + G * (theta (p i) + prev i) + d * H i).denote :=
  Poly.sound _ _ (identities ⟨i,Finset.mem_range.mp hi⟩)

noncomputable section

open Lowering
def factor (k : ℂ) : ℂ := -(scale:ℂ)*(k+1)*(k+2)*(2*k+3)*(4*k+13)

theorem factor_eq (k : ℂ) (t : ℝ) : coeff k b t = factor k := by
  simp only [b, factor, coeff, Period.k, denote_mul, denote_add, denote_neg, denote_var, denote_cn,
    Period.nat_1,Period.nat_2,Period.nat_3,Period.nat_4,denote_ofNat 13,Period.atPoint,
    map_mul, map_add, map_neg, map_one, map_ofNat, MvPolynomial.eval₂Hom_X']
  simp [Gauge.coordinates]

theorem den_eq (k : ℂ) (t : ℝ) :
    coeff k dn[0]! t = ShiftIdentity.constant k * Complex.exp t ^ 2 * coeff k d t := by
  simp only [coeff, denominator, DescentData.den, denote_mul, denote_pow, denote_add, denote_neg,
    Period.nat_4, Period.nat_2, denote_ofNat 7, Period.k, Period.u, denote_var, map_add, map_mul,
    map_neg, map_pow, map_ofNat, Period.atPoint, MvPolynomial.eval₂Hom_X', ShiftIdentity.constant]
  simp [Gauge.coordinates]

theorem at_zero (k : ℂ) :
    Period.atPoint (Gauge.coordinates k 0) d.denote = 144*(k+2)*(8*k+13) := by
  simp only [d,Period.k,Period.u,denote_mul,denote_add,denote_var,Period.nat_2,
    denote_ofNat 8,denote_ofNat 13,denote_ofNat 144,Period.atPoint,map_add,map_mul,map_ofNat,
    MvPolynomial.eval₂Hom_X']
  simp [Gauge.coordinates]

end

end Cue.SharpData

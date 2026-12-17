import Cue.ShiftBase
import Cue.PackedModel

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

def coefficients : List (List Packed.Cell) := by run_tac Packed.Reify.table parse
def data := Input.polys coefficients

run_cmd do
  unless Packed.sameTable data parse do throwError "sharp input reconstruction failed"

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

namespace Checked
open Packed
def polys := coefficients.map Witness.params
def den := -4 * Model.k^2 * (2*Model.k+7)
def F := polys[0]!
def G := polys[1]!
def H (i : ℕ) := polys[i+2]!
def d : Witness := (144 : Witness) * (Model.k + (2 : Witness)) * ((8 : Witness) * Model.k + (13 : Witness)) + Model.u * polys[10]!
def b := -(Witness.cn scale)*(Model.k+1)*(Model.k+2)*(2*Model.k+3)*(4*Model.k+13)
def p (i : ℕ) : Witness := if i < 7 then Model.P[i]! else 0
def q (i : ℕ) : Witness := if i < 6 then Model.dn.tail[i]! else 0
def prev : ℕ → Witness
  | 0 => 0
  | i+1 => p i

def left (i : ℕ) := b * q i
def right (i : ℕ) := F * p i + G * (Model.u * Witness.diff 5 (p i) + prev i) + d * H i
def radix : Radix := ⟨416,1,32,32⟩

end Checked

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem denominator : dn[0]!.denote = (DescentData.den * Period.u^2 * d).denote :=
  Packed.Witness.certify Checked.radix Packed.Model.dn[0]!
    (Checked.den * Packed.Model.u^2 * Checked.d) rfl rfl (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem identities : ∀ i : Fin 8,
    Packed.Witness.verify Checked.radix (Checked.left i) (Checked.right i) = true := by
  decide +kernel

private theorem atIndex (i : Fin 8) :
    (b * q i).denote = (F * p i + G * (theta (p i) + prev i) + d * H i).denote := by
  have h := Packed.Witness.sound _ _ _ (identities i)
  fin_cases i <;> exact h

theorem identity (i : ℕ) (hi : i ∈ Finset.range 8) :
    (b * q i).denote = (F * p i + G * (theta (p i) + prev i) + d * H i).denote :=
  atIndex ⟨i,Finset.mem_range.mp hi⟩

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

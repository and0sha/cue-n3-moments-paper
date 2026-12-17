import Cue.Certificates
import Cue.Tangency

/-! # Factor of the highest Euler coefficient for the analysis at zero -/
namespace Cue.OriginData
open Poly Period Input

def a₀ : Poly := 3744*u^5 + 3483*u^4 + 423*u^3 - 110*u^2 - 53*u + 1
def a₁ : Poly := 4176*u^5 + 9432*u^4 + 56*u^3 - 446*u^2 + 316*u + 2
def a₂ : Poly := 1152*u^5 + 10860*u^4 - 5668*u^3 + 1244*u^2 - 364*u - 24
def a₃ : Poly := 5184*u^4 - 4784*u^3 + 872*u^2 - 160*u + 40
def a₄ : Poly := 16*(u-1)*(3*u+1)*(4*u-1)^2

def leading : Poly :=
  (u-1)^3 * (3*u-1) * (4*u-1) * (9*u-1) *
    (a₀ + k*a₁ + k^2*a₂ + k^3*a₃ + k^4*a₄)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- Regroup the previously checked factorization by powers of k.
The regrouping is a ring identity in the polynomial ring. -/
theorem top : Q[6]!.denote = leading.denote := by
  rw [Certificates.leading_factor]
  simp only [Period.leading,Period.apparent,leading,a₀,a₁,a₂,a₃,a₄,
    u,Period.k,denote_var,denote_mul,denote_pow,denote_add,denote_sub,denote_neg,
    Period.nat_1,Period.nat_2,Period.nat_3,Period.nat_4,
    denote_ofNat 1152,denote_ofNat 4176,denote_ofNat 3744,denote_ofNat 768,
    denote_ofNat 5184,denote_ofNat 10860,denote_ofNat 9432,denote_ofNat 3483,
    denote_ofNat 896,denote_ofNat 4784,denote_ofNat 5668,denote_ofNat 56,
    denote_ofNat 423,denote_ofNat 48,denote_ofNat 872,denote_ofNat 1244,
    denote_ofNat 446,denote_ofNat 110,denote_ofNat 96,denote_ofNat 160,
    denote_ofNat 364,denote_ofNat 316,denote_ofNat 53,denote_ofNat 6,
    denote_ofNat 9,denote_ofNat 24,denote_ofNat 40,denote_ofNat 16]
  ring

end Cue.OriginData

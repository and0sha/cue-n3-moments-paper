import Cue.Tangency
import Cue.Certificates

/-! The algebraic content of (3.2) in the notation of Section 3.1. -/
noncomputable section
namespace Cue.Identity
open Cue.Input Cue.Period Cue.Poly
open MvPolynomial (pderiv)

def θ (p : Ring6) := u.denote * pderiv 5 p
def Q : ℕ → Ring6
  | 0 => 1
  | n+1 => B.denote * θ (Q n) + (k.denote - n) * θ B.denote * Q n

theorem q_eq (i : ℕ) : (q 1 k i).denote = Q i := by
  induction i with
  | zero => rw [q, nat_1, Q]
  | succ i ih => rw [q_succ, ih, Q]; rfl

theorem Y_eq : Y.denote =
    ∑ i ∈ Finset.range 7, P[i]!.denote * (B.denote^(6-i) * Q i) := by
  rw [Y, weighted_sum, nat_1, one_mul]
  simp only [q_eq]

/-- The polynomial certificate without quotients. The last term of R
uses W = XA/A as proved separately in tangent. -/
theorem divergence :
    B.denote * ((J mainF 9).denote - (k.denote + 3) * (T mainF).denote +
        k.denote * (W mainF).denote) +
      (k.denote - 5) * (X mainF B).denote =
    d.denote * ∑ i ∈ Finset.range 7, P[i]!.denote * (B.denote^(6-i) * Q i) := by
  rw [← Y_eq]
  simpa only [R, denote_mul, denote_reduce, denote_add, denote_sub, nat_3, nat_5]
    using Certificates.moment32

/-- A ring homomorphism may specialize all six indeterminates simultaneously.
In particular, no nonvanishing or integrality condition on k is needed. -/
theorem specialize {S : Type*} [CommRing S] (φ : Ring6 →+* S) :
    φ B.denote * φ (R mainF).denote + (φ k.denote - 5) * φ (X mainF B).denote =
      φ d.denote * φ Y.denote := by
  have h := congrArg φ Certificates.moment32
  simpa only [denote_mul, denote_add, denote_sub, nat_5, map_add, map_mul, map_sub,
    map_ofNat] using h

end Cue.Identity

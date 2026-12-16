import Cue.WeylCutoff

/-!
# The indicial polynomial of the physical equation at the unit circle
The division witnesses are generated from the s operator itself and
verified as identities of integer polynomials before specialization.
-/
namespace Cue.EdgeData
open Poly Input Period

def D : Poly := u-1
def divD (p : Poly) : Poly := ⟨p.terms.flatMap fun t =>
  (List.range t.1.u).map fun i => ({t.1 with u := i},t.2)⟩
def tail (j : ℕ) : Poly :=
  (divD^[j+1]) (Q[j]! * D^3) |>.reduce
def C₀ := 6912*(k+1)*(k+2)*(4*k+13)
def start : ℕ → Poly
  | 3 => -(2*C₀)*(2*k+3)*(3*k+2)*(4*k-1)
  | 4 => C₀*(52*k^2+59*k+3)
  | 5 => -(9*C₀)*(2*k+1)
  | 6 => 2*C₀
  | _ => 0

private theorem check_all : ∀ j : Fin 7,
    check (Q[j.val]! * D^3) (D^j.val * (start j.val + D*tail j.val)) = true := by
  native_decide

noncomputable section

def ev (z x : ℂ) (p : Poly) := atPoint (Gauge.coordinates z x) p.denote
def c (z : ℂ) := (6912:ℂ)*(z+1)*(z+2)*(4*z+13)
def lead (z : ℂ) : ℕ → ℂ
  | 3 => -(2*c z)*(2*z+3)*(3*z+2)*(4*z-1)
  | 4 => c z*(52*z^2+59*z+3)
  | 5 => -(9*c z)*(2*z+1)
  | 6 => 2*c z
  | _ => 0

theorem start_eq (z x : ℂ) (j : ℕ) (hj : j ∈ Finset.range 7) :
    ev z x (start j) = lead z j := by
  have : j < 7 := Finset.mem_range.mp hj
  interval_cases j <;> simp only [start,lead,C₀,c,ev,atPoint,Period.k,denote_mul,denote_add,
    denote_neg,denote_sub,denote_var,denote_pow,denote_ofNat 6912,denote_ofNat 13,
    denote_ofNat 52,denote_ofNat 59,denote_ofNat 9,Period.nat_1,Period.nat_2,Period.nat_3,
    Period.nat_4,Period.nat_0,map_pow,map_mul,map_add,map_neg,map_sub,map_one,map_zero,
    map_ofNat,MvPolynomial.eval₂Hom_X'] <;> simp [Gauge.coordinates]

theorem coeff (z x : ℂ) (j : ℕ) (hj : j ∈ Finset.range 7) :
    Gauge.q z j x * (x-1)^3 =
      (x-1)^j * (lead z j + (x-1)*ev z x (tail j)) := by
  have h := congrArg (atPoint (Gauge.coordinates z x)) (sound _ _
    (check_all ⟨j,Finset.mem_range.mp hj⟩))
  rw [← start_eq z x j hj]
  simp only [D,denote_mul,denote_pow,denote_add,denote_sub,Period.nat_1,u,denote_var,
    map_mul,map_add,map_sub,map_pow,map_one] at h
  have h₀ : atPoint (Gauge.coordinates z x) (MvPolynomial.X 5) = x := by
    simp [atPoint,Gauge.coordinates]
  rw [h₀] at h
  exact h

def rise (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | j+1 => (w+j)*rise w j

def ind (z w : ℂ) :=
  c z * w*(w+1)*(w+2)*(3*z+w+5)*(4*z+w+9)*(4*z+2*w+5)

set_option maxHeartbeats 600000 in
theorem indicial (z w : ℂ) :
    (∑ j ∈ Finset.range 7, (-1:ℂ)^j * (rise w j * lead z j)) = ind z w := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,lead,rise,ind]
  ring

end

end Cue.EdgeData

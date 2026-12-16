import Cue.Gauge

/-! # Ordinary derivative coefficients for the Euler equation -/
noncomputable section
namespace Cue.OrdBase

def stir : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, j+1 => stir n j + ((j:ℂ)+1) * stir n (j+1)

def q (k : ℂ) (j : ℕ) (s : ℂ) :=
  ∑ i ∈ Finset.range 7, Gauge.q k i s * (stir i j * s^j)

end Cue.OrdBase

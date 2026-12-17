import Cue.JetBase
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
/-! # Indicial roots and the limiting Wronskian
Changing from falling factorials to powers gives a Vandermonde
matrix. No ordering by the real parts of the roots is required. -/
noncomputable section
namespace Cue.BasisRoots
open JetBase EdgeFactors Cone ResidueParameter Matrix Filter
open scoped Topology

def exponent (k : ℂ) : Fin 6 → ℂ := ![0,1,2,-w₄ k,-w₃ k,-w₂ k]

theorem root (k : ℂ) (i : Fin 6) : Root k (exponent k i) := by
  fin_cases i <;> simp [exponent,Root]

set_option maxHeartbeats 700000 in
theorem distinct_of_nonresonant {k : ℂ} (hk : Cone.Nonresonant k) : Function.Injective (exponent k) := by
  obtain ⟨a,b,d⟩ := avoid_taylor hk 0
  obtain ⟨a',b',d'⟩ := avoid_taylor hk (-1)
  obtain ⟨a'',b'',d''⟩ := avoid_taylor hk (-2)
  obtain ⟨u,v,z⟩ := avoid_translates hk 0
  norm_num [sub_eq_zero] at *
  have eq (m n : ℂ) : m = -n ↔ n = -m := by constructor <;> intro h <;> linear_combination h
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | simp [exponent] at h
  all_goals exfalso
  all_goals first | contradiction | exact u h.symm | exact v h.symm | exact z h.symm |
    exact a' ((eq _ _).mp h) | exact b' ((eq _ _).mp h) | exact d' ((eq _ _).mp h) |
    exact a'' ((eq _ _).mp h) | exact b'' ((eq _ _).mp h) | exact d'' ((eq _ _).mp h) |
    exact a' (neg_eq_iff_eq_neg.mp h) | exact b' (neg_eq_iff_eq_neg.mp h) |
    exact d' (neg_eq_iff_eq_neg.mp h) | exact a'' (neg_eq_iff_eq_neg.mp h) |
    exact b'' (neg_eq_iff_eq_neg.mp h) | exact d'' (neg_eq_iff_eq_neg.mp h)

theorem distinct {k : ℂ} (hk : k ∈ domain) : Function.Injective (exponent k) :=
  distinct_of_nonresonant hk.2

def limit (v : Fin 6 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun j i => falling (v i) j

def powers : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1,0,0,0,0,0;
     0,1,0,0,0,0;
     0,1,1,0,0,0;
     0,1,3,1,0,0;
     0,1,7,6,1,0;
     0,1,15,25,10,1]

theorem multiply (v : Fin 6 → ℂ) :
    powers * limit v = (vandermonde v).transpose := by
  ext j i
  rw [mul_apply,transpose_apply,vandermonde_apply]
  fin_cases j <;> simp [powers,limit,Fin.sum_univ_succ,falling_succ,falling_zero] <;> ring

theorem nonsingular {v : Fin 6 → ℂ} (hv : Function.Injective v) :
    (limit v).det ≠ 0 := by
  have h := det_vandermonde_ne_zero_iff.mpr hv
  rw [← det_transpose,← multiply,det_mul] at h
  exact (mul_ne_zero_iff.mp h).2

abbrev Family := Fin 6 → ℝ → ℂ

def wronskian (y : Family) (t : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun j i => iteratedDeriv j (y i) t

def scaled (y : Family) (v : Fin 6 → ℂ) (t : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun j i => (t:ℂ)^(j:ℕ) * wronskian y t j i / (t:ℂ)^(v i)

theorem scaling (y : Family) (v : Fin 6 → ℂ) (t : ℝ) :
    scaled y v t = diagonal (fun j : Fin 6 => (t:ℂ)^(j:ℕ)) * wronskian y t *
      diagonal (fun i : Fin 6 => ((t:ℂ)^(v i))⁻¹) := by
  ext i j
  rw [mul_diagonal,diagonal_mul,← div_eq_mul_inv]
  rfl

theorem det_ne_of_nonresonant {k : ℂ} (hk : Cone.Nonresonant k) (y : Family)
    (h : ∀ i, ∀ j : ℕ, Tendsto (fun t : ℝ =>
      (t:ℂ)^j * iteratedDeriv j (y i) t / (t:ℂ)^(exponent k i))
        (𝓝[>] 0) (𝓝 (falling (exponent k i) j))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (wronskian y t).det ≠ 0 := by
  have ht : Tendsto (scaled y (exponent k)) (𝓝[>] 0) (𝓝 (limit (exponent k))) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => h i j
  have hd : Continuous (fun A : Matrix (Fin 6) (Fin 6) ℂ => A.det) := continuous_id.matrix_det
  filter_upwards [(hd.continuousAt.tendsto.comp ht).eventually
    (eventually_ne_nhds (nonsingular (distinct_of_nonresonant hk)))] with t hn
  change (scaled y (exponent k) t).det ≠ 0 at hn
  rw [scaling,det_mul,det_mul] at hn
  exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2

theorem det_ne {k : ℂ} (hk : k ∈ domain) (y : Family)
    (h : ∀ i, ∀ j : ℕ, Tendsto (fun t : ℝ =>
      (t:ℂ)^j * iteratedDeriv j (y i) t / (t:ℂ)^(exponent k i))
        (𝓝[>] 0) (𝓝 (falling (exponent k i) j))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (wronskian y t).det ≠ 0 :=
  det_ne_of_nonresonant hk.2 y h

end Cue.BasisRoots

import Cue.Continuation
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear assembly of scalar continuations of the Weyl integral

Choose scalar continuations only on an algebraic basis of the test
space and extend linearly. This resolves any ambiguity concerning the
literal values of the functions at poles. All scalar restrictions and
the identity of the initial integrals are preserved. This argument
does not address continuity in a topology on test functions.
-/

noncomputable section
namespace Cue.TestSpace

open TestFamily Continuation Filter
open scoped Topology

def space (l r : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {φ | Test l r φ}
  zero_mem' := ⟨contDiff_const,EventuallyEq.rfl,EventuallyEq.rfl⟩
  add_mem' := by
    intro φ ψ hφ hψ
    exact ⟨hφ.1.add hψ.1, by simpa using hφ.2.1.add hψ.2.1,
      by simpa using hφ.2.2.add hψ.2.2⟩
  smul_mem' := by
    intro c φ hφ
    exact ⟨contDiff_const.mul hφ.1, WeakParts.vanish_product hφ.2.1 _,
      WeakParts.vanish_product hφ.2.2 _⟩

def meromorphic : Submodule ℂ (ℂ → ℂ) where
  carrier := {F | Meromorphic F}
  zero_mem' := fun z => MeromorphicAt.const 0 z
  add_mem' := fun {_ _} hf hg z => (hf z).add (hg z)
  smul_mem' := fun c _ hf z => (MeromorphicAt.const c z).mul (hf z)

variable {l r : ℝ}

def original (l r : ℝ) (z : ℂ) (hz : 0 < z.re) : space l r →ₗ[ℂ] ℂ where
  toFun φ := ∫ s in l..r, Physical.original z s * φ.val s
  map_add' := by
    intro φ ψ
    have hc := Lebesgue.original_continuous hz
    have hφ : Test l r φ.val := φ.property
    have hψ : Test l r ψ.val := ψ.property
    change (∫ s in l..r, Physical.original z s * (φ.val s + ψ.val s)) = _
    simp only [mul_add]
    exact intervalIntegral.integral_add ((hc.mul hφ.1.continuous).intervalIntegrable l r)
      ((hc.mul hψ.1.continuous).intervalIntegrable l r)
  map_smul' := by
    intro c φ
    change (∫ s in l..r, Physical.original z s * (c * φ.val s)) =
      c * ∫ s in l..r, Physical.original z s * φ.val s
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    ring

def pair (L : space l r →ₗ[ℂ] (ℂ → ℂ)) : Pairing l r := by
  classical
  refine ⟨fun z φ => if h : φ ∈ space l r then L ⟨φ,h⟩ z else 0, ?_, ?_⟩
  · intro z φ ψ hφ hψ
    change φ ∈ space l r at hφ
    change ψ ∈ space l r at hψ
    have h : (fun t => φ t + ψ t) ∈ space l r := (space l r).add_mem hφ hψ
    dsimp only
    rw [dif_pos h,dif_pos hφ,dif_pos hψ]
    exact congrFun (L.map_add ⟨φ,hφ⟩ ⟨ψ,hψ⟩) z
  · intro z c φ hφ
    change φ ∈ space l r at hφ
    have h : (fun t => c * φ t) ∈ space l r := (space l r).smul_mem c hφ
    dsimp only
    rw [dif_pos h,dif_pos hφ]
    exact congrFun (L.map_smul c ⟨φ,hφ⟩) z

theorem pair_eval (L : space l r →ₗ[ℂ] (ℂ → ℂ)) {φ : ℝ → ℂ} (hφ : Test l r φ) (z : ℂ) :
    (pair L).eval z φ = L ⟨φ,hφ⟩ z := by
  change φ ∈ space l r at hφ
  simp [pair,hφ]

/-- Any vector subspace of the scalar parameter functions may be used.
For instance it may encode a common pole bound or a region of regularity. -/
theorem assemble (V : Submodule ℂ (ℂ → ℂ))
    (he : ∀ φ, Test l r φ → ∃ F ∈ V, ∀ z : ℂ, 0 < z.re →
      F z = ∫ s in l..r, Physical.original z s * φ s) :
    ∃ M : Pairing l r, (∀ φ, Test l r φ → (fun z => M.eval z φ) ∈ V) ∧ Extends M := by
  let B := Module.Free.chooseBasis ℂ (space l r)
  choose f hf ha using fun i => he (B i).val (B i).property
  let L := B.constr ℂ (fun i => (⟨f i, hf i⟩ : V))
  let T := V.subtype.comp L
  refine ⟨pair T, ?_, ?_⟩
  · intro φ hφ
    simp only [pair_eval T hφ]
    exact (L ⟨φ,hφ⟩).property
  · intro φ hφ z hz
    have h : (LinearMap.proj z).comp T = original l r z hz := by
      refine B.ext fun i => ?_
      change ((L (B i)).val) z = _
      rw [show L (B i) = ⟨f i,hf i⟩ from B.constr_basis ℂ _ i]
      exact ha i z hz
    rw [pair_eval T hφ]
    have h₁ := DFunLike.congr_fun h (⟨φ,hφ⟩ : space l r)
    simp only [LinearMap.comp_apply,LinearMap.proj_apply] at h₁
    exact h₁

/-- Existence of scalar continuations on fixed tests suffices to build
a linear weakly meromorphic family satisfying the exact integral formula. -/
theorem build (he : ∀ φ, Test l r φ → ∃ F : ℂ → ℂ, Meromorphic F ∧
    ∀ z : ℂ, 0 < z.re → F z = ∫ s in l..r, Physical.original z s * φ s) :
    ∃ M : Pairing l r, WeakMeromorphic M ∧ Extends M :=
  assemble meromorphic he

end Cue.TestSpace

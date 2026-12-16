import Cue.ResidueTerms
import Cue.ConeOuter

/-!
# Feeding the actual outer cone error into the residue argument

Each regular direction and each local Mellin parameter may require
its own smooth envelope and truncation. The conclusion makes no
analytic continuation assumption about the integrated error.
-/
noncomputable section
namespace Cue.ResidueOuter

open Set Metric MeasureTheory Filter MixedTaylor ResidueTerms ResidueAvoid
open scoped Topology ContDiff

variable {b : ℝ} {p k : ℂ} {F G R : ℂ → ℂ}

/-- The smooth factors left after removing the explicit power of the
cone polynomial for one direction, with the size and support conditions
of the local integration theorem. -/
structure Envelope (p : ℂ) where
  H : Amplitude
  σ : ℝ
  u : ℝ
  t : ℝ
  C : ℝ
  δ : ℝ
  L : ℝ
  r : ℝ
  smooth : ContDiff ℝ ∞ H
  valid : ∀ x ∈ tsupport H, ConeOuter.Valid σ u t x.2
  holomorphic : ∀ x, DifferentiableOn ℂ (fun w => H (w,x)) (ball p r)
  radius : 0 < r
  cut : 1 ≤ C
  lower : C * (2*L) ≤ δ
  small : 2*L ≤ 1/2
  upper : δ ≤ 1
  positive : 0 < δ

def weighted (E : Envelope p) (m n : ℕ) (k w : ℂ) (x : ℝ × ℝ) :=
    Outer.weighted (Cone.radial w k) x.1 x.2
      (ConeOuter.difference E.H E.σ E.u E.t m n E.C E.δ k w x)

def remainder (E : Envelope p) (m n : ℕ) (k w : ℂ) :=
    ∫ x in Outer.corner E.L, weighted E m n k w x

theorem choose (hp : p ∈ window k b) (E : Envelope p) (N : ℕ) :
    ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧ Piece k p (remainder E m n k) ∧
      ∀ᶠ w in 𝓝 p, IntegrableOn (weighted E m n k w) (Outer.corner E.L) := by
  obtain ⟨m,n,hm,hn,ha,hi⟩ := ConeOuter.integrated E.smooth E.valid E.holomorphic
    E.radius k hp.2.2 E.cut E.lower E.small E.upper E.positive N
  exact ⟨m,n,hm,hn,.hol ha,hi⟩

/-- A finite list of local cone remainder integrals suffices. Allow
individual subtractions to have different orders. The witness W need
only be given for orders for which ordinary local integrability holds. -/
inductive Local (k p : ℂ) : (ℂ → ℂ) → Prop
  | term {T : ℂ → ℂ} (h : Piece k p T) : Local k p T
  | cone {T : ℂ → ℂ} (E : Envelope p) (N : ℕ)
      (h : ∀ m n : ℕ, N ≤ m → N ≤ n →
        (∀ᶠ w in 𝓝 p, IntegrableOn (weighted E m n k w) (Outer.corner E.L)) →
        ∃ W : ℂ → ℂ, Piece k p W ∧
          (fun w => W w + remainder E m n k w) =ᶠ[𝓝[≠] p] T) : Local k p T
  | add {A B : ℂ → ℂ} (ha : Local k p A) (hb : Local k p B) :
      Local k p (fun w => A w + B w)
  | mul {A B : ℂ → ℂ} (ha : Local k p A) (hb : Local k p B) :
      Local k p (fun w => A w * B w)
  | congr {A B : ℂ → ℂ} (ha : Local k p A) (he : A =ᶠ[𝓝[≠] p] B) :
      Local k p B

theorem Local.expression (hp : p ∈ window k b) (h : Local k p F) :
    ∃ T : ℂ → ℂ, Piece k p T ∧ T =ᶠ[𝓝[≠] p] F := by
  induction h with
  | term h => exact ⟨_,h,EventuallyEq.rfl⟩
  | cone E N h =>
    obtain ⟨m,n,hm,hn,he,hi⟩ := choose hp E N
    obtain ⟨W,hw,h'⟩ := h m n hm hn hi
    exact ⟨_,hw.add he,h'⟩
  | add _ _ a c =>
    obtain ⟨_,ha,he⟩ := a
    obtain ⟨_,hc,he'⟩ := c
    exact ⟨_,ha.add hc,he.add he'⟩
  | mul _ _ a c =>
    obtain ⟨_,ha,he⟩ := a
    obtain ⟨_,hc,he'⟩ := c
    exact ⟨_,ha.mul hc,he.mul he'⟩
  | congr _ he a =>
    obtain ⟨_,ha,h'⟩ := a
    exact ⟨_,ha,h'.trans he⟩

theorem assemble (h : ∀ p ∈ window k b, Local k p R) : Subtractions k b R :=
  fun _ hp => Local.expression hp (h _ hp)

end Cue.ResidueOuter

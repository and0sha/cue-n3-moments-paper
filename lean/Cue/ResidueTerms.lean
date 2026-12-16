import Cue.ResidueAvoid

/-!
# Remainders from finite endpoint subtractions

The number and choice of subtraction terms may change between Mellin
neighborhoods. Taylor denominators and collisions d ∈ ℤ are allowed,
as well as all positive shifts from the three sector faces. We prove
that every such remainder is meromorphic in the required domain and
has zero residue at the three leading points.
-/
noncomputable section
namespace Cue.ResidueTerms

open Complex Filter Cone Frobenius Endpoint Connection Mellin ResidueWindow

open scoped Topology ContDiff

variable {k p : ℂ} {b : ℝ} {D F G : ℂ → ℂ}

def Face (k p : ℂ) := p = w₂ k ∨ p = w₃ k ∨ p = w₄ k

/-- The strict shifts begin at one, including the half-integer
lattice of the scaled radial face. -/
inductive Den (k : ℂ) : (ℂ → ℂ) → Prop
  | taylor (n : ℕ) : Den k (fun w => w+n)
  | collision (n : ℤ) : Den k (fun w => d w k - n)
  | regular (n : ℕ) : Den k (fun w => w-w₄ k + (n+1:ℕ))
  | radial (n : ℕ) : Den k (fun w => 2*(w-w₃ k) + (n+1:ℕ))
  | pair (n : ℕ) : Den k (fun w => w-w₂ k + (n+1:ℕ))

theorem Den.entire (h : Den k D) : Differentiable ℂ D := by
  cases h <;> (try unfold d) <;> fun_prop

theorem Den.nonzero (h : Den k D) (hk : Nonresonant k) (hp : Face k p) : D p ≠ 0 := by
  cases h with
  | taylor n =>
    obtain ⟨h₄,h₃,h₂⟩ := avoid_taylor hk (-(n : ℤ))
    push_cast at *
    rcases hp with rfl|rfl|rfl
    · exact fun he => h₂ (eq_neg_of_add_eq_zero_left he)
    · exact fun he => h₃ (eq_neg_of_add_eq_zero_left he)
    · exact fun he => h₄ (eq_neg_of_add_eq_zero_left he)
  | collision n =>
    obtain ⟨h₄,h₃,h₂⟩ := avoid_radial hk n
    rcases hp with rfl|rfl|rfl
    · exact sub_ne_zero.mpr h₂
    · exact sub_ne_zero.mpr h₃
    · exact sub_ne_zero.mpr h₄
  | regular n =>
    have a := (avoid_translates hk (2*((n+1:ℕ):ℤ))).1
    have c := (avoid_translates hk ((n+1:ℕ):ℤ)).2.2
    push_cast at *
    rcases hp with rfl|rfl|rfl
    · intro he
      apply c
      linear_combination -he
    · intro he
      apply a
      linear_combination -he
    · simp only [sub_self,zero_add]
      exact_mod_cast Nat.succ_ne_zero n
  | radial n =>
    have a := (avoid_translates hk (-((n+1:ℕ):ℤ))).1
    have c := (avoid_translates hk (-((n+1:ℕ):ℤ))).2.1
    push_cast at *
    rcases hp with rfl|rfl|rfl
    · intro he
      apply c
      linear_combination he/2
    · simp only [sub_self,mul_zero,zero_add]
      exact_mod_cast Nat.succ_ne_zero n
    · intro he
      apply a
      linear_combination he/2
  | pair n =>
    have a := (avoid_translates hk (-((n+1:ℕ):ℤ))).2.2
    have c := (avoid_translates hk (2*((n+1:ℕ):ℤ))).2.1
    push_cast at *
    rcases hp with rfl|rfl|rfl
    · simp only [sub_self,zero_add]
      exact_mod_cast Nat.succ_ne_zero n
    · intro he
      apply c
      linear_combination -he
    · intro he
      apply a
      linear_combination he

theorem Den.shift (h : Den k D) (m : ℕ) : Den k (fun w => D w + m) := by
  cases h with
  | taylor n =>
    convert Den.taylor (k := k) (n+m) using 1
    funext; push_cast; ring
  | collision n =>
    convert Den.collision (k := k) (n-m) using 1
    funext; push_cast; ring
  | regular n =>
    convert Den.regular (k := k) (n+m) using 1
    funext; push_cast; ring
  | radial n =>
    convert Den.radial (k := k) (n+m) using 1
    funext; push_cast; ring
  | pair n =>
    convert Den.pair (k := k) (n+m) using 1
    funext; push_cast; ring

/-- Finite local expressions. The holomorphic building blocks may be
integrals whose analyticity is obtained by local domination. -/
inductive Piece (k p : ℂ) : (ℂ → ℂ) → Prop
  | hol {A : ℂ → ℂ} (h : AnalyticAt ℂ A p) : Piece k p A
  | pole {A : ℂ → ℂ} (h : Den k A) : Piece k p (fun w => (A w)⁻¹)
  | endpoint {A : ℂ → ℂ} {f : ℝ → ℂ} (h : Den k A) (hf : ContDiff ℝ ∞ f) :
      Piece k p (fun w => ac f (A w))
  | model (i : Bool) : Piece k p (fun w => Models.J i w k)
  | add {A B : ℂ → ℂ} (ha : Piece k p A) (hb : Piece k p B) :
      Piece k p (fun w => A w + B w)
  | mul {A B : ℂ → ℂ} (ha : Piece k p A) (hb : Piece k p B) :
      Piece k p (fun w => A w * B w)

theorem Piece.sum (S : Finset ℕ) {A : ℕ → ℂ → ℂ} (h : ∀ j ∈ S, Piece k p (A j)) :
    Piece k p (fun w => ∑ j ∈ S, A j w) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .hol analyticAt_const
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Piece.div (h : Piece k p F) (hd : Den k D) :
    Piece k p (fun w => F w / D w) := by
  simp only [div_eq_mul_inv]
  exact h.mul (.pole hd)

theorem Piece.mellin {f : ℝ → ℂ} (h : Tail b f) (hp : p ∈ ResidueAvoid.window k b) :
    Piece k p (_root_.mellin f) := .hol (h.analytic hp.1)

theorem Piece.meromorphic (h : Piece k p F) : MeromorphicAt F p := by
  induction h with
  | hol h => exact h.meromorphicAt
  | pole h => exact (h.entire.analyticAt p).meromorphicAt.inv
  | endpoint h hf => exact (ac_meromorphic hf _).comp_analyticAt (h.entire.analyticAt p)
  | model i =>
    cases i
    · exact (split_meromorphic k).1 p
    · exact (split_meromorphic k).2 p
  | add _ _ a c => exact a.add c
  | mul _ _ a c => exact a.mul c

theorem Piece.regular (h : Piece k p F) (hk : Nonresonant k) (hp : Face k p) :
    AnalyticAt ℂ F p := by
  induction h with
  | hol h => exact h
  | pole h => exact (h.entire.analyticAt p).inv (h.nonzero hk hp)
  | endpoint h hf => exact (ac_regular hf (fun n => (h.shift n).nonzero hk hp)).comp (h.entire.analyticAt p)
  | model i =>
    cases i
    · exact (Faces.regular hk p hp).1
    · exact (Faces.regular hk p hp).2
  | add _ _ a c => exact a.add c
  | mul _ _ a c => exact a.mul c

/-- Local finite representations suffice. Values at isolated points
need not agree with the holomorphic representative. -/
def Subtractions (k : ℂ) (b : ℝ) (R : ℂ → ℂ) :=
  ∀ p ∈ ResidueAvoid.window k b, ∃ F : ℂ → ℂ, Piece k p F ∧ F =ᶠ[𝓝[≠] p] R

theorem Subtractions.meromorphic (h : Subtractions k b F) :
    MeromorphicOn F (ResidueAvoid.window k b) := by
  intro w hw
  obtain ⟨_,ht,he⟩ := h w hw
  exact ht.meromorphic.congr he

theorem Subtractions.residue (h : Subtractions k b F) (hk : Nonresonant k)
    (hp : Face k p) (hb : p ∈ ResidueAvoid.window k b) :
    HasResidue F p 0 := by
  obtain ⟨_,ht,he⟩ := h p hb
  exact congr_residue (zero_residue (ht.regular hk hp)) he

end Cue.ResidueTerms

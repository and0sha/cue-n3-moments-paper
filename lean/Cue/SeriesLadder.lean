import Cue.SeriesTranslate

/-! # The two Mellin transforms on all three singular progressions

The same normalized power series occurs on both rays. Consequently on
each progression one cross-multiplication cancels every principal part,
even when the leading coefficient is zero. -/
noncomputable section
namespace Cue.SeriesLadder
open Filter EdgeFactors EdgeResidue ResidueParameter BasisPhysical BasisRoots BasisModes
open SeriesTranslate ResiduePhysical Endpoint PrincipalPart
open scoped Topology

variable {k : ℂ}

def index : Face → Fin 6
  | .triple => 3
  | .radial => 4
  | .pair => 5

theorem common (hk : k ∈ domain) :
    ∃ b : Face → ℕ → ℂ, (∀ f, b f 0 = 1) ∧ ∀ (i : Bool) (f : Face) (j : ℕ),
      HasResidue (EdgeMellin.transform i k) (root f k - j)
        ((sign i:ℂ)^j * b f j * amplitude i f k) := by
  obtain ⟨c,v,h,hv⟩ := BasisMoment.both hk
  refine ⟨fun f j => iteratedDeriv j (c (index f)) 0 / (j.factorial:ℂ),?_,?_⟩
  · intro f
    simp [h.2.1]
  intro i f j
  obtain ⟨hs,h₄,h₃,h₂⟩ := hv i
  have he : entry (pack h (sign i) (v i)) f =
      fun x => c (index f) (sign i*x) * amplitude i f k := by
    cases f <;> simp only [entry,pack,index,← h₄,← h₃,← h₂]
  have ht := value hk (expand h hs) f j
  rw [he,iteratedDeriv_mul_const_field (fun x => c (index f) (sign i*x))] at ht
  have hd : iteratedDeriv j (fun x => c (index f) (sign i*x)) 0 =
      (sign i:ℂ)^j * iteratedDeriv j (c (index f)) 0 := by
    cases i
    · simp [sign]
    · simp [sign,iteratedDeriv_comp_neg,Complex.real_smul]
  rw [hd] at ht
  convert ht using 1
  ring

theorem cancel (hk : k ∈ domain) (f : Face) (j : ℕ) :
    Regular (root f k - j) (fun w => amplitude false f k * EdgeMellin.transform true k w -
      ((-1:ℂ)^j * amplitude true f k) * EdgeMellin.transform false k w) := by
  obtain ⟨b,_,hb⟩ := common hk
  apply (iff_zero (PrincipalPart.sub (scale (hb true f j) (amplitude false f k))
    (scale (hb false f j) ((-1:ℂ)^j * amplitude true f k)))).mpr
  simp [sign]
  ring

theorem criterion (hk : k ∈ domain) (f : Face) (a : ℂ) :
    amplitude true f k = a * amplitude false f k ↔
    ∀ j : ℕ, Regular (root f k - j) (fun w => EdgeMellin.transform true k w -
      ((-1:ℂ)^j * a) * EdgeMellin.transform false k w) := by
  obtain ⟨b,h₀,hb⟩ := common hk
  constructor
  · intro he j
    apply (iff_zero (PrincipalPart.sub (hb true f j)
      (scale (hb false f j) ((-1:ℂ)^j * a)))).mpr
    simp [sign,he]
    ring
  intro h
  have hh := (iff_zero (PrincipalPart.sub (hb true f 0)
    (scale (hb false f 0) ((-1:ℂ)^0 * a)))).mp (h 0)
  simpa [h₀] using sub_eq_zero.mp hh

end Cue.SeriesLadder

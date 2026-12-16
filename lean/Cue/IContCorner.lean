import Cue.IContIntegral
import Cue.ResidueTerms

/-! # Agreement of the cleared formula with the integrated remainder

The same Mellin jets are used on every compact set. A finite product of
ordinary Taylor denominators accounts for the entire possible polar part.
-/
noncomputable section
namespace Cue.IContCorner

open IContActual IContExpansion IContClear IContControl IContMeas InnerFactor IContSplit
open Set Filter Mellin MeasureTheory ResidueTerms
open scoped Topology ContDiff

abbrev Jets := ℕ → Z → ℂ → ℂ

def extendsJets (H : Envelope) (σ : ℝ) (k : ℂ) (g : Jets) :=
  ∀ j b, b ∈ params → Extends (fun w => InnerExpansion.coefficient H σ k w b j) (g j b)

def integrand (H : Envelope) (σ : ℝ) (k : ℂ) (g : Jets) (N : ℕ) (w : ℂ) (b : Z) :=
  IContControl.weight k w b (ac H σ k (b.1*b.2) b w -
    ∑ j ∈ Finset.range N, ((b.1*b.2:ℝ):ℂ)^j * g j b w)

def remainder (H : Envelope) (σ : ℝ) (k : ℂ) (g : Jets) (N : ℕ) (L : ℝ) (w : ℂ) :=
  ∫ b in Outer.corner L, integrand H σ k g N w b

variable {K V : Set ℂ} {H : Envelope} {σ : ℝ} {k p w : ℂ} {g : Jets}

theorem piece_inv (k p : ℂ) (m : ℕ) : Piece k p (fun w => (rise m w)⁻¹) := by
  induction m with
  | zero =>
    simp only [rise,Finset.range_zero,Finset.prod_empty,inv_one]
    exact .hol analyticAt_const
  | succ n ih =>
    have he : (fun w => (rise (n+1) w)⁻¹) =
        (fun w => (rise n w)⁻¹ * (w + n)⁻¹) := by
      funext w
      rw [rise,Finset.prod_range_succ,mul_inv,rise]
    rw [he]
    exact ih.mul (.pole (.taylor n))

theorem punctured (p : ℂ) : ∀ᶠ w in 𝓝[≠] p, IContExpansion.regular w := by
  obtain ⟨m,hm⟩ := exists_nat_gt (-p.re)
  have ht : ∀ᶠ w in 𝓝[≠] p, ∀ n ∈ Finset.range m, w + n ≠ (0:ℂ) := by
    refine (eventually_all_finset _).mpr ?_
    intro n _
    by_cases he : p+n = 0
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact fun hn => hw (add_right_cancel (hn.trans he.symm))
    exact eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_id.add continuousAt_const).eventually_ne he)
  filter_upwards [ht,eventually_nhdsWithin_of_eventually_nhds
    (Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by linarith : -(m:ℝ) < p.re)))] with w hw hw'
  change -(m:ℝ) < w.re at hw'
  intro n hn
  rcases lt_or_ge n m with h'|h'
  · exact hw n (Finset.mem_range.mpr h') hn
  have he := congrArg Complex.re hn
  simp only [Complex.add_re,Complex.natCast_re,Complex.zero_re] at he
  linarith [Nat.cast_le (α := ℝ) |>.mpr h']

theorem nonzero (m : ℕ) (hw : IContExpansion.regular w) : rise m w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => hw j

theorem uncancel (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hg : extendsJets H σ k g) (m N : ℕ) :
    ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ w : ℂ, 0 < w.re + m → IContExpansion.regular w →
      IntegrableOn (weighted H σ k m N w) (Outer.corner L) →
      IntegrableOn (integrand H σ k g N w) (Outer.corner L) ∧
      (rise m w)⁻¹ * IContIntegral.cleared H σ k m N L w = remainder H σ k g N L w := by
  filter_upwards [small (agree hH h hs k m)] with L hL
  intro w hp hw hi
  have he : (fun b => (rise m w)⁻¹ * weighted H σ k m N w b) =ᶠ[ae
      (volume.restrict (Outer.corner L))] integrand H σ k g N w := by
    filter_upwards [IContMeas.mem L] with b hb
    obtain ⟨hB,hq⟩ := hL b hb
    obtain ⟨hF,hG⟩ := hq b hB w hw
    have hj (j : ℕ) : G H σ k m j b w = rise m w * g j b w :=
      (hG j).trans (congrArg (fun z => rise m w * z)
        (IContIdentify.identify hH h hs hk hB m j (hg j b hB)
          (show w ∈ IContDomain.domain m from ⟨by linarith,hw⟩)))
    have he' : error H σ k m N w b = rise m w * (ac H σ k (b.1*b.2) b w -
        ∑ j ∈ Finset.range N, ((b.1*b.2:ℝ):ℂ)^j * g j b w) := by
      rw [error,hF,mul_sub,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [hj,mul_left_comm]
    rw [weighted,he',integrand]
    unfold IContControl.weight Outer.weighted
    have hn := nonzero m hw
    field_simp
  constructor
  · exact (hi.const_mul _).congr he
  rw [IContIntegral.cleared,← integral_const_mul,remainder]
  exact integral_congr_ae he

end Cue.IContCorner

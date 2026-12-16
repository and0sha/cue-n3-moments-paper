import Cue.StepUniform
import Cue.StepTaylor

/-! An actual Mellin residue with its canonical, parameter-dependent recurrence. -/
noncomputable section
namespace Cue.StepMode
open Filter Set StepUniform BasisRoots BasisCoordinates BasisSpan BasisModes BasisPhysical
open ResiduePhysical ResidueParameter SeriesGrowth EdgeResidue Endpoint
open scoped Topology ContDiff

variable {k : ℂ} {M : ℕ} {A : ℂ → ℕ → ℕ → ℂ}

def radial (M : ℕ) (A : ℂ → ℕ → ℕ → ℂ) (z : ℂ) :=
  JetRec.seq M (A z) z (-Cone.w₃ z)

theorem realize (h : Uniform M A) (hk : k ∈ domain) (i : Bool) :
    ∃ (c : Family) (v : Fin 6 → ℂ), Normalized c ∧ Realizes k c i v ∧
      iteratedDeriv 4 (c 4) 0 = 24 * radial M A k 4 := by
  let a (j : Fin 6) := JetRec.seq M (A k) k (exponent k j)
  have hg (j : Fin 6) : Growth (a j) := by
    obtain ⟨R,hR,ha⟩ := JetFinal.geometric M (A k) (exponent k j) hk
    exact initial hR ha
  have hz (j : Fin 6) : a j 0 = 1 := JetRec.zero _ _ _ _
  choose c hc he using fun j => (hg j).extend 1
  have hn : Normalized c :=
    ⟨hc,fun j => (he j).eq_of_nhds.trans ((SeriesGrowth.zero _ _).trans (hz j)),
      fun j => ⟨a j,hg j,he j⟩⟩
  have e (j : Fin 6) : (fun t => c j (sign i*t)) =ᶠ[𝓝 0] value (a j) (sign i) := by
    have ht : Tendsto (fun t => sign i*t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const.mul continuous_id : Continuous (fun t => sign i*t)).tendsto 0
    filter_upwards [ht.eventually (he j)] with t ht'
    simpa [value,x] using ht'
  have hi : sign i = 1 ∨ sign i = -1 := by cases i <;> simp [sign]
  have hs : sign i ≠ 0 := by rcases hi with h|h <;> rw [h] <;> norm_num
  have ht : Tendsto (fun t => 1 + sign i * t) (𝓝[>] (0:ℝ)) (𝓝[≠] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_const.add (continuous_const.mul continuous_id) :
        Continuous (fun t => 1 + sign i * t)).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact show 1 + sign i * t ≠ 1 by simpa using mul_ne_zero hs (show 0 < t from ht).ne'
  have hd := det_ne hk (table k c (sign i)) (fun j =>
    SeriesJets.limit (hg j) (hz j) (e j) (exponent k j))
  have hy : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, Solves (op k (sign i)) (table k c (sign i) j) t := by
    apply eventually_all.mpr
    intro j
    have hr : SeriesEquation.Rec (A k) (M+1) (a j) (exponent k j) :=
      JetRec.recurrence M hk (root k j) (h.start k) (h.zero k)
    filter_upwards [self_mem_nhdsWithin,
      SeriesEquation.equation (h.norm k) hr (hg j) (e j) hi] with t hp he'
    refine ⟨?_,he'⟩
    exact ((power _ hp).mul (ray hn _ _).contDiffAt).of_le
      (show (↑(6 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  have hv : ∃ v : Fin 6 → ℂ, Realizes k c i v := by
    apply span (a := op k (sign i))
    filter_upwards [OrdPoint.physical i hk.1,hd,ht.eventually (BasisLead.point hk.1),hy]
      with t hf' hd' hn' hy'
    exact ⟨hd',mul_ne_zero hn' (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs)),hf',hy'⟩
  obtain ⟨v,hv⟩ := hv
  exact ⟨c,v,hn,hv,StepTaylor.fourth (hc 4) (hg 4) (he 4)⟩

theorem residue (h : Uniform M A) (hk : k ∈ domain) (i : Bool) :
    HasResidue (EdgeMellin.transform i k) (Cone.w₃ k-4)
      (radial M A k 4 * amplitude i .radial k) := by
  obtain ⟨c,v,hn,hv,h₄⟩ := realize h hk i
  have h₃ := (BasisMoment.identified hk hn hv).2.1
  have ht := SeriesTranslate.value hk (expand hn hv) .radial 4
  have he : SeriesTranslate.entry (pack hn (sign i) v) .radial =
      fun t => c 4 (sign i*t) * v 4 := rfl
  rw [he,iteratedDeriv_mul_const_field (fun t => c 4 (sign i*t)),h₃] at ht
  have hd : iteratedDeriv 4 (fun t => c 4 (sign i*t)) 0 = 24 * radial M A k 4 := by
    cases i <;> norm_num [sign,iteratedDeriv_comp_neg,Complex.real_smul,h₄]
  rw [hd] at ht
  norm_num [EdgeFactors.root,Nat.factorial] at ht
  convert ht using 1
  ring

end Cue.StepMode

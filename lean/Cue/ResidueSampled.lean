import Cue.ResidueDirect

/-!
# Ordinary Mellin convergence and continuation from samples
-/
noncomputable section
namespace Cue.ResidueSampled

open Complex Set Filter MeasureTheory Cone Endpoint Connection Mellin
open ResidueWindow ResiduePhysical ResidueNormalized ResidueParameter
open ResidueContinuation ResidueSequence
open scoped Topology Real

variable {z w k A : ℂ} {f χ ψ : ℝ → ℂ} {i : Bool} {b : ℝ}

/-- Integrability on two vertical lines supplies a single majorant
for the intervening strip and hence holomorphy inside. -/
theorem analytic_between {a c : ℂ} (ha : MellinConvergent f a) (hc : MellinConvergent f c)
    (hl : a.re < z.re) (hu : z.re < c.re) : AnalyticAt ℂ (mellin f) z := by
  let U := {x : ℂ | a.re < x.re} ∩ {x : ℂ | x.re < c.re}
  let μ := volume.restrict (Ioi (0:ℝ))
  let F := fun w : ℂ => fun x : ℝ => (x:ℂ) ^ (w-1) • f x
  have ha' : Integrable (F a) μ := ha
  have hc' : Integrable (F c) μ := hc
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  refine Outer.analytic_integral (F := F) ho ?_ (ha'.norm.add hc'.norm) ?_ ?_ z ⟨hl,hu⟩
  · intro w
    have hm : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (w-a)) μ :=
      (measurable_ofReal.pow measurable_const).aestronglyMeasurable
    refine (hm.mul ha'.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Pi.mul_apply,F,smul_eq_mul]
    rw [← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt ht)),
      show w-a+(a-1) = w-1 by ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [F,smul_eq_mul]
    exact Differentiable.differentiableOn (fun _ =>
      (DifferentiableAt.const_cpow (by fun_prop)
        (.inl (ofReal_ne_zero.mpr (ne_of_gt ht)))).mul_const _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht' : 0 < t := ht
    simp only [Pi.add_apply,F,norm_smul,norm_cpow_eq_rpow_re_of_pos ht',sub_re,one_re]
    rcases le_total t 1 with h|h
    · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge ht' h (sub_le_sub_right hw.1.le _))
          (norm_nonneg _)) (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le h (sub_le_sub_right hw.2.le _)) (norm_nonneg _))

/-- Raw chart identities on both sides of the center. Each set
may be an accumulating sequence of real numbers. A point of
convergence to the right also suffices instead of the right samples. -/
structure Input (i : Bool) (k A : ℂ) (χ ψ : ℝ → ℂ) (b : ℝ) where
  cutoff : χ =ᶠ[𝓝 0] (fun _ => 1)
  R : ℂ → ℂ
  terms : ResidueTerms.Subtractions k b R
  z : ℂ
  lower : 0 < z.re
  upper : z.re < -2*k.re-1
  left : ∃ᶠ w in 𝓝[≠] z, w.re < z.re ∧ mellin (physical i χ k) w =
    rawModel (profiles k A ψ) k i w + R w
  right : (∃ c : ℂ, z.re < c.re ∧ MellinConvergent (physical i χ k) c) ∨
    (∃ᶠ w in 𝓝[≠] z, z.re < w.re ∧ mellin (physical i χ k) w =
    rawModel (profiles k A ψ) k i w + R w)

def candidate (h : Input i k A χ ψ b) (w : ℂ) :=
  model (profiles k A ψ) k i w + h.R w

theorem regular (h : Input i k A χ ψ b) :
    MeromorphicOn (candidate h) (ResidueAvoid.window k b) := by
  have hj : Meromorphic (fun w => Models.J i w k) := by
    cases i
    · exact (split_meromorphic k).1
    · exact (split_meromorphic k).2
  exact fun w hw => ((Strip.scaled k (profiles k A ψ)).model_meromorphic k hj w).add
    (h.terms.meromorphic w hw)

theorem radial (hk : k ∈ domain) (hb : b < (w₄ k).re) (h : Input i k A χ ψ b) :
    HasResidue (candidate h) (w₃ k) (radialValue i k) := by
  have hj (p : ℂ) (hp : ResidueTerms.Face k p) : AnalyticAt ℂ (fun w => Models.J i w k) p := by
    cases i
    · exact (Faces.regular hk.2 p hp).1
    · exact (Faces.regular hk.2 p hp).2
  have h₃ := ((Strip.scaled k (profiles k A ψ)).model_residues hk.2
    (show Profiles.Regular k (fun w => Models.J i w k) from
      ⟨hj _ (.inr (.inr rfl)),hj _ (.inr (.inl rfl)),hj _ (.inl rfl)⟩)).2.1
  have he := h₃.add (h.terms.residue hk.2 (.inr (.inl rfl))
    (ResidueAvoid.faces hk.1 hb hk.2).2.1)
  rw [radialValue,← Models.radial_eq]
  convert he using 1
  simp only [Strip.scaled,profiles,Models.radial,Models.continued]
  ring

theorem nonzero (hk : k ∈ domain) (hb : b < (w₄ k).re)
    (h : Input i k A χ ψ b) :
    ∀ᶠ w in 𝓝[≠] h.z, candidate h w ≠ 0 := by
  have hb' := (faces_mem hk.1 hb).1
  have hz := ResidueAvoid.strip hk.1 hb' h.lower h.upper
  have h₃ := (ResidueAvoid.faces hk.1 hb hk.2).2.1
  have hm := regular h
  refine (hm _ hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro he
  obtain ⟨y,hy,hn,ho⟩ := ResidueDirect.near_vertical
    (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he))
  have heq : candidate h =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [eventually_ne_nhds hn, ho] with w hw hh
    exact hh hw
  have hy' := ResidueAvoid.strip (z := y) hk.1 hb' (hy.symm ▸ h.lower) (hy.symm ▸ h.upper)
  have hzero := continue_on (ResidueAvoid.connected hk.1 hb' h.lower h.upper)
    hm (fun x _ => (Meromorphic.const 0) x) hy' heq h₃
  exact ResidueDirect.radial_nonzero hk.2 i ((congr_residue (radial hk hb h) hzero).unique
    (zero_residue analyticAt_const))

/-- Recover an open patch of complex Mellin identities, including
convergence there, from two-sided samples without a Frobenius input. -/
theorem charts (hk : k ∈ domain) (hb : b < (w₄ k).re)
    (h : Input i k A χ ψ b) :
    Nonempty (Charts (profiles k A ψ) k i χ b) := by
  have hz := ResidueAvoid.strip hk.1 (faces_mem hk.1 hb).1 h.lower h.upper
  have hs : ∀ᶠ w in 𝓝 h.z, 0 < w.re ∧ w.re < -2*k.re-1 :=
    Eventually.and ((isOpen_lt continuous_const continuous_re).mem_nhds h.lower)
      ((isOpen_lt continuous_re continuous_const).mem_nhds h.upper)
  have he : ∀ᶠ w in 𝓝[≠] h.z, mellin (physical i χ k) w =
      rawModel (profiles k A ψ) k i w + h.R w →
      HasMellin (physical i χ k) w (candidate h w) := by
    filter_upwards [nonzero hk hb h,hs.filter_mono nhdsWithin_le_nhds] with w hn hw
    intro hh
    rw [raw_eq _ _ hk.1 hw.1 hw.2] at hh
    refine ⟨?_,hh⟩
    by_contra hi
    exact hn (hh.symm.trans (integral_undef hi))
  obtain ⟨a,⟨ha,ha'⟩,hai⟩ := (h.left.and_eventually he).exists
  have hc : ∃ c : ℂ, h.z.re < c.re ∧ MellinConvergent (physical i χ k) c := by
    rcases h.right with hc | hr
    · exact hc
    obtain ⟨c,⟨hc,hc'⟩,hci⟩ := (hr.and_eventually he).exists
    exact ⟨c,hc,(hci hc').1⟩
  obtain ⟨c,hc,hci⟩ := hc
  have hm := analytic_between (hai ha').1 hci ha hc
  have ht : ∀ᶠ w in 𝓝[≠] h.z, mellin (physical i χ k) w - candidate h w = 0 := by
    refine (hm.meromorphicAt.sub (regular h _ hz)).eventually_eq_zero_or_eventually_ne_zero.resolve_right ?_
    intro hn
    obtain ⟨_,⟨_,hh⟩,hi,hn'⟩ := (h.left.and_eventually (he.and hn)).exists
    exact hn' (sub_eq_zero.mpr (hi hh).2)
  obtain ⟨y,hy,hn,ho⟩ := ResidueDirect.near_vertical
    (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp ht))
  have hy₀ : 0 < y.re := hy.symm ▸ h.lower
  have hy₁ : y.re < -2*k.re-1 := hy.symm ▸ h.upper
  refine ⟨⟨h.cutoff,h.R,h.terms,y,hy₀,hy₁,?_⟩⟩
  filter_upwards [ho,eventually_ne_nhds hn,
    (isOpen_lt continuous_const continuous_re).mem_nhds hy₀,
    (isOpen_lt continuous_re continuous_const).mem_nhds hy₁] with w hw hn' hw₀ hw₁
  change mellin (physical i χ k) w = rawModel (profiles k A ψ) k i w + h.R w
  rw [raw_eq _ _ hk.1 hw₀ hw₁]
  exact sub_eq_zero.mp (hw hn')

theorem direct_ratios (hk : k ∈ domain) (hc : Continuous ψ) (hs : ∀ x, ψ (-x) = ψ x)
    (hb : b < (w₄ k).re)
    (l : Input true k A χ ψ b) (r : Input false k A χ ψ b) :
    ∃ u v, ResidueDirect.RatiosAt k u v ∧ u = 2 * cos (π * k) ∧ v = -cot (π * k) := by
  obtain ⟨u,v,h⟩ := ResidueDirect.realize hk hc hs hb (charts hk hb l).some (charts hk hb r).some
  exact ⟨u,v,h,h.values⟩

end Cue.ResidueSampled

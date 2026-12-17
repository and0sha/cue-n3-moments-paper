import Cue.ExteriorPoles

/-! # Cancellations inherited from the ordinary Frobenius mode

At a generic parameter every physical Mellin pole is at most simple.
The three translates 0,-1,-2 of the ordinary mode can produce only
one pole. The resulting zeros of the shifted numerator will also be
used at exceptional parameters. -/
noncomputable section
namespace Cue.ExteriorTaylor
open Complex Filter Set Frobenius Endpoint ExteriorGerm ExteriorMonic
open ExteriorCircle ExteriorSpectrum ResidueWindow ResiduePhysical WeylCutoff
open Cone (w₄ w₃ w₂ Nonresonant)
open scoped Topology ContDiff

variable {k p : ℂ} {n : ℕ}

theorem compare (n : ℕ) (k z p : ℂ) : mult n k p ≤ mult n z p + 2 := by
  unfold mult
  have h := progression_bound n k p
  omega

theorem positive (hp : 0 < p.re) (n : ℕ) (k : ℂ) : mult n k p ≤ 2 := by
  have h (a : ℂ) (ha : a.re ≤ 0) : count n p a = 0 := by
    rcases hit n p a with h|⟨_,j,h⟩
    · exact h
    have he := congrArg re h
    rw [add_re,natCast_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [mult,h _ (by norm_num : (0:ℂ).re ≤ 0),h _ (by norm_num : (-1:ℂ).re ≤ 0),
    h _ (by norm_num : (-2:ℂ).re ≤ 0),zero_add,zero_add,zero_add]
  exact progression_bound n k p

theorem simple_mode {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (q p : ℂ) :
    ∃ a, HasResidue (Frobenius.continued q g) p a := by
  by_cases h : ∀ j : ℕ, p-q+j ≠ 0
  · exact ⟨_,mode_off hg h⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have he : p-q = -(j:ℂ) := eq_neg_of_add_eq_zero_left hj
  have hr := residue_nonpos hg j
  rw [← he] at hr
  obtain ⟨G,ha,hc,hu⟩ := hr
  have ht : Tendsto (fun z => z-q) (𝓝[≠] p) (𝓝[≠] (p-q)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.sub continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun e => (show z ≠ p from hz) (sub_left_inj.mp e)
  refine ⟨_,fun z => G (z-q),ha.comp (f := fun z => z-q)
    (analyticAt_id.sub analyticAt_const),hc,?_⟩
  filter_upwards [ht.eventually hu] with z hz
  simpa only [sub_sub_sub_cancel_right,Frobenius.continued] using hz

theorem simple {e : Expansion} (h : Matches k e) (p : ℂ) :
    ∃ a, HasResidue (ExteriorMellin.continued k e) p a := by
  obtain ⟨_,a⟩ := simple_mode e.h₀ 0 p
  obtain ⟨_,b⟩ := simple_mode e.h₄ (w₄ k) p
  obtain ⟨_,c⟩ := simple_mode e.h₃ (w₃ k) p
  obtain ⟨_,d⟩ := simple_mode e.h₂ (w₂ k) p
  have ht := Tail.analytic (exact_tail h (p.re-1))
    (show p ∈ region (p.re-1) from sub_one_lt p.re)
  exact ⟨_,(((a.add b).add c).add d).add (zero_residue ht)⟩

def Y (n : ℕ) (z w : ℂ) := EdgeResidue.numerator false n z w * (scalar z^(n+1))⁻¹

theorem analytic {z : ℂ} (hz : z ∈ ExteriorStrip.strip (ExteriorStrip.lower k)
    (ExteriorStrip.upper k)) (hp : p ∈ window k n) : AnalyticAt ℂ (Y n z) p := by
  obtain ⟨hb,hc,_⟩ := ExteriorStrip.contains k
  change -(4*ExteriorStrip.lower k+9)+1-n < p.re at hp
  exact (ExteriorStrip.shifted hb hc hz (w := p) (n := n) (by linarith)).1.mul analyticAt_const

theorem high {z w : ℂ} (hz : z ∈ ExteriorStrip.strip (ExteriorStrip.lower k)
    (ExteriorStrip.upper k)) (hs : scalar z ≠ 0) (hw : threshold k < w.re) (n : ℕ) :
    Y n z w = D (n+1) z w * mellin (physical false χ z) w := by
  obtain ⟨hb,hc,_⟩ := ExteriorStrip.contains k
  rw [Y,← ExteriorTransfer.finite hb hc hz hw n,scale]
  field_simp

theorem germ {z : ℂ} (hz : z ∈ ExteriorStrip.strip (ExteriorStrip.lower k)
    (ExteriorStrip.upper k)) (hs : scalar z ≠ 0) (hp : p ∈ window k n) {e : Expansion}
    (he : Matches z e) : ∀ᶠ w in 𝓝[≠] p, Y n z w = D (n+1) z w * ExteriorMellin.continued z e w := by
  let b := max (threshold k) (ExteriorMellin.edge z)
  let u : ℂ := ↑(b+1)
  have hu : b < u.re := lt_add_one _
  have ha : u ∈ window k n := show threshold k-n < u.re by
    linarith [show threshold k ≤ b from le_max_left _ _,Nat.cast_nonneg (α := ℝ) n]
  have hl : MeromorphicOn (Y n z) (window k n) :=
    fun _ hv => (analytic hz hv).meromorphicAt
  have hr : MeromorphicOn (fun w => D (n+1) z w * ExteriorMellin.continued z e w) (window k n) :=
    fun w _ => ((entire _ _).analyticAt w).meromorphicAt.mul (ExteriorMellin.meromorphic he w)
  refine continue_on (connected_region _) hl hr ha ?_ hp
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hu] with w hw
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (show max (threshold k) (ExteriorMellin.edge z) < w.re from hw)
  rw [high hz hs h₁, (ExteriorMellin.right he h₂).2]

theorem cancel {z : ℂ} (hz : z ∈ ExteriorStrip.strip (ExteriorStrip.lower k)
    (ExteriorStrip.upper k)) (h : Nonresonant z) (hp : p ∈ window k n)
    (hm : 4 ≤ mult (n+1) k p) :
    Y n z p = 0 ∧ (5 ≤ mult (n+1) k p → deriv (Y n z) p = 0) := by
  have hle := compare (n+1) k z p
  obtain ⟨_,_,_,_,he⟩ := realize h
  obtain ⟨_,G,hg,_,hu⟩ := simple he p
  have hs : scalar z ≠ 0 := mul_ne_zero (by norm_num) (EdgeFactors.c_ne_of_nonresonant h)
  have hh : ∀ᶠ w in 𝓝[≠] p, Y n z w =
      (w-p)^(mult (n+1) z p-1) * (unit (n+1) z p w * G w) := by
    filter_upwards [germ hz hs hp he,hu] with w hw hx
    rw [hw,hx,ExteriorSpectrum.factor _ z p w]
    have h₁ : (w-p)^mult (n+1) z p = (w-p)^(mult (n+1) z p-1) * (w-p) := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [h₁]
    ring
  have hc := ExteriorPrincipal.divisible (analytic hz hp)
    (show AnalyticAt ℂ (fun w => unit (n+1) z p w * G w) p from
      (ExteriorSpectrum.analytic _ _ _).mul hg) hh
  refine ⟨hc 0 (by omega),fun h₅ => ?_⟩
  simpa only [Laurent.coeff,Function.iterate_one,Function.swap,dslope_same]
    using hc 1 (by omega)

end Cue.ExteriorTaylor

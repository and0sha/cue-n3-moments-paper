import Cue.PairNextAnalytic

/-! # Dependence on the moment exponent at the moving pair zero -/

noncomputable section
namespace Cue.PairNextK
open Filter Set Metric MeasureTheory PairChart PairNextChart PairNextJac
open PairNextMoment PairNextTaylor PairNextExpansion
open scoped Topology ContDiff

variable {γ R : ℝ} {g χ : Domain → ℂ} {k : ℂ}

/-- A continuous extension of a real function from a closed disk by
radial projection. -/
theorem extend {L : ℂ → ℝ} (hR : 0 < R) (h : ContinuousOn L (closedBall (0:ℂ) R)) :
    ∃ P : ℂ → ℝ, Continuous P ∧ EqOn P L (closedBall 0 R) := by
  let f := fun x : ℂ => (R / max R ‖x‖) • x
  have hpos (x : ℂ) : 0 < max R ‖x‖ := hR.trans_le (le_max_left _ _)
  have hf : Continuous f :=
    (continuous_const.div (continuous_const.max continuous_id.norm)
      (fun x => (hpos x).ne')).smul continuous_id
  have hm (x : ℂ) : f x ∈ closedBall (0:ℂ) R := by
    rw [mem_closedBall, dist_zero_right]
    unfold f
    rw [norm_smul, Real.norm_of_nonneg (div_pos hR (hpos x)).le,div_mul_eq_mul_div,
      div_le_iff₀ (hpos x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le
  refine ⟨L ∘ f,h.comp_continuous hf hm,?_⟩
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  simp [f,max_eq_left hx,hR.ne']

/-- A positive continuous unit times the quadratic zero |z|². -/
theorem analytic_disk {L : ℂ → ℝ} {B : ℂ → ℂ} (hR : 0 < R)
    (hL : ContinuousOn L (closedBall (0:ℂ) R))
    (hpos : ∀ z ∈ closedBall (0:ℂ) R, 0 < L z)
    (hB : ContinuousOn B (closedBall (0:ℂ) R))
    (hk : -1 < k.re) :
    IntegrableOn (fun z => ((L z:ℂ)^k * B z) * PairNextJac.pow k z)
      (closedBall (0:ℂ) R) ∧
    AnalyticAt ℂ (fun s => ∫ z in closedBall (0:ℂ) R,
      ((L z:ℂ)^s * B z) * PairNextJac.pow s z) k := by
  let S := closedBall (0:ℂ) R
  have hc : IsCompact S := isCompact_closedBall _ _
  obtain ⟨P,hP,hPL⟩ := extend hR hL
  let A := fun z : ℂ => P z * ‖z‖^2
  have hA : Continuous A := hP.mul (continuous_id.norm.pow _)
  have he (s : ℂ) : EqOn (fun z => ((L z:ℂ)^s * B z) * PairNextJac.pow s z)
      (fun z => (A z:ℂ)^s * B z) S := by
    intro z hz
    simp only [A,hPL hz,Complex.ofReal_mul,PairNextJac.pow,
      Complex.mul_cpow_ofReal_nonneg (hpos z hz).le (sq_nonneg ‖z‖)]
    ring
  have hi (s : ℂ) (hs : -1 < s.re) : IntegrableOn
      (fun z => ((L z:ℂ)^s * B z) * PairNextJac.pow s z) S := by
    have hp : ContinuousOn (fun z => (L z:ℂ)^s) S :=
      (Complex.continuous_ofReal.comp_continuousOn hL).cpow_const
        (fun z hz => Complex.ofReal_mem_slitPlane.mpr (hpos z hz))
    exact (PairNextDisk.integrable hs hR).continuousOn_mul (hp.mul hB) hc
  have hn : ∀ᵐ z ∂volume.restrict S, A z ≠ 0 ∨ B z = 0 := by
    have h₀ : ∀ᵐ z : ℂ, z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae h₀, ae_restrict_mem hc.measurableSet] with z hz h
    exact Or.inl (mul_ne_zero ((hPL h).trans_ne (hpos z h).ne')
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)))
  obtain ⟨b,hb,hbk⟩ := exists_between hk
  have hb' := (hi (b:ℂ) hb).congr_fun (he (b:ℂ)) hc.measurableSet
  refine ⟨hi k hk,?_⟩
  have he' : (fun s => ∫ z in S, ((L z:ℂ)^s * B z) * PairNextJac.pow s z) =
      Haar.powerIntegral volume S A B :=
    funext fun s => setIntegral_congr_fun hc.measurableSet (he s)
  rw [he']
  exact Haar.analytic_above hc hA hn b hb' hbk

def chord (p : Domain) :=
  ‖PairScaled.root (-1) p.1.2 (1-p.2.re) - unit p.1.1‖^2

theorem chord_continuous : Continuous chord := by
  rw [continuous_iff_continuousAt]
  intro p
  have hu : ContinuousAt (fun t : Domain => unit t.1.1) p :=
    (unit_joint contDiffAt_fst.fst).continuousAt
  have hr : ContinuousAt (fun t : Domain => PairScaled.root (-1) t.1.2 (1-t.2.re)) p := by
    unfold PairScaled.root
    fun_prop
  exact (hr.sub hu).norm.pow _

theorem split (p : Domain) (k : ℂ) : W k p = (chord p : ℂ)^k * W 0 p := by
  simp only [W, PairSmooth.weight, chord, PairScaled.root, Complex.cpow_zero]
  ring

theorem tube (hγ : (1:ℂ) ≠ unit γ) :
    ∀ᶠ a in 𝓝 (γ,0), ∀ x : ℂ, ‖x‖ < 1/2 →
      ContinuousAt (W 0) (a,x) ∧ 0 < chord (a,x) := by
  let K := closedBall (0:ℂ) (1/2)
  let U := {p : Domain | ContinuousAt (W 0) p ∧ 0 < chord p}
  have hin : {(γ,(0:ℝ))} ×ˢ K ⊆ interior U := by
    rintro ⟨a,x⟩ ha
    have he : a = (γ,0) := ha.1
    subst a
    have hp : 0 < chord ((γ,0),x) := by
      simpa [chord, PairScaled.root] using
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hγ))
    apply mem_interior_iff_mem_nhds.mpr
    have h₁ := ((regular_weight hγ x 0).eventually (by simp)).mono
      (fun _ h => h.continuousAt)
    exact h₁.and (chord_continuous.continuousAt.eventually (lt_mem_nhds hp))
  obtain ⟨u,v,ho,_,h₀,hk,hU⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) isOpen_interior hin
  filter_upwards [ho.mem_nhds (h₀ (mem_singleton (γ,(0:ℝ))))] with a ha
  intro x hx
  exact show (a,x) ∈ U from interior_subset (hU (show (a,x) ∈ u ×ˢ v from ⟨ha,hk
    (by simpa [mem_closedBall] using hx.le)⟩))

def factored (g : Domain → ℂ) (a : Param) (z : ℂ) := chord (a,g (a,z))

theorem factor (g : Domain → ℂ) (a : Param) (k w : ℂ) (χ : Domain → ℂ) (z : ℂ) :
    envelope g (H k w χ) (a,z) =
      (factored g a z:ℂ)^k * envelope g (H 0 w χ) (a,z) := by
  simp only [envelope,H,split (a,g (a,z)) k,factored]
  ring

theorem smooth_coeff (hc : Chart γ g R) (hγ : (1:ℂ) ≠ unit γ) :
    ∀ᶠ a in 𝓝 (γ,0),
      ContinuousOn (factored g a) (closedBall 0 R) ∧
      (∀ z ∈ closedBall (0:ℂ) R, 0 < factored g a z) ∧
      ∀ χ : Domain → ℂ, Continuous χ → ∀ w : ℂ,
        ContinuousOn (fun z => envelope g (H 0 w χ) (a,z)) (closedBall (0:ℂ) R) := by
  filter_upwards [hc.regular,tube hγ] with a ha hb
  let b := fun z : ℂ => (a,g (a,z))
  have hc' (z) (hz : z ∈ closedBall (0:ℂ) R) : ContinuousAt b z :=
    continuousAt_const.prodMk ((ha z hz).1.continuousAt.comp
      (f := fun z : ℂ => (a,z)) (continuousAt_const.prodMk continuousAt_id))
  refine ⟨fun z hz => (chord_continuous.continuousAt.comp (hc' z hz)).continuousWithinAt,
    fun z hz => (hb _ (ha z hz).2.2.1).2,?_⟩
  intro χ hχ w z hz
  obtain ⟨hg,_,hn,_⟩ := ha z hz
  have hj : ContinuousAt (fun x : ℂ => (jac g (a,x):ℂ)) z :=
    Complex.continuous_ofReal.continuousAt.comp ((jac_regular hg).continuousAt.comp
      (f := fun z : ℂ => (a,z)) (continuousAt_const.prodMk continuousAt_id))
  have hW : ContinuousAt (fun x => W 0 (b x)) z :=
    (hb _ hn).1.comp (f := b) (hc' z hz)
  have hy : ContinuousAt (fun x => yPower w (b x).2) z :=
    (smooth_y (x := fun t : ℂ => t) (w := fun _ => w)
      contDiffAt_const contDiffAt_id hn).continuousAt.comp (f := fun x => (b x).2) (hc' z hz).snd
  exact (hj.mul (((hχ.continuousAt.comp (hc' z hz)).mul hy).mul hW)).continuousWithinAt

/-- A common neighborhood for all Mellin parameters and all exponents
in the sharp half-plane. Only continuity of the cutoff is needed for
separate holomorphy. -/
theorem analytic (hγ : (1:ℂ) ≠ unit γ) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧
      ∀ χ : Domain → ℂ, Continuous χ → (∀ p, χ p ≠ 0 → ‖p.2‖ ≤ r) →
      ∀ α ∈ closedBall γ ε, ∀ q ∈ Icc 0 ε, ∀ k : ℂ, -1 < k.re → ∀ w : ℂ,
        Integrable (kernel k w χ α q) ∧
        AnalyticAt ℂ (fun s => ∫ x, kernel s w χ α q x) k ∧
        AnalyticAt ℂ (fun s => ∫ x, kernel k s χ α q x) w := by
  obtain ⟨g,R,hc⟩ := exists_chart hγ
  obtain ⟨r,hr,hi⟩ := image_contains hc hγ hc.radius
  obtain ⟨ε,hε,hb⟩ := box ((smooth_coeff hc hγ).and (hi.and (change hc)))
  refine ⟨min r (1/2),ε,lt_min hr (by norm_num),hε,?_⟩
  intro χ hχ hs α hα q hq k hk w
  obtain ⟨⟨hL,hpos,hB⟩,hin,he⟩ := hb α hα q hq
  let S := closedBall (0:ℂ) R
  let T := slice g (α,q) '' S
  let A := fun s u z => envelope g (H s u χ) ((α,q),z) * PairNextJac.pow s z
  have hz (s u x : ℂ) (h : x ∉ T) : kernel s u χ α q x = 0 := by
    have hχ₀ : χ ((α,q),x) = 0 := by
      by_contra hx
      apply h
      exact hin (by simpa [mem_closedBall] using
        (hs ((α,q),x) hx).trans (min_le_left _ _))
    simp only [kernel,integrand,H,hχ₀,zero_mul]
  have hA (u : ℂ) : IntegrableOn (A k u) S ∧
      AnalyticAt ℂ (fun s => ∫ z in S, A s u z) k := by
    have h := analytic_disk hc.radius hL hpos (hB χ hχ u) hk
    have hEq (s : ℂ) : A s u =
        fun z => ((factored g (α,q) z:ℂ)^s * envelope g (H 0 u χ) ((α,q),z)) *
          PairNextJac.pow s z := by
      funext z
      unfold A
      rw [factor]
    simp_rw [hEq]
    exact h
  have hi' (u : ℂ) : Integrable (kernel k u χ α q) := by
    have hT : IntegrableOn (kernel k u χ α q) T :=
      (he (H k u χ) k S (Set.Subset.rfl) measurableSet_closedBall).1.mpr (hA u).1
    exact (integrableOn_iff_integrable_of_support_subset
      (show Function.support (kernel k u χ α q) ⊆ T from
        fun x h => by_contra fun hn => h (hz k u x hn))).mp hT
  have hI : (fun s => ∫ x, kernel s w χ α q x) = fun s => ∫ z in S, A s w z := by
    funext s
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hz s w)]
    exact (he (H s w χ) s S (Set.Subset.rfl) measurableSet_closedBall).2
  refine ⟨hi' w,?_,PairNextAnalytic.analytic
    (fun p h => (hs p h).trans (min_le_right _ _)) (hi' 1) w⟩
  rw [hI]
  exact (hA w).2

end Cue.PairNextK

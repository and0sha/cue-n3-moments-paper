import Cue.PairNextChart
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Exact transverse change of variables with the inverse Jacobian -/
noncomputable section
namespace Cue.PairNextJac

open Set Filter Metric PairChart PairNextChart Complex MeasureTheory
open scoped Topology ContDiff

variable {γ : ℝ} {g : Domain → ℂ}

def slice (g : Domain → ℂ) (a : Param) (z : ℂ) := g (a,z)
def jac (g : Domain → ℂ) (p : Domain) := (fderiv ℝ (slice g p.1) p.2).det

theorem det_formula (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem jac_regular {p : Domain} (hg : ContDiffAt ℝ ω g p) :
    ContDiffAt ℝ ω (jac g) p := by
  have hd : ContDiffAt ℝ ω (fun x : Domain => fderiv ℝ (slice g x.1) x.2) p := by
    have hf : ContDiffAt ℝ ω (Function.uncurry (fun x : Domain => slice g x.1)) (p,p.2) :=
      hg.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact hf.fderiv contDiffAt_snd (by simp)
  have hr (z : ℂ) : ContDiffAt ℝ ω (fun x : Domain => (fderiv ℝ (slice g x.1) x.2 z).re) p :=
    reCLM.contDiff.contDiffAt.comp p (hd.clm_apply contDiffAt_const)
  have hi (z : ℂ) : ContDiffAt ℝ ω (fun x : Domain => (fderiv ℝ (slice g x.1) x.2 z).im) p :=
    imCLM.contDiff.contDiffAt.comp p (hd.clm_apply contDiffAt_const)
  unfold jac
  simp_rw [det_formula]
  exact ((hr 1).mul (hi I)).sub ((hr I).mul (hi 1))

/-- A fixed disk in the new coordinates works for all nearby parameters.
The Jacobian of the inverse is positive there. -/
structure Chart (γ : ℝ) (g : Domain → ℂ) (R : ℝ) : Prop where
  radius : 0 < R
  start : ∀ z ∈ closedBall (0:ℂ) R, g ((γ,0),z) = z ∧ jac g ((γ,0),z) = 1
  left : ∀ᶠ p : Domain in 𝓝 ((γ,0),0), g (p.1,field (-1) p) = p.2
  regular : ∀ᶠ a in 𝓝 (γ,0), ∀ z ∈ closedBall (0:ℂ) R,
    ContDiffAt ℝ ω g (a,z) ∧ field (-1) (a,g (a,z)) = z ∧ ‖g (a,z)‖ < 1/2 ∧
    1/2 < jac g (a,z) ∧ jac g (a,z) < 2

theorem exists_chart (hγ : (1:ℂ) ≠ unit γ) :
    ∃ g R, Chart γ g R := by
  obtain ⟨g,hg,hg₀,hr,hl⟩ := PairNext.inverse (PairNextChart.analytic hγ _ _) (PairNextChart.start hγ)
  have he : slice g (γ,0) =ᶠ[𝓝 (0:ℂ)] id := by
    have ht : Tendsto (fun z : ℂ => ((γ,(0:ℝ)),z)) (𝓝 0) (𝓝 ((γ,0),0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hl] with z h
    simpa [slice,PairNextChart.start hγ] using h
  have hstart : ∀ᶠ z in 𝓝 (0:ℂ), g ((γ,0),z) = z ∧ jac g ((γ,0),z) = 1 := by
    filter_upwards [he.eventuallyEq_nhds] with z h
    refine ⟨h.self_of_nhds,?_⟩
    change (fderiv ℝ (slice g (γ,0)) z).det = 1
    rw [h.fderiv_eq, fderiv_id, det_formula]
    simp
  have hj := (jac_regular hg).continuousAt
  have hj₀ := hstart.self_of_nhds.2
  have hnear : ∀ᶠ p : Domain in 𝓝 ((γ,0),0),
      ContDiffAt ℝ ω g p ∧ field (-1) (p.1,g p) = p.2 ∧ ‖g p‖ < 1/2 ∧
      1/2 < jac g p ∧ jac g p < 2 := by
    exact (hg.eventually (by simp)).and (hr.and
      ((hg.continuousAt.norm.eventually (gt_mem_nhds (by rw [hg₀,norm_zero]; norm_num :
        ‖g ((γ,0),0)‖ < 1/2))).and
      ((hj.eventually (lt_mem_nhds (by rw [hj₀]; norm_num : 1/2 < jac g ((γ,0),0)))).and
        (hj.eventually (gt_mem_nhds (by rw [hj₀]; norm_num : jac g ((γ,0),0) < 2))))))
  rw [Filter.Eventually, nhds_prod_eq, mem_prod_iff] at hnear
  obtain ⟨U,hu,V,hv,hsub⟩ := hnear
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hv hstart)
  refine ⟨g,R,hR,fun z hz => (hb hz).2,hl,?_⟩
  filter_upwards [hu] with a ha
  exact fun z hz => hsub (show (a,z) ∈ U ×ˢ V from ⟨ha,(hb hz).1⟩)

def pow (k z : ℂ) := ((‖z‖^2:ℝ):ℂ)^k
def integrand (H : Domain → ℂ) (k : ℂ) (a : Param) (x : ℂ) :=
  H (a,x) * pow k (field (-1) (a,x))

def envelope (g H : Domain → ℂ) (p : Domain) :=
  (jac g p : ℂ) * H (p.1,g p)

theorem envelope_smooth {p : Domain} {H : Domain → ℂ} (hg : ContDiffAt ℝ ω g p)
    (hH : ContDiffAt ℝ ∞ H (p.1,g p)) : ContDiffAt ℝ ∞ (envelope g H) p :=
  (ofRealCLM.contDiff.contDiffAt.comp _ ((jac_regular hg).of_le (by simp))).mul
    (hH.comp p (contDiffAt_fst.prodMk (hg.of_le (by simp))))

variable {R : ℝ}

/-- The exact change of variables for any amplitude H. -/
theorem change (hc : Chart γ g R) :
    ∀ᶠ a in 𝓝 (γ,0), ∀ (H : Domain → ℂ) (k : ℂ), ∀ S ⊆ closedBall (0:ℂ) R, MeasurableSet S →
      let F := integrand H k a
      let B := fun z => envelope g H (a,z) * pow k z
      (IntegrableOn F (slice g a '' S) ↔ IntegrableOn B S) ∧
      (∫ z in slice g a '' S, F z) = ∫ z in S, B z := by
  filter_upwards [hc.regular] with a ha
  intro H k S hS hm F B
  have hf (z) (hz : z ∈ S) :
      HasFDerivWithinAt (slice g a) (fderiv ℝ (slice g a) z) S z :=
    (((ha z (hS hz)).1.comp z
      (show ContDiffAt ℝ ω (fun z : ℂ => (a,z)) z from
        contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn (slice g a) S := by
    intro z hz y hy he
    exact ((ha z (hS hz)).2.1).symm.trans
      ((congrArg (fun x => field (-1) (a,x)) he).trans (ha y (hS hy)).2.1)
  have he : EqOn (fun z => |(fderiv ℝ (slice g a) z).det| • F (slice g a z)) B S := by
    intro z hz
    obtain ⟨_,h,_,hj,_⟩ := ha z (hS hz)
    change |jac g (a,z)| • (H (a,g (a,z)) * pow k (field (-1) (a,g (a,z)))) = _
    rw [abs_of_pos (by linarith : 0 < jac g (a,z)), h, Complex.real_smul, ← mul_assoc]
    rfl
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hf hi,
    integral_image_eq_integral_abs_det_fderiv_smul volume hm hf hi]
  exact ⟨integrableOn_congr_fun he hm, setIntegral_congr_fun hm he⟩

/-- The chart image includes a common disk around the limiting zero.
Thus no singular mass is lost on the moving image boundary. -/
theorem image_contains (hc : Chart γ g R) (hγ : (1:ℂ) ≠ unit γ) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in 𝓝 (γ,0),
      closedBall (0:ℂ) ε ⊆ slice g a '' closedBall (0:ℂ) r := by
  have hh : ∀ᶠ p : Domain in 𝓝 ((γ,0),0), field (-1) p ∈ closedBall (0:ℂ) r :=
    (PairNextChart.analytic hγ (-1) 0).continuousAt.eventually
      (by rw [PairNextChart.start hγ]; exact closedBall_mem_nhds _ hr)
  have hx := hh.and hc.left
  rw [Filter.Eventually, nhds_prod_eq, mem_prod_iff] at hx
  obtain ⟨U,hu,V,hv,hsub⟩ := hx
  obtain ⟨ε,hε,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  refine ⟨ε,hε,?_⟩
  filter_upwards [hu] with a ha
  intro x hx
  have hz := hsub (show (a,x) ∈ U ×ˢ V from ⟨ha,hb hx⟩)
  exact ⟨field (-1) (a,x),hz.1,hz.2⟩

end Cue.PairNextJac

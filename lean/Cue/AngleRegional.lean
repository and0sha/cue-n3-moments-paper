import Cue.AnglePhysical

/-! # Transfer of the radial estimates to the actual coordinate -/
noncomputable section
namespace Cue.AngleRegional
open Complex Filter Set AngleSmooth AngleCubic AngleEntire AngleJet AnglePoles AnglePhysical
open scoped ContDiff Topology

def Local (F : Family) (s : ℝ) :=
  ∃ R, Path R ∧ ∀ᶠ t in 𝓝 s, ∀ z, F z t = normFactor * E R mass z t

def divide (F : Family) (k : ℂ) (t : ℝ) := (scale k^2)⁻¹ * F k t

variable {s r : ℝ} {k : ℂ} {F : Family}

theorem radial (hr : Safe r) : Local ray r := by
  obtain ⟨R,hR,he⟩ := localize hr
  refine ⟨R,hR,?_⟩
  filter_upwards [he] with t ht z
  rw [← path_eq hR,ht,id_eq]

theorem standard (hs : inside s) : Local main s := by
  obtain ⟨R,hR,he⟩ := sqrt_path hs
  refine ⟨R,hR,?_⟩
  filter_upwards [he] with t ht z
  rw [← path_eq hR,ht,main]

def rep (R : ℝ → ℝ) (k : ℂ) (t : ℝ) := normFactor * E R mass k t

theorem regular {R : ℝ → ℝ} (h : Path R) (k : ℂ) (n : ℕ) : Reg n (rep R) k :=
  (AngleEntire.reg h mass_nice k n).mul analyticAt_const

theorem jets {R : ℝ → ℝ} (he : ∀ᶠ t in 𝓝 s, ∀ z, F z t = rep R z t)
    (j : ℕ) : ∀ᶠ t in 𝓝 s, ∀ z, jet F j z t = jet (rep R) j z t := by
  filter_upwards [eventually_eventually_nhds.mpr he] with t ht z
  exact (show F z =ᶠ[𝓝 t] rep R z from ht.mono fun u hu => hu z).iteratedDeriv_eq j

theorem Local.smooth (h : Local F s) (k : ℂ) : ContDiffAt ℝ ∞ (F k) s := by
  obtain ⟨R,hR,he⟩ := h
  have hc : ContDiff ℝ ∞ (rep R k) := contDiff_infty.mpr fun n => (regular hR k n).cd
  exact hc.contDiffAt.congr_of_eventuallyEq (he.mono fun t ht => ht k)

theorem Local.analytic (h : Local F s) (k : ℂ) (j : ℕ) :
    AnalyticAt ℂ (fun z => jet F j z s) k := by
  obtain ⟨R,hR,he⟩ := h
  exact (((regular hR k j).good j le_rfl).par s).congr
    (Eventually.of_forall fun z => ((jets (R := R) he j).self_of_nhds z).symm)

theorem Local.joint (h : Local F s) (k : ℂ) (j : ℕ) :
    ContinuousAt (fun p : ℂ × ℝ => jet F j p.1 p.2) (k,s) := by
  obtain ⟨R,hR,he⟩ := h
  apply (((regular hR k j).good j le_rfl).joint s).congr
  filter_upwards [(continuousAt_snd (p := (k,s))).eventually (jets (R := R) he j)] with p hp
  exact (hp p.1).symm

theorem Local.vanish (h : Local F s) (hk : ¬ Nonpole k) (j : ℕ) : jet F j k s = 0 := by
  obtain ⟨R,hR,he⟩ := h
  rw [(jets (R := R) he j).self_of_nhds k]
  unfold jet rep
  rw [iteratedDeriv_const_mul_field,
    show iteratedDeriv j (E R mass k) s = 0 from jet_zero hR mass_nice hk j s,mul_zero]

theorem formula (F : Family) (k : ℂ) (j : ℕ) (s : ℝ) :
    jet (divide F) j k s = (scale k^2)⁻¹ * jet F j k s := iteratedDeriv_const_mul_field _ _

theorem Local.mero (h : Local F s) (j : ℕ) :
    Meromorphic (fun z => jet (divide F) j z s) := by
  simp only [formula]
  intro z
  exact (((AngleEntire.analytic z).pow 2).meromorphicAt.inv).mul (h.analytic z j).meromorphicAt

theorem Local.ordinary (h : Local F s) (hk : Nonpole k) (j : ℕ) :
    AnalyticAt ℂ (fun z => jet (divide F) j z s) k := by
  simp only [formula]
  exact (((AngleEntire.analytic k).pow 2).inv (pow_ne_zero _ ((iff_scale k).mp hk))).mul
    (h.analytic k j)

theorem Local.simple (h : Local F s) (k : ℂ) (j : ℕ) :
    ∃ c, Endpoint.HasResidue (fun z => jet (divide F) j z s) k c := by
  obtain ⟨R,hR,he⟩ := h
  obtain ⟨c,B,hb,hc,hu⟩ := AnglePoles.simple hR mass_nice k s j
  refine ⟨normFactor*c,fun z => normFactor*B z,
    analyticAt_const.mul hb,by simp only [hc],?_⟩
  filter_upwards [hu] with z hz
  rw [hz,formula,(jets (R := R) he j).self_of_nhds z,AnglePoles.jet_formula]
  unfold jet rep
  rw [iteratedDeriv_const_mul_field]
  ring

theorem main_original (hs : inside s) (hk : -1 < k.re) :
    main k =ᶠ[𝓝 s] fun t => scale k^2 * Physical.original k t := by
  filter_upwards [AnglePhysical.opened.mem_nhds hs] with t ht
  rw [← original (safe ht) hk,actual,mul_inv_cancel_left₀ (pow_ne_zero _ (nz hk))]

theorem ordinary (hs : inside s) (hk : -1 < k.re) :
    actual k =ᶠ[𝓝 s] Physical.original k := by
  filter_upwards [AnglePhysical.opened.mem_nhds hs] with t ht using original (safe ht) hk

theorem smooth (hs : inside s) (hk : -1 < k.re) : ContDiffAt ℝ ∞ (Physical.original k) s :=
  (contDiffAt_const.mul ((standard hs).smooth k)).congr_of_eventuallyEq
    (show Physical.original k =ᶠ[𝓝 s] divide main k from (ordinary hs hk).symm)

theorem analytic (hs : inside s) (hk : -1 < k.re) (j : ℕ) :
    AnalyticAt ℂ (fun z => iteratedDeriv j (Physical.original z) s) k := by
  apply ((standard hs).ordinary (AnglePoles.right hk) j).congr
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hk] with z hz
  exact (ordinary hs hz).iteratedDeriv_eq j

end Cue.AngleRegional

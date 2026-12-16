import Cue.WallPhysical

/-! # Mellin decomposition in an arbitrarily small radial neighborhood
The regular angular sector has only ordinary Taylor poles. Removing
the radial cutoff away from the wall changes the transform by an
entire function, even for negative real parts of the exponent. -/
noncomputable section
namespace Cue.WallResidual
open WallCut WallSmooth WallPhysical ResiduePhysical ResidueWindow
open MeasureTheory Filter Set Torus Physical Complex WeylAE Asymptotics
open ZeroLocus hiding B D weight
open scoped Topology ContDiff

variable {δ r h : ℝ} {k w : ℂ} {i : Bool}

def cut (r t : ℝ) : ℂ := Real.smoothTransition (2-t/r)
def side (i : Bool) (t : ℝ) := 1 + sign i*t
def outside (r : ℝ) (i : Bool) (k : ℂ) (t : ℝ) :=
  physical i WeylCutoff.χ k t - cut r t * physical i WeylCutoff.χ k t
def ordinary (δ r h : ℝ) (i : Bool) (k : ℂ) (t : ℝ) :=
  cut r t * WeylCutoff.χ t * smoothPart δ h k (side i t)
def sector (r : ℝ) (i : Bool) (f : Angles → ℝ) (k : ℂ) (t : ℝ) :=
  cut r t * WeylCutoff.χ t * moment f k (side i t)
def singular (r h : ℝ) (i : Bool) (k : ℂ) (t : ℝ) :=
  sector r i (triple h) k t + 3 * sector r i (pair h) k t
def error (δ r h : ℝ) (i : Bool) (k w : ℂ) :=
  Endpoint.ac (ordinary δ r h i k) w + mellin (outside r i k) w

theorem smooth_cut (r : ℝ) : ContDiff ℝ ∞ (cut r) :=
  ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.div_const r)))

theorem near (hr : 0 < r) : cut r =ᶠ[𝓝 0] (fun _ => 1) := by
  filter_upwards [gt_mem_nhds hr] with t ht
  simp [cut,Real.smoothTransition.one_of_one_le
    (show 1 ≤ 2-t/r by linarith [(div_lt_one hr).mpr ht])]

theorem away (hr : 0 < r) {t : ℝ} (ht : 2*r ≤ t) : cut r t = 0 := by
  simp [cut,Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((le_div_iff₀ hr).mpr ht))]

theorem smooth_ordinary (δ r h : ℝ) (i : Bool) (k : ℂ) :
    ContDiff ℝ ∞ (ordinary δ r h i k) :=
  ((smooth_cut r).mul WeylCutoff.smooth).mul ((smooth δ h k).comp
    (contDiff_const.add (contDiff_const.mul contDiff_id)))

theorem outer (hr : 0 < r) (hk : -1 < k.re) (i : Bool) (b : ℝ) :
    Tail b (outside r i k) := by
  refine ⟨?_,?_,?_⟩
  · have hi := WeylCutoff.absolute i hk
    have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖cut r t‖ ≤ 1 := by
      filter_upwards with t
      rw [cut, Complex.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    apply IntegrableOn.locallyIntegrableOn
    exact hi.sub (hi.bdd_mul (smooth_cut r).continuous.aestronglyMeasurable hb)
  · filter_upwards [eventually_ge_atTop ((1:ℝ)/2)] with t ht
    simp [outside,physical,Strip.physical,WeylCutoff.away ht]
  · apply IsBigO.of_bound 0
    filter_upwards [(near hr).filter_mono nhdsWithin_le_nhds] with t ht
    simp [outside,ht]

/-- One choice of the regularized smooth base works for both signs
and all parameters, and for arbitrarily small radial cutoffs. -/
def Valid (δ r h : ℝ) := 0 < r ∧ 2*r ≤ 1/2 ∧
  ∀ i : Bool, ∀ t ∈ Ioo (0:ℝ) (2*r), ∀ k : ℂ,
    moment (regular h) k (side i t) = smoothPart δ h k (side i t)

theorem valid (hh : 0 < h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in 𝓝[>] 0, Valid δ r h := by
  obtain ⟨δ,hδ,he⟩ := germ hh
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<(1-l)/2 by linarith)),mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<(u-1)/2 by linarith))] with r hr hr₁ hr₂ hr₃
  refine ⟨hr,by linarith,?_⟩
  rintro i t ⟨ht,ht'⟩ k
  apply hs (show side i t ∈ Ioo l u from ?_)
  cases i <;> norm_num [side,sign] <;> constructor <;> linarith

theorem split (hv : Valid δ r h) (hk : -1 < k.re) (i : Bool) :
    physical i WeylCutoff.χ k =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun t => singular r h i k t +
        (Frobenius.mode 0 (ordinary δ r h i k) t + outside r i k t) := by
  filter_upwards [ae_assemble i h hk,ae_restrict_mem measurableSet_Ioi] with t hq ht
  have ht₀ : 0 < t := ht
  by_cases hc : 2*r ≤ t
  · simp only [singular,sector,away hv.1 hc,zero_mul,mul_zero,add_zero,zero_add,
      Frobenius.mode,outside,sub_zero]
    by_cases hmem : t ∈ Ioc (0:ℝ) 1
    · simp [indicator_of_mem hmem,ordinary,away hv.1 hc]
    · simp [indicator_of_notMem hmem]
  have ht₁ : t ≤ 1 := by linarith [hv.2.1]
  have he := hv.2.2 i t ⟨ht₀,lt_of_not_ge hc⟩ k
  unfold side at he
  simp only [singular,sector,Frobenius.mode,ordinary,outside,indicator_of_mem
    (show t ∈ Ioc (0:ℝ) 1 from ⟨ht₀,ht₁⟩),neg_zero,cpow_zero,one_mul,← he,side,hq]
  ring

theorem local_error (hr : 0 < r) (hk : -1 < k.re) (δ h : ℝ) (i : Bool)
    (b : ℝ) (p : ℂ) (hp : p ∈ ResidueAvoid.window k b) :
    ResidueOuter.Local k p (error δ r h i k) := by
  apply ResidueOuter.Local.term
  refine ResidueTerms.Piece.add ?_ (.mellin (outer hr hk i b) hp)
  convert ResidueTerms.Piece.endpoint (k := k) (p := p) (.taylor 0) (smooth_ordinary δ r h i k) using 1
  simp

theorem integral_error (hr : 0 < r) (hk : -1 < k.re) (hw : 0 < w.re)
    (δ h : ℝ) (i : Bool) :
    HasMellin (fun t => Frobenius.mode 0 (ordinary δ r h i k) t + outside r i k t)
      w (error δ r h i k w) := by
  have ha := Frobenius.mode_mellin (smooth_ordinary δ r h i k) (p := 0) (w := w) (by simpa)
  have hb := (outer hr hk i 0).converges (show w ∈ region 0 from hw)
  have hc := hasMellin_add ha.1 hb
  simpa only [ha.2,Frobenius.continued,sub_zero] using hc

theorem assemble (hv : Valid δ r h) (hk : -1 < k.re) (hw : 0 < w.re)
    {T P : ℂ} (ht : HasMellin (sector r i (triple h) k) w T)
    (hp : HasMellin (sector r i (pair h) k) w P) :
    HasMellin (physical i WeylCutoff.χ k) w (T + 3*P + error δ r h i k w) := by
  have hp' := hasMellin_const_smul hp.1 (3:ℂ)
  have ht' := hasMellin_add ht.1 hp'.1
  have he := integral_error hv.1 hk hw δ h i
  have ha := hasMellin_add ht'.1 he.1
  rw [ht'.2,hp'.2,hp.2,ht.2,he.2,smul_eq_mul] at ha
  have hg : (fun t : ℝ => (t:ℂ)^(w-1) • physical i WeylCutoff.χ k t)
      =ᵐ[volume.restrict (Ioi (0:ℝ))] fun t : ℝ =>
        (t:ℂ)^(w-1) • (singular r h i k t +
          (Frobenius.mode 0 (ordinary δ r h i k) t + outside r i k t)) :=
    (split hv hk i).mono fun t hh => congrArg ((t:ℂ)^(w-1) • ·) hh
  exact ⟨ha.1.congr hg.symm,(integral_congr_ae hg).trans ha.2⟩

end Cue.WallResidual

import Cue.WallCut

/-! # The regular chart of the angular integral
A positive smooth replacement for the power base agrees on the entire
support of the regular chart for radii in one neighborhood of the wall.
All real derivatives may then be passed through the angular integral. -/
noncomputable section
namespace Cue.WallSmooth
open WallCut MeasureTheory Filter Set Torus Physical Complex WeylAE
open ZeroLocus hiding B D weight
open scoped Topology ContDiff

def normFactor : ℂ := (6 * (2 * (Real.pi : ℂ))^3)⁻¹

def weight (k : ℂ) (s : ℝ) (a : Angles) := (B s a:ℂ)^k * D a
def moment (f : Angles → ℝ) (k : ℂ) (s : ℝ) :=
  normFactor * ∫ a in cube, weight k s a * (f a:ℂ)

def radius (s : ℝ) := Real.sqrt (s + (1-s) * Real.smoothTransition (1-2*s))

theorem radius_sq_pos (s : ℝ) : 0 < s + (1-s) * Real.smoothTransition (1-2*s) := by
  by_cases hs : s ≤ 0
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 1-2*s by linarith)]; linarith
  by_cases ht : 1/2 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (show 1-2*s ≤ 0 by linarith)]; linarith
  exact add_pos_of_pos_of_nonneg (lt_of_not_ge hs)
    (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

theorem smooth_radius : ContDiff ℝ ∞ radius := by
  unfold radius
  exact (contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))).sqrt
    (fun x => (radius_sq_pos x).ne')

theorem radius_eq {s : ℝ} (hs : 1/2 ≤ s) : radius s = Real.sqrt s := by
  simp [radius,Real.smoothTransition.zero_of_nonpos (show 1-2*s ≤ 0 by linarith)]

def base (p : Point) := ‖deriv (cubic p.2) (radius p.1:ℂ)‖^2

theorem base_eq {s : ℝ} (hs : 1/2 ≤ s) (a : Angles) : base (s,a) = B s a := by
  simp only [base,B,radius_eq hs,deriv_norm]

private theorem sq_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (hd : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x => ‖f x‖^2) := by
  simp only [Complex.sq_norm,normSq_apply]
  have hr := reCLM.contDiff.comp hd
  have hi := imCLM.contDiff.comp hd
  exact (hr.mul hr).add (hi.mul hi)

theorem smooth_base : ContDiff ℝ ∞ base := by
  unfold base
  apply sq_smooth
  simp_rw [fun a z => (cubic_deriv a z).deriv]
  have h : ContDiff ℝ ∞ (fun p : Point => ((radius p.1):ℂ)) :=
    ofRealCLM.contDiff.comp (smooth_radius.comp contDiff_fst)
  have hm : ContDiff ℝ ∞ (fun p : Point => ((0:ℝ),p.2)) := contDiff_const.prodMk contDiff_snd
  exact ((contDiff_const.mul (h.pow 2)).sub ((contDiff_const.mul h).mul
    (smooth_e₁.comp hm))).add (smooth_e₂.comp hm)

theorem smooth_D : ContDiff ℝ ∞ D :=
  ofRealCLM.contDiff.comp (sq_smooth (smooth_Δ.comp (contDiff_const.prodMk contDiff_id)))

variable {h δ : ℝ}

theorem gap (hh : 0 < h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℝ in 𝓝 1, ∀ a ∈ cube, regular h a ≠ 0 → δ ≤ base (s,a) := by
  let K := cube ∩ tsupport (regular h)
  have hc : IsCompact K := cube_compact.inter_right (isClosed_tsupport _)
  have hp (a : Angles) (ha : a ∈ K) : 0 < base (1,a) := by
    simp only [base,radius_eq (show (1:ℝ)/2 ≤ 1 by norm_num),Real.sqrt_one,ofReal_one]
    apply pow_pos
    apply norm_pos_iff.mpr
    exact fun hn => (notMem_tsupport_iff_eventuallyEq.mpr (vanish hh hn)) ha.2
  obtain ⟨r,hr,hb⟩ := hc.exists_forall_le'
    (smooth_base.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hp
  obtain ⟨u,v,hu,_,h₁,h₂,he⟩ := generalized_tube_lemma (isCompact_singleton (x := (1:ℝ))) hc
    (isOpen_lt (continuous_const (y := r/2)) smooth_base.continuous)
    (by rintro ⟨s,a⟩ ⟨hs,ha⟩
        obtain rfl : s = 1 := hs
        exact (half_lt_self hr).trans_le (hb a ha))
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [hu.mem_nhds (h₁ (mem_singleton 1))] with s hs
  intro a ha hn
  exact le_of_lt (he (show (s,a) ∈ u ×ˢ v from ⟨hs,h₂ ⟨ha,subset_closure hn⟩⟩))

def posBase (δ : ℝ) (p : Point) := base p + Real.smoothTransition (1-base p/δ)
def clean (δ h : ℝ) (k : ℂ) (p : Point) :=
  Complex.exp ((Real.log (posBase δ p):ℂ)*k) * D p.2 * regular h p.2

def smoothPart (δ h : ℝ) (k : ℂ) (s : ℝ) := normFactor * integrate (clean δ h k) s

theorem positive (δ : ℝ) (p : Point) : 0 < posBase δ p := by
  have hn : 0 ≤ base p := sq_nonneg _
  rcases hn.eq_or_lt with he|hp
  · simp [posBase,← he]
  exact add_pos_of_pos_of_nonneg hp (Real.smoothTransition.nonneg _)

theorem smooth_clean (δ h : ℝ) (k : ℂ) : ContDiff ℝ ∞ (clean δ h k) := by
  have hp : ContDiff ℝ ∞ (posBase δ) :=
    smooth_base.add (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (smooth_base.div_const δ)))
  exact ((Complex.contDiff_exp.comp ((ofRealCLM.contDiff.comp
    (hp.log (fun p => (positive δ p).ne'))).mul contDiff_const)).mul
      (smooth_D.comp contDiff_snd)).mul (ofRealCLM.contDiff.comp
        ((smooth_regular h).comp contDiff_snd))

theorem smooth (δ h : ℝ) (k : ℂ) : ContDiff ℝ ∞ (smoothPart δ h k) := by
  refine contDiff_const.mul (contDiff_infty.mpr ?_)
  intro n
  exact contDiff_integral cube_compact (contDiff_infty.mp (smooth_clean δ h k) n)

theorem germ (hh : 0 < h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℝ in 𝓝 1, ∀ k : ℂ,
      moment (regular h) k s = smoothPart δ h k s := by
  obtain ⟨δ,hδ,hb⟩ := gap hh
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hb,le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)] with s hs hs'
  intro k
  unfold moment smoothPart integrate
  congr 1
  apply setIntegral_congr_fun cube_compact.measurableSet
  intro a ha
  by_cases hx : regular h a = 0
  · simp [clean,hx]
  have hn := hs a ha hx
  have he : posBase δ (s,a) = base (s,a) := by
    rw [posBase,Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((one_le_div hδ).mpr hn)),add_zero]
  simp only [clean,he,weight,← base_eq hs',cpow_def_of_ne_zero (ofReal_ne_zero.mpr (hδ.trans_le hn).ne'),
    ← ofReal_log (hδ.trans_le hn).le]

theorem regular_smooth (hh : 0 < h) (k : ℂ) :
    ContDiffAt ℝ ∞ (moment (regular h) k) 1 := by
  obtain ⟨δ,_,he⟩ := germ hh
  exact (smooth δ h k).contDiffAt.congr_of_eventuallyEq (he.mono fun _ h => h k)

end Cue.WallSmooth

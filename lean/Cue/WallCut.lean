import Cue.WeylCutoff
import Cue.PairNextK

/-! # A smooth partition on the entire angular cube at the unit wall
The two nested angular cutoffs separate the pair supports from the
remaining eigenangle. All functions are periodic in every angle. -/
noncomputable section
namespace Cue.WallCut
open Complex Filter Set MeasureTheory ZeroLocus Torus Physical PairChart
open scoped Topology ContDiff

def chord (t : ℝ) := ‖1 - unit t‖^2
def bump (h t : ℝ) := Real.smoothTransition (2 - chord t / h)
def ψ (h t : ℝ) := (bump h t : ℂ)

def rot (a : Angles) : Angles := (a.2.1,a.2.2,a.1)
def triple (h : ℝ) (a : Angles) :=
  bump h a.1 * bump h a.2.1 * bump h a.2.2
def pair (h : ℝ) (a : Angles) :=
  bump (h/2) a.1 * bump (h/2) a.2.1 * (1-bump h a.2.2)
def regular (h : ℝ) (a : Angles) :=
  1 - (triple h a + pair h a + pair h (rot a) + pair h (rot (rot a)))

variable {h t : ℝ} {a : Angles}

theorem rotation (a : Angles) : rot (rot (rot a)) = a := rfl
theorem triple_rot (h : ℝ) (a : Angles) : triple h (rot a) = triple h a := by
  simp only [triple,rot]
  ring
theorem regular_rot (h : ℝ) (a : Angles) : regular h (rot a) = regular h a := by
  rw [regular,regular,rotation,triple_rot]
  ring

theorem partition (h : ℝ) (a : Angles) :
    triple h a + pair h a + pair h (rot a) + pair h (rot (rot a)) + regular h a = 1 := by
  unfold regular; ring

theorem smooth_unit : ContDiff ℝ ∞ unit :=
  Complex.contDiff_exp.comp (contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const))

theorem smooth_chord : ContDiff ℝ ∞ chord := by
  unfold chord
  simp only [Complex.sq_norm,normSq_apply]
  have hc := (contDiff_const (c := (1:ℂ))).sub smooth_unit
  have hr := reCLM.contDiff.comp hc
  have hi := imCLM.contDiff.comp hc
  exact (hr.mul hr).add (hi.mul hi)

theorem smooth_bump (h : ℝ) : ContDiff ℝ ∞ (bump h) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (smooth_chord.div_const _))

theorem smooth_ψ (h : ℝ) : ContDiff ℝ ∞ (ψ h) :=
  ofRealCLM.contDiff.comp (smooth_bump h)

theorem even (h t : ℝ) : ψ h (-t) = ψ h t := by
  have he : unit (-t) = starRingEnd ℂ (unit t) := by
    simp [unit_exp, ← Complex.exp_conj]
  rw [ψ,ψ,bump,bump,chord,chord,he,← map_one (starRingEnd ℂ),← map_sub,norm_conj]
  simp

theorem smooth_rot : ContDiff ℝ ∞ rot :=
  contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk contDiff_fst)

theorem smooth_triple (h : ℝ) : ContDiff ℝ ∞ (triple h) :=
  (((smooth_bump h).comp contDiff_fst).mul ((smooth_bump h).comp contDiff_snd.fst)).mul
    ((smooth_bump h).comp contDiff_snd.snd)

theorem smooth_pair (h : ℝ) : ContDiff ℝ ∞ (pair h) :=
  (((smooth_bump _).comp contDiff_fst).mul ((smooth_bump _).comp contDiff_snd.fst)).mul
    (contDiff_const.sub ((smooth_bump _).comp contDiff_snd.snd))

theorem smooth_regular (h : ℝ) : ContDiff ℝ ∞ (regular h) :=
  contDiff_const.sub ((((smooth_triple h).add (smooth_pair h)).add
    ((smooth_pair h).comp smooth_rot)).add ((smooth_pair h).comp (smooth_rot.comp smooth_rot)))

theorem one (hh : 0 < h) (ht : chord t ≤ h) : bump h t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith [(div_le_one hh).mpr ht]

theorem zero (hh : 0 < h) (ht : 2*h ≤ chord t) : bump h t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr ((le_div_iff₀ hh).mpr ht)

theorem triple_support (hh : 0 < h) (ha : triple h a ≠ 0) :
    chord a.1 < 2*h ∧ chord a.2.1 < 2*h ∧ chord a.2.2 < 2*h := by
  unfold triple at ha
  refine ⟨?_,?_,?_⟩ <;> by_contra! hx <;> simp [zero hh hx] at ha

theorem pair_support (hh : 0 < h) (ha : pair h a ≠ 0) :
    chord a.1 < h ∧ chord a.2.1 < h ∧ h < chord a.2.2 := by
  unfold pair at ha
  have he {x : ℝ} (hx : h ≤ chord x) : bump (h/2) x = 0 :=
    zero (half_pos hh) (by linarith)
  refine ⟨?_,?_,?_⟩ <;> by_contra! hx
  · simp [he hx] at ha
  · simp [he hx] at ha
  · simp [one hh hx] at ha

theorem cover (hh : 0 < h) (hx : chord a.1 ≤ h/2) (hy : chord a.2.1 ≤ h/2) :
    regular h a = 0 := by
  simp [regular,triple,pair,rot,one hh (show chord a.1 ≤ h by linarith),
    one hh (show chord a.2.1 ≤ h by linarith),one (half_pos hh) hx,one (half_pos hh) hy]

theorem pair_face (hh : 0 < h) (γ : ℝ) :
    (pair h (angles 0 0 γ) : ℂ) = 1 - ψ h γ := by
  have h₀ : chord 0 = 0 := by simp [chord, unit_exp]
  have hx := one (half_pos hh) (show chord 0 ≤ h/2 by linarith)
  simp [ψ,pair,angles,hx]

/-- Complete zero locus at radius one. -/
theorem roots (a : Angles) :
    deriv (cubic a) 1 = 0 ↔
      (1 = unit a.1 ∧ 1 = unit a.2.1) ∨
      (1 = unit a.2.1 ∧ 1 = unit a.2.2) ∨
      (1 = unit a.2.2 ∧ 1 = unit a.1) := by
  have he : deriv (cubic a) 1 =
      (1-unit a.1)*(1-unit a.2.1) + (1-unit a.2.1)*(1-unit a.2.2) +
      (1-unit a.2.2)*(1-unit a.1) := by
    rw [(cubic_deriv _ _).deriv]
    simp only [e₁,e₂,x₁,x₂,x₃,unit]
    ring
  rw [he]
  constructor
  · intro hh
    by_cases ha : 1 = unit a.1
    · rw [← ha] at hh
      simp only [sub_self,zero_mul,mul_zero,zero_add,add_zero,mul_eq_zero,sub_eq_zero] at hh
      exact hh.elim (fun h => .inl ⟨ha,h⟩) (fun h => .inr (.inr ⟨h,ha⟩))
    by_cases hb : 1 = unit a.2.1
    · rw [← hb] at hh
      simp only [sub_self,zero_mul,mul_zero,zero_add,add_zero,mul_eq_zero,sub_eq_zero] at hh
      exact .inr (.inl ⟨hb,hh.resolve_right ha⟩)
    by_cases hc : 1 = unit a.2.2
    · rw [← hc] at hh
      simp only [sub_self,zero_mul,mul_zero,add_zero,mul_eq_zero,sub_eq_zero] at hh
      exact False.elim (hh.elim ha hb)
    have hs : (1-unit a.1)⁻¹ + (1-unit a.2.1)⁻¹ + (1-unit a.2.2)⁻¹ = 0 := by
      field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,sub_ne_zero.mpr hc]
      linear_combination hh
    have hh' := congrArg Complex.re hs
    rw [add_re,add_re,inv_re_eq ha,inv_re_eq hb,inv_re_eq hc,zero_re] at hh'
    norm_num at hh'
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩) <;> simp [← ha,← hb]

theorem vanish (hh : 0 < h) (ha : deriv (cubic a) 1 = 0) :
    regular h =ᶠ[𝓝 a] 0 := by
  have hn {f : Angles → ℝ} (hf : Continuous f) (he : 1 = unit (f a)) :
      ∀ᶠ b in 𝓝 a, chord (f b) ≤ h/2 := by
    have hz : chord (f a) = 0 := by simp [chord,← he]
    exact (smooth_chord.continuous.comp hf).continuousAt.eventually
      (ge_mem_nhds (show chord (f a) < h/2 by linarith))
  obtain h | h | h := (roots a).mp ha
  · filter_upwards [hn continuous_fst h.1,hn continuous_snd.fst h.2] with b hb hc using cover hh hb hc
  · filter_upwards [hn continuous_snd.fst h.1,hn continuous_snd.snd h.2] with b hb hc
    exact (regular_rot _ _).symm.trans (cover (a := rot b) hh hb hc)
  · filter_upwards [hn continuous_snd.snd h.1,hn continuous_fst h.2] with b hb hc
    rw [← regular_rot,← regular_rot]
    exact cover (a := rot (rot b)) hh hb hc

end Cue.WallCut

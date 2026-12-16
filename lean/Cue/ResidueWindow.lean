import Cue.Models

/-!
# Comparing Mellin germs after finite subtraction

The identity argument takes place on a half-plane containing the three
points. A physical error of sufficiently high finite order is harmless
there, independently of any continuation away from that half-plane.
-/
noncomputable section
namespace Cue.ResidueWindow

open Complex Asymptotics Filter MeasureTheory Set Cone Frobenius Endpoint Connection
open scoped Topology

variable {b : ℝ} {p z k : ℂ} {f : ℝ → ℂ} {F G : ℂ → ℂ}

def region (b : ℝ) := {w : ℂ | b < w.re}

theorem open_region (b : ℝ) : IsOpen (region b) :=
  isOpen_lt continuous_const continuous_re

theorem connected_region (b : ℝ) : IsPreconnected (region b) :=
  (convex_halfSpace_gt reLm.isLinear b).isPreconnected

theorem continue_on {U : Set ℂ} (hu : IsPreconnected U) (hF : MeromorphicOn F U)
    (hG : MeromorphicOn G U) (hz : z ∈ U) (he : F =ᶠ[𝓝 z] G) (hp : p ∈ U) :
    F =ᶠ[𝓝[≠] p] G := by
  let D := fun w => F w - G w
  let V := {a : ℂ | ∀ᶠ w in 𝓝[≠] a, D w = 0}
  let W := {a : ℂ | ∀ᶠ w in 𝓝[≠] a, D w ≠ 0}
  have hd : Disjoint V W := by
    refine disjoint_left.mpr fun a (ha : ∀ᶠ w in 𝓝[≠] a, D w = 0)
      (ha' : ∀ᶠ w in 𝓝[≠] a, D w ≠ 0) => ?_
    obtain ⟨w,hw,hw'⟩ := (ha.and ha').exists
    exact hw' hw
  have hU : U ⊆ V ∪ W :=
    fun a ha => ((hF a ha).sub (hG a ha)).eventually_eq_zero_or_eventually_ne_zero
  have h₀ : z ∈ V := (he.mono fun _ h => sub_eq_zero.mpr h).filter_mono nhdsWithin_le_nhds
  have h : p ∈ V :=
    hu.subset_left_of_subset_union isOpen_setOf_eventually_nhdsWithin
      isOpen_setOf_eventually_nhdsWithin hd hU ⟨z,hz,h₀⟩ hp
  exact Filter.Eventually.mono h fun _ hw => sub_eq_zero.mp hw

/-- Finite real-side estimates. No transform occurs in the conditions. -/
structure Tail (b : ℝ) (f : ℝ → ℂ) : Prop where
  locally : LocallyIntegrableOn f (Ioi 0)
  compact : ∀ᶠ t in atTop, f t = 0
  decay : f =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b))

theorem Tail.top (h : Tail b f) (a : ℝ) : f =O[atTop] (fun x : ℝ => x ^ (-a)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [h.compact] with x hx
  simp [hx]

theorem Tail.converges (h : Tail b f) (hz : z ∈ region b) : MellinConvergent f z :=
  mellinConvergent_of_isBigO_rpow h.locally (h.top (z.re+1)) (by linarith) h.decay hz

theorem Tail.analytic (h : Tail b f) (hz : z ∈ region b) : AnalyticAt ℂ (mellin f) z := by
  have hd : DifferentiableOn ℂ (mellin f) (region b) := fun w hw =>
    (mellin_differentiableAt_of_isBigO_rpow h.locally (h.top (w.re+1))
      (by linarith) h.decay hw).differentiableWithinAt
  exact hd.analyticAt ((open_region b).mem_nhds hz)

theorem faces_mem (hk : -1 < k.re) (hb : b < (w₄ k).re) :
    b < 0 ∧ w₄ k ∈ region b ∧ w₃ k ∈ region b ∧ w₂ k ∈ region b := by
  norm_num [region,w₄,w₃,w₂] at *
  exact ⟨by linarith, hb, by linarith, by linarith⟩

/-- The value -8 works on the whole common k-strip. -/
theorem eight (hk : k.re < -1/2) : -8 < (w₄ k).re := by
  norm_num [w₄]
  linarith

/-- A finite Frobenius jet may be encoded by polynomials in the four
slots. No exact representation by a convergent Frobenius series is needed. -/
def finite (b : ℝ) (f : ℝ → ℂ) (k : ℂ) (e : Expansion) :=
  Tail b (fun t => f t - e.physical k t)

def transform (e : Expansion) (f : ℝ → ℂ) (k w : ℂ) :=
  e.transform k w + mellin (fun t => f t - e.physical k t) w

variable {e : Expansion}

theorem original (h : finite b f k e) (hk : -1 < k.re) (hb : b < (w₄ k).re)
    (hz : 0 < z.re) : HasMellin f z (transform e f k z) := by
  obtain ⟨hf,he⟩ := e.original hk hz
  have h' := Tail.converges h (show z ∈ region b from lt_trans (faces_mem hk hb).1 hz)
  have hm := hasMellin_add hf h'
  rw [show (fun t => e.physical k t + (f t - e.physical k t)) = f by
    funext; ring, he] at hm
  exact hm

theorem meromorphic (h : finite b f k e) : MeromorphicOn (transform e f k) (region b) :=
  fun w hw => (e.meromorphic k w).add (Tail.analytic h hw).meromorphicAt

theorem residues (h : finite b f k e) (hk : -1 < k.re) (hb : b < (w₄ k).re)
    (hn : Nonresonant k) :
    HasResidue (transform e f k) (w₄ k) (e.F₄ 0) ∧
    HasResidue (transform e f k) (w₃ k) (e.F₃ 0) ∧
    HasResidue (transform e f k) (w₂ k) (e.F₂ 0) := by
  obtain ⟨_,p₄,p₃,p₂⟩ := faces_mem hk hb
  obtain ⟨t₄,t₃,t₂⟩ := e.residues hn
  exact ⟨by simpa only [transform,add_zero] using t₄.add (zero_residue (Tail.analytic h p₄)),
    by simpa only [transform,add_zero] using t₃.add (zero_residue (Tail.analytic h p₃)),
    by simpa only [transform,add_zero] using t₂.add (zero_residue (Tail.analytic h p₂))⟩

/-- The three coefficients depend only on the function modulo the given
finite order of decay. -/
theorem unique {e' : Expansion} (h : finite b f k e) (h' : finite b f k e')
    (hk : -1 < k.re) (hb : b < (w₄ k).re) (hn : Nonresonant k) :
    e.F₄ 0 = e'.F₄ 0 ∧ e.F₃ 0 = e'.F₃ 0 ∧ e.F₂ 0 = e'.F₂ 0 := by
  obtain ⟨hb',p₄,p₃,p₂⟩ := faces_mem hk hb
  have he : transform e f k =ᶠ[𝓝 1] transform e' f k := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 0 < (1:ℂ).re by norm_num)] with w hw
    exact (original h hk hb hw).2.symm.trans (original h' hk hb hw).2
  have hs {p : ℂ} (hp : p ∈ region b) := continue_on (connected_region b) (meromorphic h) (meromorphic h')
    (show 1 ∈ region b from hb'.trans (by norm_num)) he hp
  obtain ⟨a₄,a₃,a₂⟩ := residues h hk hb hn
  obtain ⟨c₄,c₃,c₂⟩ := residues h' hk hb hn
  exact ⟨(congr_residue a₄ (hs p₄)).unique c₄,(congr_residue a₃ (hs p₃)).unique c₃,
    (congr_residue a₂ (hs p₂)).unique c₂⟩

/-- In particular changing the cutoff away from the wall preserves
all three coefficients for locally integrable compactly truncated data. -/
theorem local_unique {e' : Expansion} {g : ℝ → ℂ} (h : finite b f k e) (h' : finite b g k e')
    (hf : LocallyIntegrableOn f (Ioi 0)) (hg : LocallyIntegrableOn g (Ioi 0))
    (he : f =ᶠ[𝓝[>] 0] g) (ht : f =ᶠ[atTop] g)
    (hk : -1 < k.re) (hb : b < (w₄ k).re) (hn : Nonresonant k) :
    e.F₄ 0 = e'.F₄ 0 ∧ e.F₃ 0 = e'.F₃ 0 ∧ e.F₂ 0 = e'.F₂ 0 := by
  apply unique h _ hk hb hn
  constructor
  · have hl := (Tail.locally h').add (hf.sub hg)
    rw [show (fun x => f x - e'.physical k x) =
      (fun t => g t - e'.physical k t) + (f - g) by funext; simp]
    exact hl
  · filter_upwards [ht,Tail.compact h'] with x hx hx'
    rw [hx]
    exact hx'
  · exact (Tail.decay h').congr' (he.symm.sub (EventuallyEq.refl _ _)) (EventuallyEq.refl _ _)

end Cue.ResidueWindow

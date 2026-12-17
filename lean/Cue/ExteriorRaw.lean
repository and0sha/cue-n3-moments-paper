import Cue.ExteriorAtlas

/-! # Meromorphic continuation in w at every fixed complex k

The comparison starts in a half-plane of absolute convergence obtained
from the Weyl integral. The endpoint of this half-plane is only a
sufficient bound. -/
noncomputable section
namespace Cue.ExteriorRaw
open Complex Filter Set MeasureTheory EdgeMellin EdgeTranspose EdgeWeak ResiduePhysical
open WeylCutoff ExteriorCircle ExteriorAtlas AbsoluteInterval
open scoped Topology

variable {k w : ℂ} {R : ℝ}

theorem absolute (hw : threshold k+1 < w.re) :
    MellinConvergent (physical false χ k) w := by
  obtain ⟨hb,hc,hk⟩ := ExteriorStrip.contains k
  have hz : -(4*ExteriorStrip.lower k+9) < (w-1).re := by
    rw [sub_re,one_re]
    unfold threshold at hw
    linarith
  have hi := (FirstJoint.weighted (k := k) (V := fun _ => w-1)
    (H := fun _ => (profile false).val (w-1))
    hb hc differentiable_id (differentiable_const _) (profile false).property.1
    hk.1 hk.2 hz).2
  have hd (u : ℝ) (_ : u ∈ Ioo (0:ℝ) (3/4)) :
      HasDerivWithinAt (ray false) (sign false) (Ioo 0 (3/4)) u := by
    apply HasDerivAt.hasDerivWithinAt
    simpa only [mul_one,ray] using (((hasDerivAt_id' u).const_mul (sign false)).const_add 1)
  have hin : InjOn (ray false) (Ioo 0 (3/4)) := by
    intro a _ b _ he
    simpa [ray,sign] using he
  rw [← ray_image,integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hd hin] at hi
  let g (t : ℝ) := (t:ℂ)^(w-1) • physical false χ k t
  have he : IntegrableOn g (Ioo 0 (3/4)) := by
    apply hi.congr_fun _ measurableSet_Ioo
    intro u _
    change |sign false| • (Physical.original k (ray false u) *
      (weight (sign false) (w-1) (ray false u) *
        χ (EdgeSeq.t (sign false) (ray false u)))) = g u
    simp [weight,EdgeSeq.t,sign,ray,g,physical,Strip.physical]
    ring
  apply ((integrable_indicator_iff measurableSet_Ioo).mpr he).integrableOn.congr_fun _ measurableSet_Ioi
  intro t ht
  by_cases h : t < 3/4
  · exact indicator_of_mem (show t ∈ Ioo (0:ℝ) (3/4) from ⟨ht,h⟩) g
  rw [indicator_of_notMem (show t ∉ Ioo (0:ℝ) (3/4) from fun x => h x.2)]
  simp [physical,Strip.physical,away (show 1/2 ≤ t by linarith)]

theorem initial (hw : threshold k+1 < w.re) :
    HasMellin (physical false χ k) w (F k w) :=
  ⟨absolute hw,(ExteriorAtlas.initial hw).symm⟩

def extra (R : ℝ) (k : ℂ) :=
  mellin (fun t => restricted R k t - physical false χ k t)

def raw (R : ℝ) (k w : ℂ) := F k w + extra R k w

theorem entire (hr : 0 < R) (k w : ℂ) : AnalyticAt ℂ (extra R k) w :=
  (correction (cutoff k) (sharp k hr) w).2

theorem meromorphic (hr : 0 < R) (k : ℂ) : Meromorphic (raw R k) :=
  fun w => (ExteriorAtlas.meromorphic k w).add (entire hr k w).meromorphicAt

theorem agreement (hr : 0 < R) (hw : threshold k+1 < w.re) :
    Raw R k w (raw R k w) :=
  AbsoluteInterval.raw.mp (replace (cutoff k) (sharp k hr) (initial hw))

theorem continuation (hr : 0 < R) (k : ℂ) :
    Meromorphic (raw R k) ∧
    (∀ w : ℂ, threshold k+1 < w.re → Raw R k w (raw R k w)) ∧
    ∀ G : ℂ → ℂ, ∀ b : ℝ, Meromorphic G → (∀ w : ℂ, b < w.re → Raw R k w (G w)) →
      ∀ p : ℂ, G =ᶠ[𝓝[≠] p] raw R k := by
  refine ⟨meromorphic hr k,fun _ => agreement hr,?_⟩
  intro G b hG h p
  let z : ℂ := ↑(max b (threshold k+1) + 1)
  have hz : max b (threshold k+1) < z.re := lt_add_one _
  refine ResidueWindow.continue_on isPreconnected_univ hG.meromorphicOn
    (meromorphic hr k).meromorphicOn (mem_univ z) ?_ (mem_univ p)
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with u hu
  have hv := max_lt_iff.mp (show max b (threshold k+1) < u.re from hu)
  exact (h u hv.1).2.symm.trans (agreement hr hv.2).2

end Cue.ExteriorRaw

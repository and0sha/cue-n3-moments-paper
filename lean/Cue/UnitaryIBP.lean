import Cue.WeylZero
import Cue.UnitaryContractions
import Cue.UnitaryPhase

/-! # Integration by parts for the matrix Haar law

Each summand is the derivative of a translated test. Its integral
vanishes by left invariance. The derivative is jointly continuous on
a compact time interval times the compact group. -/
noncomputable section
namespace Cue.UnitaryIBP
open Complex Filter Set MeasureTheory UnitaryBase UnitaryRotation UnitaryPhase
  UnitaryContractions WeylWords
open scoped Topology ComplexConjugate

theorem under_integral {f g : ℝ → U → ℂ}
    (hf : ∀ s, Continuous (f s)) (hg : Continuous (fun x : ℝ × U => g x.1 x.2))
    (hd : ∀ s A, HasDerivAt (fun t => f t A) (g s A) s)
    (he : ∀ s, (∫ A, f s A ∂μ) = ∫ A, f 0 A ∂μ) :
    WeylZero.ZeroMean μ (g 0) := by
  have hc : IsCompact (Icc (-1:ℝ) 1 ×ˢ (univ : Set U)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have hg₀ : Continuous (g 0) := hg.comp ((continuous_const (y := (0:ℝ))).prodMk continuous_id)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := f) (F' := g) (bound := fun _ => M)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))
    (.of_forall fun s => (hf s).aestronglyMeasurable) (data.integrable (hf 0))
    hg₀.aestronglyMeasurable (.of_forall fun A s hs => hM (s,A) ⟨hs,mem_univ _⟩)
    (integrable_const M) (.of_forall fun A s _ => hd s A))
  obtain ⟨hi,h'⟩ := h
  rw [funext he] at h'
  exact ⟨hi,h'.unique (hasDerivAt_const _ _)⟩

theorem word_deriv {X : ℝ → ℂ} {s : ℝ} {V : ℂ} (h : HasDerivAt X V s) (d : ℂ)
    (p q a b : ℕ) : HasDerivAt (fun t => word p q a b (X t) d)
      (dx p q a b (X s) d * V + dy p q a b (X s) d * conj V) s := by
  convert (((h.fun_pow p).fun_mul ((star_deriv h).fun_pow q)).mul_const
    (d^a)).mul_const (conj d ^ b) using 1
  simp only [dx,dy,word]
  ring

variable (v : Plane) (r : Axis) (p q a b : ℕ)

def X (s : ℝ) (A : U) := tr A + (C s - 1)*pair v A + S s*speed v r A
def V (s : ℝ) (A : U) := C s*speed v r A - S s*pair v A
def P (s : ℝ) (A : U) := C s*pair v A + S s*speed v r A

theorem trace_deriv (t : ℝ) (A : U) :
    HasDerivAt (fun s => X v r s A) (V v r t A) t := by
  convert ((((dC t).sub_const 1).mul_const (pair v A)).const_add (tr A)).add
      ((dS t).mul_const (speed v r A)) using 1
  unfold V
  ring

theorem speed_deriv (t : ℝ) (A : U) :
    HasDerivAt (fun s => V v r s A) (-P v r t A) t := by
  convert ((dC t).mul_const (speed v r A)).sub ((dS t).mul_const (pair v A)) using 1
  unfold P
  ring

def test (s : ℝ) (A : U) :=
  V v r s A * word p q a b (X v r s A) (dt A)

def diff (s : ℝ) (A : U) :=
  variation (word p q a b (X v r s A) (dt A)) (dx p q a b (X v r s A) (dt A))
    (dy p q a b (X v r s A) (dt A)) (P v r s A) (V v r s A)

theorem derivative (s : ℝ) (A : U) :
    HasDerivAt (fun t => test v r p q a b t A) (diff v r p q a b s A) s :=
  (speed_deriv v r s A).fun_mul (word_deriv (trace_deriv v r s A) (dt A) p q a b)

theorem invariant (s : ℝ) :
    (∫ A, test v r p q a b s A ∂μ) = ∫ A, test v r p q a b 0 A ∂μ := by
  rw [← translate (turn v r s) (test v r p q a b 0)]
  apply integral_congr_ae
  filter_upwards with A
  simp only [test,V,X,C₀,S₀,one_mul,zero_mul,sub_zero,sub_self,add_zero,
    UnitaryRotation.trace,UnitaryRotation.velocity,UnitaryBase.mul,det_turn]

set_option maxHeartbeats 800000 in
theorem joint : Continuous (fun x : ℝ × U => diff v r p q a b x.1 x.2) := by
  have hP : Continuous (fun x : ℝ × U => P v r x.1 x.2) := by unfold P; fun_prop
  have hX : Continuous (fun x : ℝ × U => X v r x.1 x.2) := by unfold X; fun_prop
  have hV : Continuous (fun x : ℝ × U => V v r x.1 x.2) := by unfold V; fun_prop
  have hw (l m : ℕ) : Continuous (fun x : ℝ × U =>
      word l m a b (X v r x.1 x.2) (dt x.2)) :=
    (((hX.pow _).mul ((continuous_conj.comp hX).pow _)).mul
      ((cd.comp continuous_snd).pow _)).mul ((continuous_conj.comp (cd.comp continuous_snd)).pow _)
  exact (hP.neg.mul (hw p q)).add (hV.mul
    (((continuous_const.mul (hw (p-1) q)).mul hV).add
      ((continuous_const.mul (hw p (q-1))).mul (continuous_conj.comp hV))))

def term (A : U) :=
  variation (word p q a b (tr A) (dt A)) (dx p q a b (tr A) (dt A))
    (dy p q a b (tr A) (dt A)) (pair v A) (speed v r A)

theorem at_zero : term v r p q a b = diff v r p q a b 0 := by
  funext A
  simp [term,diff,X,V,P]

theorem zero : WeylZero.ZeroMean μ (term v r p q a b) := by
  rw [at_zero]
  apply under_integral _ (joint v r p q a b)
    (derivative v r p q a b) (invariant v r p q a b)
  intro s
  unfold test V X word
  fun_prop

end Cue.UnitaryIBP

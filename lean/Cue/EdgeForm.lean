import Cue.EdgeData

/-! The normalized transpose acts on smooth amplitudes. It splits
into the multiplication by the indicial polynomial and a remainder
with one extra factor of s−1. -/
noncomputable section
namespace Cue.EdgeForm
open Filter ShiftTests EdgeData Lebesgue
open scoped ContDiff Topology

def δ (s : ℝ) := (s:ℂ)-1
def step (z : ℂ) (j : ℕ) (g : ℝ → ℂ) (s : ℝ) :=
  (z+(j:ℂ)+1)*(s:ℂ)*g s + δ s * transposeStep g s
def go (z : ℂ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0,g => g
  | j+1,g => go z j (step z j g)

def R (k : ℂ) (j : ℕ) (s : ℝ) := lead k j + δ s * ev k s (tail j)
def applyOp (k z : ℂ) (g : ℝ → ℂ) (s : ℝ) :=
  ∑ j ∈ Finset.range 7, (-1:ℂ)^j * go z j (fun t => R k j t * g t) s

theorem smoothδ : ContDiff ℝ ∞ δ := Complex.ofRealCLM.contDiff.sub contDiff_const

theorem smooth_ev (k : ℂ) (p : Poly) : ContDiff ℝ ∞ (fun s : ℝ => ev k s p) := by
  unfold ev
  induction p.denote using MvPolynomial.induction_on with
  | C c =>
    simp only [Period.atPoint,MvPolynomial.eval₂Hom_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p m hp =>
    simp only [map_mul]
    apply hp.mul
    simp only [Period.atPoint,MvPolynomial.eval₂Hom_X',Gauge.coordinates]
    fin_cases m <;> first | exact Complex.ofRealCLM.contDiff | exact contDiff_const

theorem smoothR (k : ℂ) (j : ℕ) : ContDiff ℝ ∞ (R k j) :=
  contDiff_const.add (smoothδ.mul (smooth_ev _ _))

theorem smooth_step (z : ℂ) (j : ℕ) {g : ℝ → ℂ} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (step z j g) :=
  ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul h).add
    (smoothδ.mul (contDiff_infty_iff_deriv.mp (Complex.ofRealCLM.contDiff.mul h)).2)

variable {a : ℝ} {g H : ℂ → ℝ → ℂ}

private theorem split_go (j : ℕ) (hg : Ready a a g) (hH : Ready a a H)
    {A : ℂ → ℂ} (hA : Differentiable ℂ A) :
    ∃ F, Ready a a F ∧ ∀ z : ℂ, ∀ s : ℝ,
      go z j (fun t => A z * g z t + δ t * H z t) s =
        (rise (z+1) j * A z) * g z s + δ s * F z s := by
  induction j generalizing H A with
  | zero => exact ⟨H,hH,by simp [go,rise]⟩
  | succ j ih =>
    let b := fun z : ℂ => z + (j:ℂ) + 1
    have hb : Differentiable ℂ b := by unfold b; fun_prop
    let G (z : ℂ) (s : ℝ) := A z * g z s + δ s * H z s
    have hG : Ready a a G := (hg.mul (.par hA)).add (hH.mul (.rad smoothδ))
    have hId : Good (fun _ s => (s:ℂ)) := .rad Complex.ofRealCLM.contDiff
    let H' (z : ℂ) (s : ℝ) := b z * (A z * g z s + (s:ℂ) * H z s) + transposeStep (G z) s
    have hH' : Ready a a H' :=
      (((hg.mul (.par hA)).add (hH.mul hId)).mul (.par hb)).add (hG.mul hId).der
    obtain ⟨F,hF,he⟩ := ih hH' (hb.mul hA)
    refine ⟨F,hF,fun z s => ?_⟩
    have hstep : step z j (G z) = fun t => (b z * A z) * g z t + δ t * H' z t := by
      funext t
      simp only [step,H']
      simp only [G,b,δ]
      ring
    change go z j (step z j (G z)) s = _
    rw [hstep]
    have hh := he z s
    simp only [Pi.mul_apply] at hh
    rw [hh,rise]
    unfold b
    ring

theorem split (k : ℂ) (hg : Ready a a g) :
    ∃ F, Ready a a F ∧ ∀ z : ℂ, ∀ s : ℝ,
      applyOp k z (g z) s = ind k (z+1) * g z s + δ s * F z s := by
  have hh (j : ℕ) := split_go j hg (hg.mul (.rad (smooth_ev k (tail j))))
    (differentiable_const (lead k j))
  choose F hF he using hh
  refine ⟨_,Ready.sum 7 (fun j => (hF j).mul (.rad (b := fun _ => (-1:ℂ)^j)
    contDiff_const)),fun z s => ?_⟩
  rw [applyOp,← indicial,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hstep : (fun t => R k j t * g z t) =
      fun t => lead k j * g z t + δ t * (ev k t (tail j) * g z t) := by
    funext t
    rw [R]
    ring
  rw [hstep,he j z s]
  ring

end Cue.EdgeForm

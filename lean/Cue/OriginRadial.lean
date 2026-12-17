import Cue.OriginEven

/-! # The Euler equation in the signed radius

The real function of the signed radius is smooth even at zero. On the
positive half interval the Euler operator in s becomes (r/2) d/dr.
No analyticity at the singular point is used here. -/
noncomputable section
namespace Cue.OriginRadial
open Complex Filter Set AnglePhysical AngleRegional AngleSmooth
open scoped ContDiff Topology

def D (f : ℝ → ℂ) (r : ℝ) := (r:ℂ) / 2 * deriv f r

def powD (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | j+1 => D (powD f j)

variable {f : ℝ → ℂ} {r x : ℝ}

theorem less (hr : |r| < 1/3) : r^2 < 1/9 := by
  rw [abs_lt] at hr
  nlinarith [hr.1,hr.2]

theorem safe (hr : |r| < 1/3) : Safe r :=
  ⟨by linarith [less hr], by linarith [less hr]⟩

theorem regular (hr : |r| < 1/3) (k : ℂ) : ContDiffAt ℝ ∞ (ray k) r :=
  (radial (safe hr)).smooth k

theorem smooth (hf : ContDiffAt ℝ ∞ f r) (j : ℕ) : ContDiffAt ℝ ∞ (powD f j) r := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    exact (ofRealCLM.contDiff.contDiffAt.div_const (2:ℂ)).mul
      (ih.derivWithin (by simp))

theorem finite (hf : ContDiffAt ℝ ∞ f r) (n : ℕ) : ContDiffAt ℝ n f r :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

def ρ (x : ℝ) := Real.exp (x/2)

theorem chain (k : ℂ) (hx : |ρ x| < 1/3) (j : ℕ) :
    iteratedDeriv j (fun y => ray k (ρ y)) x = powD (ray k) j (ρ x) := by
  induction j generalizing x with
  | zero => simp [powD]
  | succ j ih =>
    have hh : Continuous ρ := by unfold ρ; fun_prop
    have he : iteratedDeriv j (fun y => ray k (ρ y)) =ᶠ[𝓝 x]
        powD (ray k) j ∘ ρ := by
      filter_upwards [(isOpen_lt hh.abs continuous_const).mem_nhds hx] with y hy using ih hy
    have hd : HasDerivAt ρ (ρ x / 2) x := by
      simpa only [ρ,mul_one_div] using ((hasDerivAt_id' x).div_const 2).exp
    have h := (smooth (regular hx k) j).differentiableAt (by simp)
    rw [iteratedDeriv_succ,he.deriv_eq,powD,D,(h.hasDerivAt.scomp x hd).deriv]
    simp only [Complex.real_smul,ofReal_div,ofReal_ofNat]

theorem equation (k : ℂ) (h0 : 0 < r) (hr : r < 1/3) :
    ∑ j ∈ Finset.range 7, Gauge.q k j ((r:ℂ)^2) * powD (ray k) j r = 0 := by
  let t := Real.log (r^2)
  have ht : Real.exp t = r^2 := Real.exp_log (by positivity)
  have ht' : ρ t = r := by rw [ρ,Real.exp_half,ht,Real.sqrt_sq h0.le]
  have hlt := less (show |r| < 1/3 by rwa [abs_of_pos h0])
  have hi : inside (Real.exp t) := ⟨Real.exp_pos _,by linarith,by linarith⟩
  have h := (OrdEuler.standard k (x := t)
    (finite ((standard hi).smooth k) 6)).trans (InteriorEquation.cleared hi k)
  have hf : (fun y => main k (Real.exp y)) = (fun y => ray k (ρ y)) := by
    funext y
    rw [main,ρ,Real.exp_half]
  have hb : |ρ t| < 1/3 := by rwa [ht',abs_of_pos h0]
  simpa only [hf,← ofReal_exp,ht,ofReal_pow,chain k hb,ht'] using h

end Cue.OriginRadial

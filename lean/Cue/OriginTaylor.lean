import Cue.OriginNormal

/-! # Taylor coefficients at the regular singular point

All jets are initially real derivatives. A right-hand identity suffices
to identify them. No convergence assumption on the Taylor series is made. -/
noncomputable section
namespace Cue.OriginTaylor
open Complex Filter Set OriginRadial OriginNormal AnglePhysical
open scoped ContDiff Topology

def a (f : ℝ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / (n.factorial:ℂ)
def b (F : ℂ → ℂ) (n : ℕ) := iteratedDeriv n F 0 / (n.factorial:ℂ)

variable {f g : ℝ → ℂ} {F : ℂ → ℂ} {r R : ℝ}

theorem restrict (hF : AnalyticAt ℂ F ↑r) : AnalyticAt ℝ (fun t : ℝ => F t) r :=
  (hF.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt _)

theorem jet (hF : AnalyticAt ℂ F ↑r) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => F t) r = iteratedDeriv n F ↑r := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have he : deriv (fun t : ℝ => F t) =ᶠ[𝓝 r] fun t : ℝ => deriv F t := by
      filter_upwards [(continuous_ofReal.tendsto r).eventually hF.eventually_analyticAt]
        with t ht using ht.differentiableAt.hasDerivAt.comp_ofReal.deriv
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq,iteratedDeriv_succ',ih hF.deriv]

theorem trace (hF : AnalyticAt ℂ F 0) (n : ℕ) : a (fun t : ℝ => F t) n = b F n := by
  rw [a,b,jet (by simpa using hF : AnalyticAt ℂ F ↑(0:ℝ)),ofReal_zero]

theorem jets (hf : ContDiffAt ℝ ∞ f r) (n : ℕ) : ContDiffAt ℝ ∞ (iteratedDeriv n f) r := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

theorem right (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hR : 0 < R) (he : EqOn f g (Ioo 0 R)) (n : ℕ) : a f n = a g n := by
  have ht : iteratedDeriv n f =ᶠ[𝓝[>] (0:ℝ)] iteratedDeriv n g := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with t hl hr
    have he' : f =ᶠ[𝓝 t] g :=
      (isOpen_Ioo.eventually_mem (show t ∈ Ioo 0 R from ⟨hl,hr⟩)).mono fun _ hx => he hx
    exact he'.iteratedDeriv_eq n
  have hu := (jets hf n).continuousAt.continuousWithinAt (s := Ioi 0)
  have hv := (jets hg n).continuousAt.continuousWithinAt (s := Ioi 0)
  rw [a,a,tendsto_nhds_unique (hu.congr' ht) hv]

theorem product (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (n : ℕ) :
    a (fun x => f x * g x) n = ∑ i ∈ Finset.range (n+1), a f i * a g (n-i) := by
  rw [a,iteratedDeriv_fun_mul (finite hf n) (finite hg n),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (n.choose i:ℂ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  unfold a
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  have hi' : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  have hj : ((n-i).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  field_simp
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0) * he

theorem sum {h : ℕ → ℝ → ℂ} {m : ℕ} (hh : ∀ j ∈ Finset.range m, ContDiffAt ℝ ∞ (h j) 0)
    (n : ℕ) : a (fun x => ∑ j ∈ Finset.range m, h j x) n =
      ∑ j ∈ Finset.range m, a (h j) n := by
  simp only [a,iteratedDeriv_fun_sum (fun j hj => finite (hh j hj) n),Finset.sum_div]

theorem euler (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) :
    a (D f) n = (n:ℂ)/2 * a f n := by
  cases n with
  | zero => simp [a,D]
  | succ n =>
    have hg : ContDiffAt ℝ ∞ (deriv f) 0 := hf.derivWithin (by simp)
    have hi (i : ℕ) : iteratedDeriv i (fun t : ℝ => (t:ℂ)) 0 = if i = 1 then 1 else 0 := by
      have h := jet (F := id) (r := 0) analyticAt_id i
      simp only [id_eq,iteratedDeriv_id,ofReal_zero] at h
      by_cases hi : i = 0
      · simp [hi]
      simpa [hi] using h
    have hc : ContDiffAt ℝ ∞ (fun t : ℝ => (t:ℂ)) 0 := ofRealCLM.contDiff.contDiffAt
    rw [show D f = (fun x : ℝ => (1/2:ℂ) * ((x:ℂ) * deriv f x)) by funext;unfold D;ring,
      a,a,iteratedDeriv_const_mul_field,iteratedDeriv_fun_mul (finite hc (n+1)) (finite hg (n+1)),
      Finset.sum_eq_single_of_mem 1 (by simp)]
    · rw [hi,if_pos rfl,Nat.choose_one_right,Nat.add_sub_cancel,← iteratedDeriv_succ']
      ring
    · intro i _ hne
      rw [hi,if_neg hne,mul_zero,zero_mul]

theorem powers (hf : ContDiffAt ℝ ∞ f 0) (j n : ℕ) :
    a (powD f j) n = ((n:ℂ)/2)^j * a f n := by
  induction j with
  | zero => simp [powD]
  | succ j ih => rw [powD,euler (smooth hf j),ih,pow_succ];ring

end Cue.OriginTaylor

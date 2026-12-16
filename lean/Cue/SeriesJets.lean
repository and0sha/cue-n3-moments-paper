import Cue.SeriesGrowth
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Differentiation of Frobenius germs on the punctured half-line

The differentiated series have a geometric majorant on each sufficiently
small compact subinterval of the positive ray. The exponent may be zero or
a nonnegative integer, including at intermediate differentiation steps. -/
noncomputable section
namespace Cue.SeriesJets
open SeriesGrowth JetBase Complex Filter Set
open scoped Topology ContDiff

variable {a : ℕ → ℂ} {σ t : ℝ} {l : ℂ} {j n : ℕ} {c : ℝ → ℂ}

def term (a : ℕ → ℂ) (σ : ℝ) (l : ℂ) (j n : ℕ) (t : ℝ) :=
  (t:ℂ)^(l-j) * (coeff a l j n * x σ t ^ n)

theorem term_eq (a : ℕ → ℂ) (σ : ℝ) (l : ℂ) (j n : ℕ) (ht : 0 < t) :
    term a σ l j n t = coeff a l j n * (σ:ℂ)^n * (t:ℂ)^(l+n-j) := by
  rw [term,x,mul_pow,show l+(n:ℂ)-j = l-j+n by ring,
    cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'),cpow_natCast]
  ring

theorem power (u : ℂ) (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => (y:ℂ)^u) (u * (t:ℂ)^(u-1)) t := by
  by_cases hu : u = 0
  · simpa [hu] using (hasDerivAt_const t (1:ℂ))
  exact hasDerivAt_ofReal_cpow_const ht.ne' hu

theorem term_deriv (a : ℕ → ℂ) (σ : ℝ) (l : ℂ) (j n : ℕ) (ht : 0 < t) :
    HasDerivAt (term a σ l j n) (term a σ l (j+1) n t) t := by
  have hd := (power (l+n-j) ht).const_mul (coeff a l j n * (σ:ℂ)^n)
  rw [term_eq _ _ _ _ _ ht]
  rw [show coeff a l (j+1) n * (σ:ℂ)^n * (t:ℂ)^(l+n-((j+1:ℕ):ℂ)) =
      coeff a l j n * (σ:ℂ)^n * ((l+n-j) * (t:ℂ)^(l+n-j-1)) by
    rw [coeff,coeff,falling_succ,Nat.cast_succ,← sub_sub];ring]
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu using term_eq a σ l j n hu

theorem shift_deriv (h : Growth a) (σ : ℝ) (l : ℂ) (j : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      HasDerivAt (fun u => ∑' n, term a σ l j n u) (∑' n, term a σ l (j+1) n t) t := by
  obtain ⟨u,hu,hb⟩ := (h.jet l (j+1)).bounded σ
  filter_upwards [self_mem_nhdsWithin,
    ((h.jet l j).summable σ).filter_mono nhdsWithin_le_nhds,
    (eventually_eventually_nhds.mpr hb).filter_mono nhdsWithin_le_nhds] with t ht hs he
  have hp : 0 < t := ht
  have hc := Complex.continuousAt_ofReal_cpow_const t (l-((j+1:ℕ):ℂ)) (.inr hp.ne')
  let C := ‖(t:ℂ)^(l-((j+1:ℕ):ℂ))‖ + 1
  obtain ⟨a',b',hm,hq⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((he.and (lt_mem_nhds hp)).and (hc.norm.eventually (gt_mem_nhds (lt_add_one _))))
  apply hasDerivAt_tsum_of_isPreconnected (hu.mul_left C) isOpen_Ioo isPreconnected_Ioo
    (fun n y hy => term_deriv _ _ _ _ _ (hq hy).1.2) _ hm
    (hs.mul_left ((t:ℂ)^(l-j))) hm
  intro n y hy
  rw [term,norm_mul]
  exact mul_le_mul (le_of_lt (hq hy).2) ((hq hy).1.1 n) (norm_nonneg _) (by unfold C; positivity)

theorem normalized (h : Growth a) (he : c =ᶠ[𝓝 0] value a σ) (l : ℂ) (j : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c y) t = (t:ℂ)^(l-j) * value (coeff a l j) σ t := by
  induction j with
  | zero =>
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
    simp [iteratedDeriv_zero,show coeff a l 0 = a by funext n; simp [coeff,falling_zero],ht]
  | succ j ih =>
    filter_upwards [self_mem_nhdsWithin,shift_deriv h σ l j,
      (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp ih)).filter_mono
        nhdsWithin_le_nhds] with t ht hd hi
    simp only [term,tsum_mul_left] at hd
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply hd.congr_of_eventuallyEq
    filter_upwards [hi,lt_mem_nhds (show 0 < t from ht)] with y hy hy' using hy hy'

theorem scaled (h : Growth a) (he : c =ᶠ[𝓝 0] value a σ) (l : ℂ) (j : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (t:ℂ)^j * iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c y) t / (t:ℂ)^l =
        value (coeff a l j) σ t := by
  filter_upwards [normalized h he l j,self_mem_nhdsWithin] with t ht hp
  have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hp)
  rw [ht,cpow_sub _ _ ht',cpow_natCast]
  have hn : (t:ℂ)^l ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl ht')
  field_simp

theorem limit (h : Growth a) (h₀ : a 0 = 1) (he : c =ᶠ[𝓝 0] value a σ) (l : ℂ) (j : ℕ) :
    Tendsto (fun t : ℝ =>
      (t:ℂ)^j * iteratedDeriv j (fun y : ℝ => (y:ℂ)^l * c y) t / (t:ℂ)^l)
      (𝓝[>] 0) (𝓝 (falling l j)) := by
  have hlim := (h.jet l j).limit σ
  rw [show coeff a l j 0 = falling l j by simp [coeff,h₀]] at hlim
  exact hlim.congr' (EventuallyEq.symm (scaled h he l j))

end Cue.SeriesJets

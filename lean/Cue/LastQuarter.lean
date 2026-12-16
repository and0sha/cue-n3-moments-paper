import Cue.LastCross

/-! # Interpolating the pair multiplier at both quarter parameters -/
noncomputable section
namespace Cue.LastQuarter
open Filter Metric PrincipalPart EdgeFactors EdgeResidue SeriesMatch Cone
open CrossCircle CrossCompare CrossBasic ResidueParameter EdgeMellin LimitFill Endpoint
open scoped Topology

variable {k p z u r : ℂ} {j : ℕ} {E : ℂ → ℂ} {R : ℝ}
open LastRows LastCross LimitPeriodic PrincipalRatios
open scoped Real

def V (m : ℕ) (z : ℂ) := w₂ z - m

def L (m : ℕ) (w : ℂ) := (-1:ℂ)^m * CrossCot.E (w+m)

theorem secondary (ha : CrossHalf.Pair) (m : ℕ) (hz : z ∈ domain)
    (he : AnalyticAt ℂ (L m) (V m z)) :
    Regular (V m z) (fun w => transform true z w - L m w * transform false z w) := by
  obtain ⟨b,_,hb⟩ := SeriesLadder.common hz
  apply (iff_zero (PrincipalPart.sub (hb true .pair m)
    (Connection.mul_residue (hb false .pair m) he))).mpr
  simp [L,root,CrossCot.E,CrossCot.inverse,ResiduePhysical.sign,ha z hz]
  ring

theorem quarter (ha : CrossHalf.Pair) (hk : -1 < k.re) (m : ℕ)
    (hp : w₄ k = -↑j) (hv : V m k = -↑j) (h : LastRows.One k (V m))
    (hE : AnalyticAt ℂ (L m) (-↑j)) (he : L m (-↑j) = (-1)^j) (hj : (-1:ℂ)^j = 1)
    (hs : ∃ H : ℂ → ℂ, AnalyticAt ℂ H k ∧ ∀ᶠ z in 𝓝[≠] k,
      (z-k)*amplitude false .triple z = H z) :
    Regular k (error .triple) := by
  have hn (z : ℂ) (hz : z ≠ k) : V m z ≠ -↑j ∧ w₄ z ≠ V m z := by
    unfold V w₂ at *
    unfold w₄ at hp ⊢
    constructor
    · intro e;apply hz;linear_combination (hv-e)/2
    · intro e;apply hz;linear_combination (hp-hv-e)/2
  obtain ⟨g,hg,hg'⟩ := LastCross.remove hk hp (by unfold V w₂;fun_prop) hv h hE he
    (fun _ hz _ => secondary ha m hz) hn
  obtain ⟨H,hH,hH'⟩ := hs
  let F := L m ∘ w₄
  have hF : AnalyticAt ℂ F k := (show AnalyticAt ℂ (L m) (w₄ k) by rwa [hp]).comp
    (show AnalyticAt ℂ w₄ k from (diff_root .triple).analyticAt k)
  have hv' : F k = 1 := by rw [show F k = L m (w₄ k) from rfl,hp,he,hj]
  obtain ⟨_,hf⟩ := hF
  refine ⟨_,hg.add (hf.has_fpower_series_dslope_fslope.analyticAt.mul hH),?_⟩
  filter_upwards [hg',hH'] with z hg' hH'
  have ht := sub_smul_dslope F k z
  rw [smul_eq_mul,hv'] at ht
  change amplitude true .triple z - F z * amplitude false .triple z = g z at hg'
  simp only [Pi.add_apply,Pi.mul_apply,error,ratio,← hg',← hH']
  linear_combination -amplitude false .triple z * ht

theorem interp (m n : ℕ) (h : (-↑j:ℂ)+m = -↑n) :
    AnalyticAt ℂ (L m) (-↑j) ∧ L m (-↑j) = (-1:ℂ)^m * (-1:ℂ)^n := by
  have ha : AnalyticAt ℂ CrossCot.E ((-↑j:ℂ)+m) := h.symm ▸ CrossCot.analytic n
  exact ⟨analyticAt_const.mul (ha.comp (f := fun x : ℂ => x+(m:ℂ)) (analyticAt_id.add analyticAt_const)),
    by rw [L,h,CrossCot.value]⟩

theorem isolated (m : ℕ) (hv : w₄ k + m = w₂ k) (hn : ∀ n : ℕ, w₄ k + n ≠ w₃ k) :
    LastRows.One k (V m) := by
  refine ⟨fun i hi z => ?_,fun i hi => (hn i hi).elim⟩
  rw [← hv] at hi
  exact congrArg (fun a : ℂ => w₂ z - a) (add_left_cancel hi).symm

theorem first (ha : CrossHalf.Pair) (hr : LimitDouble.Recurs false .triple) :
    Regular (-1/4) (error .triple) := by
  obtain ⟨h₁,h₂⟩ := interp (j := 8) 6 2 (by norm_num)
  apply quarter (j := 8) ha (by norm_num) 6 (by norm_num [w₄]) (by norm_num [V,w₂]) _
    h₁ (by rw [h₂];norm_num) (by norm_num) (VerticalTransport.triple_quarter hr)
  apply isolated _ (by norm_num [w₄,w₂])
  intro n hn
  have ht : (4:ℝ)*n = 15 := by
    have hh := congrArg Complex.re hn
    norm_num [w₄,w₃] at hh
    linarith
  have h : 4*n = 15 := by exact_mod_cast ht
  omega

theorem second (ha : CrossHalf.Pair) (hr : LimitDouble.Recurs false .triple) :
    Regular (-3/4) (error .triple) := by
  obtain ⟨h₁,h₂⟩ := interp (j := 6) 5 1 (by norm_num)
  apply quarter (j := 6) ha (by norm_num) 5 (by norm_num [w₄]) (by norm_num [V,w₂]) _
    h₁ (by rw [h₂];norm_num) (by norm_num) (VerticalTransport.triple_three_quarters hr)
  apply isolated _ (by norm_num [w₄,w₂])
  intro n hn
  have ht : (4:ℝ)*n = 13 := by
    have hh := congrArg Complex.re hn
    norm_num [w₄,w₃] at hh
    linarith
  have h : 4*n = 13 := by exact_mod_cast ht
  omega

end Cue.LastQuarter

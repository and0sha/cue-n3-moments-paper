import Cue.AbsoluteConnection

/-! # Direct leading asymptotics of the exterior Weyl integral

The real part of each of the three nonconstant exponents dominates
all others on one interval. First take limits at nonresonant parameters. -/
noncomputable section
namespace Cue.AbsoluteDominant
open Complex Filter Set Cone EdgeFactors Frobenius ExteriorGerm AbsoluteForm
open scoped Topology ContDiff

def region : Face → Set ℝ
  | .triple => Iio (-4)
  | .radial => Ioo (-4) (-5/2)
  | .pair => Ioo (-5/2) (-5/4)

theorem isOpen_region (f : Face) : IsOpen (region f) := by
  cases f <;> first | exact isOpen_Iio | exact isOpen_Ioo

def scaled (f : Face) (k : ℂ) (t : ℝ) :=
  (t:ℂ)^(root f k) * Physical.original k (1+t)

variable {k p q : ℂ} {u : ℝ → ℂ}

private theorem term (p q : ℂ) (u : ℝ → ℂ) :
    (fun t : ℝ => (t:ℂ)^p * mode q u t) =ᶠ[𝓝[>] 0]
      fun t => (t:ℂ)^(p-q) * u t := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht hu
  have ht' : 0 < t := ht
  have hu' : t < 1 := hu
  rw [mode,indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht',hu'.le⟩),
    ← mul_assoc,← cpow_add _ _ (ofReal_ne_zero.mpr ht'.ne'),sub_eq_add_neg]

private theorem main_term (p : ℂ) (hu : ContDiff ℝ ∞ u) :
    Tendsto (fun t : ℝ => (t:ℂ)^p * mode p u t) (𝓝[>] 0) (𝓝 (u 0)) := by
  refine Tendsto.congr' (term p p u).symm ?_
  simpa only [sub_self,cpow_zero,one_mul] using
    (hu.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto u (𝓝[>] 0) (𝓝 (u 0)))

private theorem lower_term (hp : q.re < p.re) (hu : ContDiff ℝ ∞ u) :
    Tendsto (fun t : ℝ => (t:ℂ)^p * mode q u t) (𝓝[>] 0) (𝓝 0) := by
  refine Tendsto.congr' (term p q u).symm ?_
  have h : 0 < (p-q).re := by rw [sub_re];linarith
  have hn : p-q ≠ 0 := by intro he;rw [he,zero_re] at h;exact lt_irrefl _ h
  have ht := (continuousAt_ofReal_cpow_const 0 (p-q) (.inl h)).tendsto.mul
    (hu.continuous.continuousAt (x := 0)).tendsto
  rw [ofReal_zero,zero_cpow hn,zero_mul] at ht
  exact ht.mono_left nhdsWithin_le_nhds

theorem generic (f : Face) (hk : Nonresonant k) (hr : k.re ∈ region f) :
    Tendsto (scaled f k) (𝓝[>] 0) (𝓝 (B f k)) := by
  obtain ⟨e,he⟩ : ∃ e, Matches k e := by
    obtain ⟨_,_,_,_,h⟩ := realize hk
    exact ⟨_,h⟩
  obtain ⟨a,b,c⟩ := ExteriorFinal.unique hk he
  have hx : scaled f k =ᶠ[𝓝[>] 0] fun t : ℝ =>
      (t:ℂ)^(root f k)*mode 0 e.F₀ t + (t:ℂ)^(root f k)*mode (w₄ k) e.F₄ t +
      (t:ℂ)^(root f k)*mode (w₃ k) e.F₃ t + (t:ℂ)^(root f k)*mode (w₂ k) e.F₂ t := by
    filter_upwards [he] with t ht
    simp only [scaled,ht,Expansion.physical,mul_add]
  refine Tendsto.congr' hx.symm ?_
  rw [CompleteAbsolute.convert_formula hk]
  cases f with
  | triple =>
    change k.re < -4 at hr
    have h := (((lower_term (p := w₄ k) (q := 0) (by norm_num [w₄];linarith) e.h₀).add
      (main_term (w₄ k) e.h₄)).add
      (lower_term (p := w₄ k) (q := w₃ k) (by norm_num [w₃,w₄];linarith) e.h₃)).add
      (lower_term (p := w₄ k) (q := w₂ k) (by norm_num [w₂,w₄];linarith) e.h₂)
    simpa only [root,CompleteAbsolute.exterior,zero_add,add_zero,a] using h
  | radial =>
    change -4 < k.re ∧ k.re < -5/2 at hr
    have h := (((lower_term (p := w₃ k) (q := 0) (by norm_num [w₃];linarith) e.h₀).add
      (lower_term (p := w₃ k) (q := w₄ k) (by norm_num [w₄,w₃];linarith) e.h₄)).add
      (main_term (w₃ k) e.h₃)).add
      (lower_term (p := w₃ k) (q := w₂ k) (by norm_num [w₂,w₃];linarith) e.h₂)
    simpa only [root,CompleteAbsolute.exterior,zero_add,add_zero,b] using h
  | pair =>
    change -5/2 < k.re ∧ k.re < -5/4 at hr
    have h := (((lower_term (p := w₂ k) (q := 0) (by norm_num [w₂];linarith) e.h₀).add
      (lower_term (p := w₂ k) (q := w₄ k) (by norm_num [w₄,w₂];linarith) e.h₄)).add
      (lower_term (p := w₂ k) (q := w₃ k) (by norm_num [w₃,w₂];linarith) e.h₃)).add
      (main_term (w₂ k) e.h₂)
    simpa only [root,CompleteAbsolute.exterior,zero_add,add_zero,c] using h

end Cue.AbsoluteDominant

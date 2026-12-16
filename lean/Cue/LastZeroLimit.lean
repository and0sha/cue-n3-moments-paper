import Cue.LastZeroBound

/-! # Vanishing of the sum of triple amplitudes at the origin -/
noncomputable section
namespace Cue.LastZeroLimit
open Filter Metric PrincipalPart EdgeFactors EdgeResidue CrossParam
open Cone (w₃ w₄)
open ResidueParameter EdgeMellin LimitFill Endpoint LastZeroDisk
open scoped Topology

variable {R : ℝ} {r : ℂ → ℂ}

def Missing (r : ℂ → ℂ) (z : ℂ) :=
  Regular (v z) (fun w => transform true z w - E w * transform false z w - r z/(w-v z))

theorem estimate (hr : 0 < R) (hs : R ≤ 1/2)
    (hd : ∀ᶠ z in 𝓝 (0:ℂ), ∀ w ∈ closedBall p R,
      w ≠ p → w ≠ v z → tailProd .triple 10 z w ≠ 0)
    (ht : Tendsto r (𝓝[≠] 0) (𝓝 0)) (hh : ∀ᶠ z in 𝓝[≠] 0, Missing r z) :
    Tendsto S (𝓝[≠] 0) (𝓝 0) := by
  have hd₀ : ∀ w ∈ closedBall p R, w ≠ p → tailProd .triple 10 0 w ≠ 0 := by
    intro w hw hn
    exact hd.self_of_nhds w hw hn (by rwa [show v 0 = p by norm_num [v,p,w₃]])
  have ha (i : Bool) : AnalyticOnNhd ℂ (L i) (closedBall p R) ∧ L i p = 0 :=
    LastCenter.center i hr hs hd₀
  obtain ⟨C,hC⟩ := LastCenter.uniform true hr hs hd₀
  obtain ⟨D,hD⟩ := LastCenter.uniform false hr hs hd₀
  have hz : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun z => (C+D)*‖z‖+4*‖r z‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hz.norm.const_mul (C+D)).add (ht.norm.const_mul 4)
  have hG (i : Bool) : Tendsto (fun z => L i (w₄ z)) (𝓝[≠] 0) (𝓝 0) := by
    have hw : Tendsto w₄ (𝓝[≠] 0) (𝓝 p) := by
      simpa only [show w₄ 0 = p by norm_num [w₄,p]] using
        ((show Continuous w₄ by unfold w₄;fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [(ha i).2] using
      ((ha i).1 p (mem_closedBall_self hr.le)).continuousAt.tendsto.comp hw
  have hx : Tendsto (fun z => S z - (L true (w₄ z) + L false (w₄ z))) (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hB
    filter_upwards [CrossBasic.nearby (k := 0) (by norm_num),near hr,
      mem_nhdsWithin_of_mem_nhds hd,hh,hC,hD] with z h₁ h₂ h₃ h₄ h₅ h₆
    exact LastZeroBound.compare h₁ hr hs h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2 h₃ h₄
      (fun i => (ha i).1) h₅ h₆
  simpa using hx.add ((hG true).add (hG false))

theorem sum (h : ∀ i : Bool, ∃ R : ℂ → ℂ, Tendsto R (𝓝[≠] 0) (𝓝 0) ∧
    ∀ᶠ z in 𝓝[≠] 0, HasResidue (transform i z) (w₃ z - 4) (R z)) :
    Tendsto S (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨R,hr,hs,hd⟩ := LastRows.around (j := 9) (by norm_num) one (by norm_num [w₄])
  obtain ⟨f,hf,hf'⟩ := h true
  obtain ⟨g,hg,hg'⟩ := h false
  refine estimate (r := fun z => f z + g z) hr hs hd (by simpa using hf.add hg) ?_
  filter_upwards [hf',hg'] with z h₁ h₂
  have hx := PrincipalPart.sub h₁ (scale h₂ (-1))
  rw [neg_one_mul,sub_neg_eq_add] at hx
  exact PrincipalPart.split hx

end Cue.LastZeroLimit

import Cue.VerticalTransportStep

/-! # Five local bounds on the exterior amplitudes

Each chain starts where the selected root is strictly rightmost. In the
triple chain ending at zero, the double zero in the last step cancels
one possible pole order contributed at k = −4. -/
noncomputable section
namespace Cue.VerticalTransport
open EdgeFactors EdgeResidue StepRate Filter Complex VerticalTransportStrip
open VerticalTransportStart VerticalTransportStep Cone
open scoped Topology

theorem radial_zero (hr : LimitDouble.Recurs false .radial) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      amplitude false .radial z = (z-0)^2 * H z := by
  have h0 : Order .radial (-3) 0 0 := by
    apply start <;> norm_num [EdgeData.c,root,left,right,w₄,w₃,w₂]
  have h1 : Order .radial (-2) 0 0 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num,ResiduePhysical.sign]) ?_
    convert h0 using 1; norm_num
  have h2 : Order .radial (-1) 0 0 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num,ResiduePhysical.sign]) ?_
    convert h1 using 1; norm_num
  have h3 : Order .radial 0 0 2 := double hr h2
  obtain ⟨G,hg,he⟩ := h3
  refine ⟨G,hg,?_⟩
  filter_upwards [agree .radial (k := 0) (by norm_num) (by norm_num),he]
    with z ha hh
  rw [ha]
  simpa only [pow_zero,pow_one,one_mul] using hh

theorem triple_zero (hr : LimitDouble.Recurs false .triple) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      amplitude false .triple z = (z-0) * H z := by
  have h0 : Order .triple (-5) 0 0 := by
    apply start <;> norm_num [EdgeData.c,root,left,right,w₄,w₃,w₂]
  have h1 : Order .triple (-4) 1 0 := by
    refine pole (m := 0) hr (by norm_num) ?_
    convert h0 using 1; norm_num
  have h2 : Order .triple (-3) 1 0 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h1 using 1; norm_num
  have h3 : Order .triple (-2) 1 0 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h2 using 1; norm_num
  have h4 : Order .triple (-1) 1 0 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h3 using 1; norm_num
  have h5 : Order .triple 0 1 2 := double hr h4
  obtain ⟨G,hg,he⟩ := h5
  refine ⟨G,hg,?_⟩
  filter_upwards [agree .triple (k := 0) (by norm_num) (by norm_num),he,self_mem_nhdsWithin]
    with z ha hh hz
  rw [ha]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show z ≠ 0 from hz))
  simpa only [pow_one,pow_two,mul_assoc] using hh

theorem triple_half (hr : LimitDouble.Recurs false .triple) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (-1/2) ∧ ∀ᶠ z in 𝓝[≠] (-1/2:ℂ),
      amplitude false .triple z = (z-(-1/2)) * H z := by
  have h0 : Order .triple (-9/2) 0 0 := by
    apply start <;> norm_num [EdgeData.c,root,left,right,w₄,w₃,w₂]
  have h1 : Order .triple (-7/2) 0 1 := simple hr h0
  have h2 : Order .triple (-5/2) 0 1 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h1 using 1; norm_num
  have h3 : Order .triple (-3/2) 0 1 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h2 using 1; norm_num
  have h4 : Order .triple (-1/2) 0 1 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h3 using 1; norm_num
  obtain ⟨G,hg,he⟩ := h4
  refine ⟨G,hg,?_⟩
  filter_upwards [agree .triple (k := -1/2) (by norm_num) (by norm_num),he]
    with z ha hh
  rw [ha]
  simpa only [pow_zero,pow_one,one_mul] using hh

theorem triple_quarter (hr : LimitDouble.Recurs false .triple) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (-1/4) ∧ ∀ᶠ z in 𝓝[≠] (-1/4:ℂ),
      (z-(-1/4))*amplitude false .triple z = H z := by
  have h0 : Order .triple (-17/4) 0 0 := by
    apply start <;> norm_num [EdgeData.c,root,left,right,w₄,w₃,w₂]
  have h1 : Order .triple (-13/4) 0 0 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h0 using 1; norm_num
  have h2 : Order .triple (-9/4) 1 0 := by
    refine pole (m := 0) hr (by norm_num) ?_
    convert h1 using 1; norm_num
  have h3 : Order .triple (-5/4) 1 0 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h2 using 1; norm_num
  have h4 : Order .triple (-1/4) 1 0 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h3 using 1; norm_num
  obtain ⟨G,hg,he⟩ := h4
  refine ⟨G,hg,?_⟩
  filter_upwards [agree .triple (k := -1/4) (by norm_num) (by norm_num),he]
    with z ha hh
  rw [ha]
  simpa only [pow_zero,pow_one,one_mul] using hh

theorem triple_three_quarters (hr : LimitDouble.Recurs false .triple) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (-3/4) ∧ ∀ᶠ z in 𝓝[≠] (-3/4:ℂ),
      (z-(-3/4))*amplitude false .triple z = H z := by
  have h0 : Order .triple (-19/4) 0 0 := by
    apply start <;> norm_num [EdgeData.c,root,left,right,w₄,w₃,w₂]
  have h1 : Order .triple (-15/4) 0 0 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h0 using 1; norm_num
  have h2 : Order .triple (-11/4) 0 0 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h1 using 1; norm_num
  have h3 : Order .triple (-7/4) 1 0 := by
    refine pole (m := 0) hr (by norm_num) ?_
    convert h2 using 1; norm_num
  have h4 : Order .triple (-3/4) 1 0 := by
    refine plain hr (by norm_num [strip]) (by norm_num [num]) ?_
    convert h3 using 1; norm_num
  obtain ⟨G,hg,he⟩ := h4
  refine ⟨G,hg,?_⟩
  filter_upwards [agree .triple (k := -3/4) (by norm_num) (by norm_num),he]
    with z ha hh
  rw [ha]
  simpa only [pow_zero,pow_one,one_mul] using hh

end Cue.VerticalTransport

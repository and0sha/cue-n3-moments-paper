import Cue.StepRows

/-! Apply the two regularized rows to the u-expansion of the actual Weyl integral. -/
noncomputable section
namespace Cue.StepSystem
open StepTable StepRaw StepRows StepEuler EdgeFactors StepJet EdgeData WeakShift
open ResidueParameter Filter Set Complex
open scoped ContDiff Topology

variable {c l : Table} {k : ℂ} {i : Bool}

def depth : Slot → ℕ
  | none => 4
  | some .pair => 2
  | some .radial => 1
  | some .triple => 0

def m (k : ℂ) (x : ℝ) := ev k (1+x) StepPoly.mult

def left (l : Table) (k : ℂ) (i : Bool) : Table :=
  fun s x => (τ i*x:ℂ)^depth s * (9 * m k x * l s x)

theorem left_smooth (hl : Smooth l) (k : ℂ) (i : Bool) : Smooth (left l k i) := by
  intro s
  exact ((contDiff_const.mul ofRealCLM.contDiff).pow _).mul
    ((contDiff_const.mul (StepRows.regular _ _)).mul (hl _))

theorem expansion (k : ℂ) (i : Bool) (l : Table) {t : ℝ} (ht : 0 < t) :
    total i k (left l k i) t = (X i t:ℂ)^4 * (9 * m k (X i t)) * total i (k-1) l t := by
  have hd : (τ i * X i t:ℂ) = t := by cases i <;> simp [τ,X,ResiduePhysical.sign]
  have he : (X i t:ℂ)^4 = (t:ℂ)^4 := by cases i <;> simp [τ,X,ResiduePhysical.sign]; ring
  have ha (s : Slot) : a k s + (depth s:ℂ) = a (k-1) s + 4 := by
    rcases s with _|(_|_|_) <;> simp [a,depth,root,Cone.w₄,Cone.w₃,Cone.w₂] <;> ring
  have ht' := ofReal_ne_zero.mpr ht.ne'
  have help (s : Slot) :
      (t:ℂ)^a k s * left l k i s (X i t) = (X i t:ℂ)^4 * (9 * m k (X i t)) *
        ((t:ℂ)^a (k-1) s * l s (X i t)) := by
    rw [left,hd,← mul_assoc,← cpow_natCast,← cpow_add _ _ ht',ha,
      cpow_add _ _ ht',cpow_ofNat,he]
    ring
  simp only [total,combine,help,mul_add]

theorem scaled (b : Bool) (hk : 4 < k.re) (hc : Smooth c)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), StepRaw.D * raw k (L i t) = total i k c t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), total i k (stage k c b 8) t =
      (X i t:ℂ)^3 * StepRaw.D * SharpShift.act (StepPoly.row b) k (L i t) := by
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j ∈ Finset.range 8,
      actual i k j t = total i k (layers k c j) t :=
    (eventually_all_finset _).mpr (fun j hj => StepEuler.iterate hk hc he j
      (by have := Finset.mem_range.mp hj;omega))
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+X i t :=
    (show Continuous (fun t => 1+X i t) by unfold X;fun_prop).continuousAt.eventually
      (lt_mem_nhds (show 0 < 1+X i 0 by simp [X]))
  filter_upwards [hd,hu.filter_mono nhdsWithin_le_nhds] with t hd' hu'
  simp only [total,combine,stage,Finset.mul_sum,← Finset.sum_add_distrib,SharpShift.act]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hz := StepPoly.regular b (Finset.mem_range.mp hj) k (X i t)
  have ht : Lowering.coeff k (StepPoly.row b j) (L i t) =
      ev k (1+X i t) (StepPoly.row b j) := by
    rw [Lowering.coeff,L,← ofReal_exp,Real.exp_log hu',ofReal_add,ofReal_one]
    rfl
  rw [ht]
  calc
    _ = StepPoly.q b j k (X i t) * total i k (layers k c j) t := by
      unfold total combine
      ring
    _ = _ := by
      rw [← hd' _ hj,actual]
      linear_combination -(StepRaw.D*iteratedDeriv j (raw k) (L i t))*hz

theorem main (h : k ∈ domain) (hk : 4 < k.re) (hc : Smooth c)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), StepRaw.D * raw k (L i t) = total i k c t)
    (f : Face) (n : ℕ) :
    iteratedDeriv n (stage k c false 8 (some f)) 0 = 0 := by
  apply vanish h (StepRows.smooth hc false k 8) (i := i) _ f n
  filter_upwards [scaled false hk hc he] with t ht
  rw [ht,show StepPoly.row false = SharpData.p by rfl,SharpShift.main hk,mul_zero]

theorem lower (h : k ∈ domain) (hk : 4 < k.re) (hc : Smooth c)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), StepRaw.D * raw k (L i t) = total i k c t)
    (hl : Smooth l) (he' : ∀ᶠ t in 𝓝[>] (0:ℝ), StepRaw.D * raw (k-1) (L i t) =
      total i (k-1) l t)
    (f : Face) (n : ℕ) :
    iteratedDeriv n (fun x => stage k c true 8 (some f) x - left l k i (some f) x) 0 = 0 := by
  apply vanish h (c := fun s x => stage k c true 8 s x - left l k i s x)
    (fun s => (StepRows.smooth hc true k 8 s).sub (left_smooth hl k i s)) (i := i) _ f n
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+X i t :=
    (show Continuous (fun t => 1+X i t) by unfold X;fun_prop).continuousAt.eventually
      (lt_mem_nhds (show 0 < 1+X i 0 by simp [X]))
  filter_upwards [scaled true hk hc he,he',self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds]
    with t ht ht' hp hu'
  have hh : total i k (stage k c true 8) t = total i k (left l k i) t := by
    rw [ht,expansion k i l hp,← ht',show StepPoly.row true = SharpData.q by rfl,
      ← SharpShift.lower hk]
    have hx : Lowering.coeff k Input.dn[0]! (L i t) = (X i t:ℂ)*m k (X i t) := by
      rw [Lowering.coeff,L,← ofReal_exp,Real.exp_log hu',ofReal_add,ofReal_one,m,
        ← StepPoly.denominator]
      rfl
    rw [hx]
    ring
  simp only [total,combine] at hh ⊢
  linear_combination hh

end Cue.StepSystem

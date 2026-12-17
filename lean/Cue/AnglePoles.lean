import Cue.AngleRecover
import Cue.Endpoint

/-! # The angular shift has only simple possible poles

The numerator vanishes at -1 because the surviving term at exponent
zero integrates a periodic divergence. The same cancellation propagates
to every negative integer and every radial derivative. -/
noncomputable section
namespace Cue.AnglePoles
open Complex AngleSmooth AngleCubic AngleShift AngleEntire AngleRecover AngleJet
open Filter Set Torus
open scoped Topology ContDiff

def Nonpole (k : ℂ) := ∀ n : ℕ, k+1 ≠ -(n:ℂ)

theorem iff_scale (k : ℂ) : Nonpole k ↔ scale k ≠ 0 := by
  simp only [Nonpole,scale,ne_eq,inv_eq_zero,Gamma_eq_zero_iff,not_exists]

theorem right {k : ℂ} (hk : -1 < k.re) : Nonpole k := (iff_scale k).mpr (nz hk)

variable {R : ℝ → ℝ} {W : Weight} {k : ℂ}

theorem zero (h : Path R) (hw : Nice W) (t : ℝ) :
    E R W 0 t = integrate W t := by
  have he := congrFun (agree h hw (k := 0) (by norm_num)) t
  simpa only [continued,scale,zero_add,Gamma_one,inv_one,one_pow,one_mul,
    moment,pair,integrate,AnglePower.value,cpow_zero] using he

theorem minus_one (h : Path R) (hw : Nice W) (t : ℝ) : E R W (-1) t = 0 := by
  rw [AngleEntire.shift h hw,neg_add_cancel,zero_pow (by decide : 2 ≠ 0)]
  simp only [zero_mul,sub_zero,zero_add]
  rw [zero h (nb h (nd h hw))]
  exact div_zero (AngleField.V_nice h) (nd h hw) t

theorem vanish (h : Path R) (hw : Nice W) (t : ℝ) (n : ℕ) :
    E R W (-(n:ℂ)-1) t = 0 := by
  induction n generalizing W with
  | zero => simpa using minus_one h hw t
  | succ n ih =>
    rw [AngleEntire.shift h hw,show -((↑(n+1 : ℕ)):ℂ)-1+1 = -(n:ℂ)-1 by push_cast; ring,
      ih (na h (nc h hw)),ih (nb h (nc h hw)),ih (na h (nd h hw)),ih (nb h (nd h hw))]
    ring

theorem jet_zero (h : Path R) (hw : Nice W) (hk : ¬Nonpole k) (j : ℕ) (t : ℝ) :
    jet (E R W) j k t = 0 := by
  unfold Nonpole at hk
  push Not at hk
  obtain ⟨n,hn⟩ := hk
  have he : E R W k = fun _ => 0 := by
    rw [show k = -(n:ℂ)-1 by linear_combination hn]
    exact funext fun x => vanish h hw x n
  rw [jet,he]
  simp

theorem jet_formula (R : ℝ → ℝ) (W : Weight) (j : ℕ) (k : ℂ) (t : ℝ) :
    jet (continued R W) j k t = (scale k ^2)⁻¹ * jet (E R W) j k t :=
  iteratedDeriv_const_mul_field _ _

theorem mero (h : Path R) (hw : Nice W) (t : ℝ) (j : ℕ) :
    Meromorphic (fun z => jet (continued R W) j z t) := by
  simp only [jet_formula]
  intro z
  exact (((analytic z).pow 2).meromorphicAt.inv).mul
    (((AngleEntire.reg h hw z j).good j le_rfl).par t).meromorphicAt

theorem analytic_jet (h : Path R) (hw : Nice W) (hk : Nonpole k) (t : ℝ) (j : ℕ) :
    AnalyticAt ℂ (fun z => jet (continued R W) j z t) k :=
  ((AngleRecover.reg h hw ((iff_scale k).mp hk) j).good j le_rfl).par t

/-- Factor a zero of the reciprocal gamma function using only its functional
equation. The equality is global, and the quotient is a unit at the center. -/
theorem scale_factor (n : ℕ) (hn : k+1 = -(n:ℂ)) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D k ∧ D k ≠ 0 ∧ ∀ z, scale z = (z-k)*D z := by
  induction n generalizing k with
  | zero =>
    have hk : k+1 = 0 := by simpa using hn
    refine ⟨fun z => scale (z+1),
      (AngleEntire.analytic _).comp (analyticAt_id.add analyticAt_const),?_,?_⟩
    · exact nz (by rw [hk]; norm_num)
    · intro z
      rw [AngleEntire.next z]
      exact congrArg (fun u => u * scale (z+1)) (show z+1 = z-k by linear_combination hk)
  | succ n ih =>
    have ht : k+1 ≠ 0 := by
      rw [hn]
      exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    have hh : k+1+1 = -(n:ℂ) := by rw [hn,Nat.cast_succ]; ring
    obtain ⟨D,hd,hz,he⟩ := ih hh
    refine ⟨fun z => (z+1)*D (z+1),(analyticAt_id.add analyticAt_const).mul
      (hd.comp (f := fun z => z+1) (x := k) (analyticAt_id.add analyticAt_const)),mul_ne_zero ht hz,?_⟩
    intro z
    rw [AngleEntire.next z,he (z+1)]
    ring

/-- A single cancellation argument for all radial derivatives and for
integrals against compactly supported tests. -/
theorem remove_one {A : ℂ → ℂ} (ha : AnalyticAt ℂ A k) (hz : ¬ Nonpole k → A k = 0) :
    ∃ u, Endpoint.HasResidue (fun z => (scale z ^ 2)⁻¹ * A z) k u := by
  by_cases hk : Nonpole k
  · exact ⟨0,Endpoint.zero_residue
      ((((AngleEntire.analytic k).pow 2).inv (pow_ne_zero _ ((iff_scale k).mp hk))).mul ha)⟩
  have h₀ := hz hk
  unfold Nonpole at hk
  push Not at hk
  obtain ⟨n,hn⟩ := hk
  obtain ⟨D,hd,hd₀,he⟩ := scale_factor n hn
  obtain ⟨_,hp⟩ := ha
  have hu : AnalyticAt ℂ (dslope A k) k := hp.has_fpower_series_dslope_fslope.analyticAt
  refine ⟨_,fun z => dslope A k z / D z ^ 2,hu.div (hd.pow 2) (pow_ne_zero _ hd₀),rfl,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hd.continuousAt.eventually_ne hd₀)] with z h₁ h₂
  have hzk : z-k ≠ 0 := sub_ne_zero.mpr h₁
  have e := sub_smul_dslope A k z
  rw [smul_eq_mul,h₀,sub_zero] at e
  rw [he z,← show (z-k)*dslope A k z = A z from e]
  field_simp

theorem simple (h : Path R) (hw : Nice W) (k : ℂ) (t : ℝ) (j : ℕ) :
    ∃ u, Endpoint.HasResidue (fun z => jet (continued R W) j z t) k u := by
  simp only [jet_formula]
  exact remove_one (((AngleEntire.reg h hw k j).good j le_rfl).par t)
    (fun hk => jet_zero h hw hk j t)

end Cue.AnglePoles

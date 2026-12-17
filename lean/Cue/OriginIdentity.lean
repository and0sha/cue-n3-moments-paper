import Cue.OriginFlat
import Cue.OriginResidual

/-! # The power series represents the Weyl integral

First compare the two functions on large circles of parameters by
flat uniqueness. Only then apply the maximum principle to their
difference at a fixed physical radius. -/
noncomputable section
namespace Cue.OriginIdentity
open Complex Filter Set Metric OriginRadial OriginNormal OriginTaylor OriginRecurrence
  OriginSeries OriginPrimitive OriginFlat AnglePhysical
open scoped ContDiff Topology

def gap (k : ℂ) (j : ℕ) (x : ℝ) := powD (ray k) j x - powD (realF k) j x

variable {k : ℂ} {x R C s : ℝ}

theorem smooth_ray (h : Bounds k R C) (hx : x ∈ Icc 0 R) (j : ℕ) :
    ContDiffAt ℝ ∞ (powD (ray k) j) x :=
  smooth (regular (by rw [abs_of_nonneg hx.1];exact hx.2.trans_lt h.small) k) j

theorem smooth_series (h : Bounds k R C) (hx : x ∈ Icc 0 R) (j : ℕ) :
    ContDiffAt ℝ ∞ (powD (realF k) j) x :=
  smooth (OriginResidual.real_analytic h hx).contDiffAt j

theorem regularity (h : Bounds k R C) : Smooth (gap k) R :=
  fun j _ hx => (smooth_ray h hx j).sub (smooth_series h hx j)

theorem flat (h : Bounds k R C) : Flat (gap k) := by
  intro j n
  have hx : (0:ℝ) ∈ Icc 0 R := ⟨le_rfl,h.pos.le⟩
  have he : a (powD (ray k) j) n = a (powD (realF k) j) n := by
    rw [powers (smooth_zero k),powers (OriginResidual.real_analytic h hx).contDiffAt,
      coefficients,A]
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  unfold gap
  rw [iteratedDeriv_fun_sub (finite (smooth_ray h hx j) n) (finite (smooth_series h hx j) n),
    sub_eq_zero]
  exact (div_left_inj' hn).mp he

theorem system (h : Bounds k R C) : System (gap k) k R := by
  constructor
  · intro j x hx
    have ht : x ∈ Icc 0 R := ⟨hx.1.le,hx.2⟩
    unfold gap
    simp only [powD,D,
      deriv_fun_sub ((smooth_ray h ht j).differentiableAt (by simp))
        ((smooth_series h ht j).differentiableAt (by simp)),mul_sub]
  · intro x hx
    have ht : x ∈ Icc 0 R := ⟨hx.1.le,hx.2⟩
    unfold gap
    rw [h.equation hx.1 hx.2,OriginResidual.equation h ht,rhs]
    simp only [mul_sub,Finset.sum_sub_distrib]

theorem compare (h : Bounds k R C) (hx : x ∈ Icc 0 R) : ray k x = F k x :=
  sub_eq_zero.mp (vanishes h (system h) (regularity h) (flat h) hx)

theorem radial (k : ℂ) (hx : 0 ≤ x) (hx' : x < 1/3) : ray k x = F k x := by
  obtain ⟨R,hr,hR⟩ := exists_between hx'
  obtain ⟨T,C,hk,hT,hu⟩ := circle (hx.trans_lt hr) hR ‖k‖
  have hn : ‖(x:ℂ)‖ < 1/3 := by rwa [norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  have hd : Differentiable ℂ (fun w => ray w x - F w x) := by
    intro w
    have hf : AnalyticAt ℂ (fun z => ray z x) w := by
      simpa only [AngleJet.jet,iteratedDeriv_zero] using
        (AngleRegional.radial (OriginRadial.safe (by rwa [abs_of_nonneg hx]))).analytic w 0
    exact (hf.sub (parameter w hn)).differentiableAt
  have hh (w : ℂ) (hw : w ∈ sphere (0:ℂ) T) : ‖ray w x - F w x‖ ≤ 0 := by
    rw [compare (hu _ hw) ⟨hx,hr.le⟩,sub_self,norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (OriginDisk.maximum hT hd hh hk.le) (norm_nonneg _)))

theorem normalized (k : ℂ) (hs : 0 ≤ s) (hs' : s < 1/9) :
    H k s = main k s := by
  have hx : Real.sqrt s < 1/3 := (Real.sqrt_lt hs (by norm_num)).mpr (by linarith)
  have hn : ‖(Real.sqrt s:ℂ)‖ < 1/3 := by
    rwa [norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have he := OriginSeries.even k hn
  rw [← ofReal_pow,Real.sq_sqrt hs] at he
  exact he.trans (radial k (Real.sqrt_nonneg _) hx).symm

def extension (k z : ℂ) := (AngleEntire.scale k ^ 2)⁻¹ * H k z

theorem original (hk : -1 < k.re) (hs : 0 ≤ s) (hs' : s < 1/9) :
    extension k s = Physical.original k s := by
  rw [extension,normalized k hs hs']
  exact AnglePhysical.original (interior hs (by linarith) hs'.ne) hk

theorem holomorphic (hk : -1 < k.re) {z : ℂ} (hz : ‖z‖ < 1/9) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => extension p.1 p.2) (k,z) := by
  have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => AngleEntire.scale p.1) (k,z) :=
    AnalyticAt.comp (g := AngleEntire.scale) (f := fun p : ℂ × ℂ => p.1) (x := (k,z))
      (AngleEntire.analytic k) analyticAt_fst
  exact ((hs.pow 2).inv (pow_ne_zero _ (AngleEntire.nz hk))).mul (square_joint k hz)

end Cue.OriginIdentity

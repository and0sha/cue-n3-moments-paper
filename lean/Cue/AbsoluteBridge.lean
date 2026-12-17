import Cue.AbsoluteScale
import Cue.AbsoluteAnchor

/-! # Continuing a proportionality after clearing both denominators

The depth 26 is uniform on -6 < Re k < 0. The Mellin numerator at
this depth is holomorphic even at a collision of leading roots. -/
noncomputable section
namespace Cue.AbsoluteBridge
open Cone hiding D
open Complex Set Filter EdgeFactors EdgeResidue ResidueParameter AbsoluteForm
open AbsoluteScale FirstTransfer
open scoped Topology

variable {f : Face} {d k : ℂ}

def Proportional (f : Face) (d : ℂ) :=
  ∀ k ∈ domain, amplitude false f k = d * B f k

theorem proportional (f : Face) : ∃ d, Proportional f d := by
  obtain ⟨a,ha⟩ := NoZeroFinal.constant f (NoZeroStrip.clears f)
  refine ⟨a / AbsoluteScale.constant f,fun k hk => ?_⟩
  apply mul_left_cancel₀ (NoZeroTrig.analytic f hk).2
  apply mul_left_cancel₀ ((VerticalGamma.rate f).1.1 k hk.1).2
  change VerticalGamma.scale f k * NoZeroFinal.A f k = _
  rw [ha k hk,mul_left_comm (NoZeroTrig.T f k),mul_left_comm (VerticalGamma.scale f k),
    normalized f hk,div_mul_cancel₀ _ (cn f)]

def N (f : Face) (k : ℂ) := numerator false 26 k (root f k)
def D (f : Face) (k : ℂ) := tailProd f 26 k (root f k)

theorem room (f : Face) (hk : k ∈ strip) : 15 < (root f k).re + (26:ℕ) := by
  have hu := hk.2
  change k.re < 0 at hu
  cases f <;> norm_num [root,w₄,w₃,w₂] <;> linarith

theorem analyticN (f : Face) (hk : k ∈ strip) : AnalyticAt ℂ (N f) k :=
  FirstTransfer.num_k (diff_root f) hk _ (room f hk)

theorem cleared (h : Proportional f d) (hk : k ∈ strip) :
    N f k * Q f k = D f k * (d * P f k) := by
  have hl : AnalyticOnNhd ℂ (fun x => N f x * Q f x) strip :=
    fun x hx => (analyticN f hx).mul ((analyticQ f).analyticAt x)
  have hr : AnalyticOnNhd ℂ (fun x => D f x * (d * P f x)) strip :=
    fun x _ => ((diff_k f 26).analyticAt x).mul (analyticAt_const.mul ((analyticP f).analyticAt x))
  let a : ℂ := -1/2+I
  have ha : a ∈ strip := by norm_num [strip,a]
  refine hl.eqOn_of_preconnected_of_eventuallyEq hr FirstTransfer.connected ha ?_ hk
  have hs : IsOpen strip :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  filter_upwards [PrincipalRatios.opened (k := a) ⟨by norm_num [a],off_axis (by norm_num [a])⟩,
    hs.mem_nhds ha] with x hx hx'
  have he := h x hx
  have hn : 0 < (root f x).re + (26:ℕ) := lt_trans (by norm_num) (room f hx')
  rw [amp_eq false hx.1 hn (EdgeFactors.nonzero f _ hx),answer,B,
    ← mul_div_assoc,div_eq_div_iff (EdgeFactors.nonzero _ _ hx) (Q_ne _ hx)] at he
  exact he.trans (mul_comm _ _)

end Cue.AbsoluteBridge

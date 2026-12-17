import Cue.OriginTaylor

/-! # The triangular recurrence for radial jets -/
noncomputable section
namespace Cue.OriginRecurrence
open Complex Filter Set OriginRadial OriginNormal OriginTaylor AnglePhysical
open scoped ContDiff Topology

def A (k : ℂ) (n : ℕ) := a (ray k) n
def rhs (k : ℂ) (f : ℝ → ℂ) (x : ℝ) :=
  ∑ j ∈ Finset.range 6, B k j x * powD f j x

def convolution (k : ℂ) (c : ℕ → ℂ) (j n : ℕ) :=
  ∑ l ∈ Finset.range (n+1), b (B k j) l * (((↑(n-l):ℂ)/2)^j * c (n-l))

variable {R C : ℝ} {k : ℂ} {f : ℝ → ℂ}

theorem smooth_zero (k : ℂ) : ContDiffAt ℝ ∞ (ray k) 0 :=
  regular (by norm_num) k

theorem entire (k : ℂ) (n : ℕ) : AnalyticAt ℂ (fun z => A z n) k :=
  ((AngleRegional.radial OriginEven.safe).analytic k n).div analyticAt_const
    (by exact_mod_cast (Nat.factorial_ne_zero n))

theorem odd (k : ℂ) {n : ℕ} (hn : Odd n) : A k n = 0 := by
  rw [A,a,OriginEven.odd k hn,zero_div]

theorem analytic (h : Bounds k R C) (j : ℕ) : AnalyticAt ℝ (fun x : ℝ => B k j x) 0 :=
  OriginTaylor.restrict (h.hol j (by simpa using h.pos.le))

theorem smooth_rhs (h : Bounds k R C) (hf : ContDiffAt ℝ ∞ f 0) :
    ContDiffAt ℝ ∞ (rhs k f) 0 :=
  ContDiffAt.sum (f := fun j (x : ℝ) => B k j x * powD f j x)
    fun j _ => (analytic h j).contDiffAt.mul (smooth hf j)

theorem taylor (h : Bounds k R C) (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) :
    a (rhs k f) n = ∑ j ∈ Finset.range 6, convolution k (a f) j n := by
  have hs (j : ℕ) := (show ContDiffAt ℝ ∞ (fun x : ℝ => B k j x) 0 from
    (analytic h j).contDiffAt)
  rw [show rhs k f = (fun x : ℝ => ∑ j ∈ Finset.range 6, B k j x * powD f j x) from rfl,
    OriginTaylor.sum (h := fun j (x : ℝ) => B k j x * powD f j x) (fun j _ => (hs j).mul (smooth hf j))]
  apply Finset.sum_congr rfl
  intro j _
  have hz := h.hol j (z := 0) (by simpa using h.pos.le)
  rw [product (hs j) (smooth hf j)]
  simp only [OriginTaylor.trace hz,powers hf,convolution]

theorem recurrence (h : Bounds k R C) (n : ℕ) :
    ((n:ℂ)/2)^6 * A k n = ∑ j ∈ Finset.range 6, convolution k (A k) j n := by
  have he : EqOn (powD (ray k) 6) (rhs k (ray k)) (Ioo 0 R) :=
    fun _ hr => h.equation hr.1 hr.2.le
  have hf := smooth_zero k
  exact (powers hf 6 n).symm.trans ((right (smooth hf 6)
    (smooth_rhs h hf) h.pos he n).trans (taylor h hf n))

end Cue.OriginRecurrence

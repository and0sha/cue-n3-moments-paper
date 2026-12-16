import Cue.IContMeas

/-! # Uniform estimates including all exceptional w

The rising factorial clears the endpoint poles. After clearing, a single
expansion and bound hold on a compact set even when it meets the lattice.
-/
noncomputable section
namespace Cue.IContClear

open IContBase IContSplit IContActual IContNear IContExpansion IContDecomp InnerFactor
open Set Filter Mellin MeasureTheory
open scoped Topology ContDiff

def rise (m : ℕ) (w : ℂ) := ∏ j ∈ Finset.range m, (w+j)
def A (m : ℕ) (R : Y → ℂ) (q : ℝ) (b : Z) (w : ℂ) :=
  (-1:ℂ)^m * value (D^[m] R) q b (w+m)
def B (m : ℕ) (R : Y → ℂ) (j : ℕ) (b : Z) (w : ℂ) :=
  (-1:ℂ)^m * coef (D^[m] R) j b (w+m)

variable {K V : Set ℂ} {R : Y → ℂ} {H : Envelope} {σ : ℝ} {k : ℂ}

theorem diff (m : ℕ) : Differentiable ℂ (rise m) := by
  unfold rise
  fun_prop

theorem rise_succ (m : ℕ) (w : ℂ) : rise (m+1) w = rise m (w+1) * w := by
  rw [rise, Finset.prod_range_succ',rise]
  simp only [Nat.cast_zero,add_zero,Nat.cast_succ,add_assoc,add_comm (1:ℂ)]

theorem gd (h : Good R) (m : ℕ) : Good (D^[m] R) := by
  induction m with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.d

theorem near_eq (h : Good R) (m : ℕ) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params, ∀ w : ℂ, IContExpansion.regular w →
      A m R q b w = rise m w * value R q b w ∧
      ∀ j, B m R j b w = rise m w * coeff m R j b w := by
  induction m generalizing R with
  | zero => exact Eventually.of_forall fun q b _ w _ => by simp [A,B,rise,coeff]
  | succ n ih =>
    filter_upwards [ih h.d,h.parts] with q hq he
    intro b hb w hw
    have hn : w ≠ 0 := by simpa using hw 0
    have hw' : IContExpansion.regular (w+1) := fun j => by
      simpa only [Nat.cast_succ,add_assoc,add_comm (1:ℂ)] using hw (j+1)
    obtain ⟨ha,hb'⟩ := hq b hb (w+1) hw'
    rw [rise_succ]
    have hs : w + ((n+1:ℕ):ℂ) = w + 1 + n := by push_cast; ring
    constructor
    · rw [A,Function.iterate_succ_apply,hs,pow_succ,mul_neg_one,neg_mul,
        ← A, ha, he b hb w]
      field_simp
    intro j
    rw [B,Function.iterate_succ_apply,hs,pow_succ,mul_neg_one,neg_mul,
      ← B,hb' j,coeff]
    field_simp

def F (H : Envelope) (σ : ℝ) (k : ℂ) (m : ℕ) (q : ℝ) (b : Z) (w : ℂ) :=
  A m (trunc H σ k) q b w + rise m w * bare (far m H) σ k q b (w+m)
def G (H : Envelope) (σ : ℝ) (k : ℂ) (m j : ℕ) (b : Z) (w : ℂ) :=
  B m (trunc H σ k) j b w + rise m w * InnerExpansion.coefficient (far m H) σ k (w+m) b j

theorem agree (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (k : ℂ) (m : ℕ) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params, ∀ w : ℂ, IContExpansion.regular w →
      F H σ k m q b w = rise m w * ac H σ k q b w ∧
      ∀ j, G H σ k m j b w = rise m w * expansion H σ k m j b w := by
  filter_upwards [near_eq (IContNear.good hH hs k) m] with q hq
  intro b hb w hw
  obtain ⟨h₁,h₂⟩ := hq b hb w hw
  rw [decompose h σ k q hb w m,F,h₁,mul_add]
  exact ⟨rfl,fun j => by rw [G,h₂,expansion,mul_add]⟩

theorem uniform (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) (hK : IsCompact K) (m : ℕ)
    (hp : ∀ w ∈ K, 0 < w.re + m) :
    Uniform K (F H σ k m) (G H σ k m) := by
  have hc : IsCompact ((fun w : ℂ => w + m) '' K) :=
    hK.image (continuous_id.add continuous_const)
  have hp' : ∀ z ∈ (fun w : ℂ => w + m) '' K, 0 < z.re := by
    rintro _ ⟨w,hw,rfl⟩
    simpa using hp w hw
  obtain ⟨P,hP⟩ := hK.exists_bound_of_continuousOn (diff m).continuous.continuousOn
  intro N
  obtain ⟨C,hC,h₁⟩ := IContExpansion.uniform (gd (IContNear.good hH hs k) m) hc hp' N
  obtain ⟨E,hE,h₂⟩ := original (smooth_far m hH) (support_far m h) hs hk hK m hp N
  refine ⟨C+max P 0*E,by positivity,?_⟩
  filter_upwards [h₁,h₂] with q hq hq'
  intro b hb w hw
  simp only [F,G,A,B,mul_add,Finset.sum_add_distrib]
  have Hsum (c : ℂ) (g : ℕ → ℂ) : (∑ j ∈ Finset.range N, (q:ℂ)^j * (c*g j)) =
      c * ∑ j ∈ Finset.range N, (q:ℂ)^j * g j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [Hsum _ (fun j => coef _ j b _),Hsum _ (fun j => InnerExpansion.coefficient _ _ _ _ _ j),
    add_sub_add_comm,← mul_sub,← mul_sub,add_mul,mul_assoc (max P 0)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact hq b hb (w+m) (mem_image_of_mem _ hw)
  rw [norm_mul]
  exact mul_le_mul ((hP w hw).trans (le_max_left _ _)) (hq' b hb w hw)
    (norm_nonneg _) (le_max_right _ _)

end Cue.IContClear

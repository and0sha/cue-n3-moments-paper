import Cue.OrdLift
import Cue.EdgeParams

/-! # A punctured interval of ordinary points, uniform in the parameter -/
noncomputable section
namespace Cue.BasisLead
open EdgeData OrdBase Filter Set
open scoped Topology

def leading (s : ℝ) (k : ℂ) := lead k 6 + ((s:ℂ)-1)*ev k s (tail 6)

theorem sw {H : ℂ → ℝ → ℂ} (h : Continuous (fun p : ℂ × ℝ => H p.1 p.2)) :
    Continuous (fun p : ℝ × ℂ => H p.2 p.1) := h.comp continuous_swap

theorem cont (f : Poly) : Continuous (fun p : ℝ × ℂ =>
    lead p.2 6 + ((p.1:ℂ)-1)*ev p.2 p.1 f) := by
  have he : Continuous (fun p : ℂ × ℝ => ev p.1 p.2 f) := (EdgeParams.ev_good f).joint
  have hj : Continuous (fun p : ℝ × ℂ => ev p.2 p.1 f) :=
    sw (H := fun z s => ev z s f) he
  have h₁ : Continuous (fun p : ℝ × ℂ => lead p.2 6) :=
    (EdgeParams.lead_good 6).continuous.comp continuous_snd
  have h₂ : Continuous (fun p : ℝ × ℂ => ((p.1:ℂ)-1)) := by fun_prop
  exact h₁.add (h₂.mul hj)

theorem joint : Continuous (fun p : ℝ × ℂ => leading p.1 p.2) := cont (tail 6)

theorem special {k : ℂ} (hk : -1 < k.re) : leading 1 k ≠ 0 := by
  simp [leading,lead,c]
  all_goals repeat' constructor
  all_goals intro h; have he := congrArg Complex.re h;norm_num at he; linarith

theorem factor {s : ℝ} {k : ℂ} (hs : 0 < s) (hn : s ≠ 1)
    (hd : leading s k ≠ 0) : q k 6 s ≠ 0 := by
  rw [OrdStir.top]
  refine mul_ne_zero ?_ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
  have h := coeff k s 6 (by decide)
  intro he
  rw [he,zero_mul] at h
  exact (mul_ne_zero (pow_ne_zero 6 (sub_ne_zero.mpr (show (s:ℂ) ≠ 1 by exact_mod_cast hn))) hd)
    h.symm

theorem both {K : Set ℂ} (hc : IsCompact K) (hk : ∀ k ∈ K, -1 < k.re) :
    ∀ᶠ s : ℝ in 𝓝[≠] (1:ℝ), ∀ k ∈ K, q k 6 s ≠ 0 := by
  have h : ∀ᶠ s : ℝ in 𝓝 (1:ℝ), ∀ k ∈ K, leading s k ≠ 0 :=
    hc.eventually_forall_of_forall_eventually fun k h =>
      (joint.tendsto (1,k)).eventually (eventually_ne_nhds (special (hk _ h)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with s hs ht hp k hK
  exact factor hp hs (ht k hK)

theorem uniform {K : Set ℂ} (hc : IsCompact K) (hk : ∀ k ∈ K, -1 < k.re) :
    ∀ᶠ s : ℝ in 𝓝[<] (1:ℝ), ∀ k ∈ K, q k 6 s ≠ 0 :=
  (both hc hk).filter_mono (nhdsWithin_mono _ fun _ h => (show _ < (1:ℝ) from h).ne)

theorem point_of_c_ne {k : ℂ} (hk : c k ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] (1:ℝ), q k 6 s ≠ 0 := by
  have hn : leading 1 k ≠ 0 := by
    rw [leading,Complex.ofReal_one,sub_self,zero_mul,add_zero,lead]
    exact mul_ne_zero (by norm_num) hk
  have hc : Continuous (fun s : ℝ => leading s k) :=
    joint.comp (f := fun s : ℝ => (s,k)) (continuous_id.prodMk continuous_const)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((hc.tendsto 1).eventually (eventually_ne_nhds hn)),mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with s hs ht hp
  exact factor (k := k) (s := s) hp hs ht

theorem point {k : ℂ} (hk : -1 < k.re) : ∀ᶠ s : ℝ in 𝓝[≠] (1:ℝ), q k 6 s ≠ 0 :=
  (both (isCompact_singleton (x := k)) (by simpa)).mono fun _ h => h k rfl

theorem left {k : ℂ} (hk : -1 < k.re) : ∀ᶠ s : ℝ in 𝓝[<] (1:ℝ), q k 6 s ≠ 0 :=
  (point hk).filter_mono (nhdsWithin_mono _ fun _ h => (show _ < (1:ℝ) from h).ne)

end Cue.BasisLead

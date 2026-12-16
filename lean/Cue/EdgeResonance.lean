import Cue.EdgeRatios

/-!
# Meromorphic dependence through resonant parameters

In the original half-plane the finite indicial denominator may
vanish at the parameter of interest. Its zeros are isolated. The
unrestricted amplitude therefore defines a meromorphic germ, whose
value at the center need not be the residue of a simple pole.
-/
noncomputable section
namespace Cue.EdgeResonance
open Filter Complex Cone ResidueParameter EdgeFactors EdgeResidue ResidueWindow
open scoped Topology Real

variable {k z : ℂ}

theorem isolated (f : Face) (n : ℕ) (k : ℂ) :
    ∀ᶠ x in 𝓝[≠] k, tailProd f n x (root f x) ≠ 0 := by
  let g := fun x => tailProd f n x (root f x)
  have ha : AnalyticOnNhd ℂ g Set.univ := fun x _ => (diff_k f n).analyticAt x
  refine ((diff_k f n).analyticAt k).meromorphicAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  have he : g =ᶠ[𝓝 k] (fun _ => 0) :=
    (ha k (Set.mem_univ _)).frequently_zero_iff_eventually_zero.mp h.frequently
  exact nonzero f n (show I ∈ domain from ⟨by simp,off_axis (by simp)⟩)
    (ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      isPreconnected_univ (Set.mem_univ _) he (Set.mem_univ I))

theorem meromorphic (i : Bool) (f : Face) :
    MeromorphicOn (amplitude i f) (region (-1)) := by
  intro k hk
  obtain ⟨n,hm⟩ := exists_nat_gt (-(root f k).re)
  have hn : 0 < (root f k).re + n := by linarith
  have h : MeromorphicAt (answer i f n) k :=
    (numerator_k i hk hn).meromorphicAt.div ((diff_k f n).analyticAt k).meromorphicAt
  apply h.congr
  have hp : ∀ᶠ w in 𝓝 k, 0 < (root f w).re + n :=
    (isOpen_lt continuous_const ((Complex.continuous_re.comp
      (diff_root f).continuous).add continuous_const)).mem_nhds hn
  filter_upwards [mem_nhdsWithin_of_mem_nhds hp,isolated f n k,
    mem_nhdsWithin_of_mem_nhds ((open_region (-1)).mem_nhds hk)] with w hw h₁ h₂
  exact (amp_eq i h₂ hw h₁).symm

def ratio (f : Face) (k : ℂ) := amplitude true f k / amplitude false f k

theorem ratio_meromorphic (f : Face) : MeromorphicOn (ratio f) (region (-1)) :=
  fun x hx => (meromorphic true f x hx).div (meromorphic false f x hx)

theorem first_ne (hk : -1 < k.re) : ∀ᶠ x in 𝓝[≠] k, amplitude false .triple x ≠ 0 := by
  obtain ⟨y,hy,he⟩ := FirstNonzero.exists_ne
  have hm := meromorphic false .triple
  refine (hm k hk).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro hh
  let G := fun x => if x = k then amplitude false .triple k else 0
  have hg (x : ℂ) : G =ᶠ[𝓝[≠] x] (fun _ => 0) := by
    by_cases hx : x = k
    · subst x
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact if_neg ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_id.eventually_ne hx)] with a ha
    exact if_neg ha
  have hG : MeromorphicOn G (region (-1)) := fun x _ =>
    (show AnalyticAt ℂ (fun _ => (0:ℂ)) x from analyticAt_const).meromorphicAt.congr (hg x).symm
  have hs : amplitude false .triple =ᶠ[𝓝 k] G := by
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨{a | a = k ∨ amplitude false .triple a = 0},?_,?_⟩
    · rw [eventually_nhdsWithin_iff] at hh
      filter_upwards [hh] with a ha
      exact or_iff_not_imp_left.mpr fun hn => ha hn
    · intro a ha
      unfold G
      split
      · rename_i ha;rw [ha]
      · rename_i hn; exact Or.resolve_left ha hn
  have hu := (continue_on (connected_region (-1)) hm hG hk hs (show y ∈ region (-1) from hy.1)).trans (hg y)
  have hz : amplitude false .triple =ᶠ[𝓝 y] (fun _ => 0) :=
    (varies false .triple y hy).frequently_zero_iff_eventually_zero.mp hu.frequently
  exact he hz.eq_of_nhds

theorem ratios (h : EdgeRatios.Samples z) (hk : -1 < k.re) :
    (∀ᶠ x in 𝓝[≠] k, ratio .triple x = 1) ∧
    (∀ᶠ x in 𝓝[≠] k, ratio .radial x = 2 * cos (π*x)) ∧
    (∀ᶠ x in 𝓝[≠] k, ratio .pair x = -cot (π*x)) := by
  have hi : I ∈ region (-1) := by simp [region]
  have he : ∀ᶠ x in 𝓝 I, ratio .radial x = 2*cos (π*x) ∧
      ratio .pair x = -cot (π*x) ∧ amplitude true .triple x = amplitude false .triple x := by
    filter_upwards [(open_region (-1)).mem_nhds hi,
      continuous_im.continuousAt.eventually_ne (show I.im ≠ 0 by simp)] with x hx hn
    obtain ⟨ht,_,_,hr,hp⟩ := EdgeRatios.scaled_ratios h ⟨hx,off_axis hn⟩
    exact ⟨hr,hp,ht⟩
  have ht := continue_on (connected_region (-1)) (meromorphic true .triple)
    (meromorphic false .triple) hi (he.mono fun _ h => h.2.2) (show k ∈ region (-1) from hk)
  refine ⟨?_,continue_on (connected_region (-1)) (ratio_meromorphic .radial)
    ResidueContinuation.cosine.meromorphicOn hi (he.mono fun _ h => h.1) hk,
    continue_on (connected_region (-1)) (ratio_meromorphic .pair)
    ResidueContinuation.cotangent.meromorphicOn hi (he.mono fun _ h => h.2.1) hk⟩
  filter_upwards [ht,first_ne hk] with x hx hn
  rw [ratio,hx,div_self hn]

end Cue.EdgeResonance

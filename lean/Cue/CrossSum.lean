import Cue.CrossZero

/-! # Difference quotients of the signed Mellin transform at zero -/
noncomputable section
namespace Cue.CrossSum
open Filter Metric EdgeFactors EdgeResidue PrincipalPart CrossParam CrossCircle
open scoped Topology

variable {f : Face} {j : ℕ} {R : ℝ} {z : ℂ}

def Q (f : Face) (j : ℕ) (z w : ℂ) :=
  M true f (j+1) z w + M false f (j+1) z w

theorem zero (hp : root f 0 = -↑j) (hj : 0 < j) (hr : 0 < R)
    (hd : ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) 0 w ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (-↑j) ∧ G (-↑j) = 0 ∧ Q f j 0 =ᶠ[𝓝[≠] (-↑j)] G := by
  obtain ⟨a,ha,h₀,he⟩ := CrossZero.no_pole true j hj
  obtain ⟨b,hb,h₁,he'⟩ := CrossZero.no_pole false j hj
  have hk : -1 < (0:ℂ).re := by norm_num
  refine ⟨fun w => a w + b w,ha.add hb,by simp [h₀,h₁],?_⟩
  filter_upwards [CrossCenter.formula hk hd hr true,CrossCenter.formula hk hd hr false,
    he,he'] with w hw hw' hz hz'
  rw [Q,hw,hw',hp,hz,hz']

theorem regular (hz : z ∈ ResidueParameter.domain) (hr : 0 < R) (hs : (-1:ℂ)^j = -1)
    (hd : ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) z w ≠ 0) :
    Regular (-↑j) (Q f j z) := by
  have h := CrossCompare.clears (E := fun _ => -1) hz analyticAt_const hs.symm hr hd
  have he : Q f j z = CrossCompare.Q f (j+1) (fun _ => -1) z := by
    funext w
    simp only [Q,CrossCompare.Q,M,neg_one_mul,sub_neg_eq_add,add_div]
  rwa [he]

theorem analytic {w : ℂ} (hz : -1 < z.re) (h : 0 < w.re + ((j+1:ℕ):ℝ))
    (hd : tailProd f (j+1) z w ≠ 0) :
    AnalyticAt ℂ (Q f j z) w := by
  have h' (i : Bool) : AnalyticAt ℂ (M i f (j+1) z) w :=
    (numerator_w i hz h).div ((diff_w _ _ z).analyticAt w) hd
  exact (h' true).add (h' false)

theorem uniform (hr : 0 < R) (hu : R ≤ 1/2)
    (hd : ∀ᶠ z in 𝓝 (0:ℂ), ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) z w ≠ 0) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ w ∈ sphere (-(j:ℂ)) R,
      ‖(Q f j z w - Q f j 0 w)/(z-0)‖ ≤ B := by
  have hk : -1 < (0:ℂ).re := by norm_num
  obtain ⟨B,hB⟩ := CrossParam.uniform true hk hr hu hd
  obtain ⟨C,hC⟩ := CrossParam.uniform false hk hr hu hd
  refine ⟨B+C,?_⟩
  filter_upwards [hB,hC] with z hb hc w hw
  rw [Q,Q,add_sub_add_comm,add_div]
  exact (norm_add_le _ _).trans (add_le_add (hb _ hw) (hc _ hw))

theorem difference (h₁ : Regular (-↑j) (Q f j z)) (h₂ : Regular (-↑j) (Q f j 0)) :
    Regular (-↑j) (fun w => (Q f j z w - Q f j 0 w)/(z-0)) := by
  obtain ⟨a,ha,he⟩ := h₁
  obtain ⟨b,hb,he'⟩ := h₂
  refine ⟨fun w => (a w - b w)/(z-0),(ha.sub hb).div_const,?_⟩
  filter_upwards [he,he'] with w hw hw'
  rw [hw,hw']

theorem estimate (hz : z ∈ ResidueParameter.domain)
    (h₀ : Regular (-↑j) (Q f j 0)) (hs : (-1:ℂ)^j = -1)
    (hr : 0 < R) (hu : R ≤ 1/2)
    (hd : ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) 0 w ≠ 0)
    (hD : ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) z w ≠ 0)
    {B : ℝ} (hb : ∀ w ∈ sphere (-(j:ℂ)) R, ‖(Q f j z w - Q f j 0 w)/(z-0)‖ ≤ B)
    (hw : root f z ∈ closedBall (-(j:ℂ)) R) (hn : root f z ≠ -↑j) :
    ‖(Q f j z (root f z) - Q f j 0 (root f z))/(z-0)‖ ≤ B := by
  have h := difference (f := f) (j := j) (z := z) (regular hz hr hs hD) h₀
  refine maximum (F := fun w => (Q f j z w - Q f j 0 w)/(z-0)) hr h ?_ hb hw hn
  intro w hw' hn'
  have h' := CrossCompare.half (closedBall_subset_closedBall hu hw')
  have h₁ := analytic hz.1 h' (hD _ hw' hn')
  have h₂ := analytic (z := 0) (by norm_num) h' (hd _ hw' hn')
  exact (h₁.sub h₂).div_const

theorem extends_zero (hp : root f 0 = -↑j) (hj : 0 < j) (hs : (-1:ℂ)^j = -1)
    (hr : 0 < R) (hu : R ≤ 1/2)
    (hd : ∀ᶠ z in 𝓝 (0:ℂ), ∀ w ∈ closedBall (-(j:ℂ)) R, w ≠ -↑j → tailProd f (j+1) z w ≠ 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧
      (fun z => amplitude true f z + amplitude false f z) =ᶠ[𝓝[≠] 0] F := by
  have hk : -1 < (0:ℂ).re := by norm_num
  obtain ⟨G,hG,h₀,he⟩ := zero hp hj hr hd.self_of_nhds
  obtain ⟨B,hB⟩ := uniform hr hu hd
  have hG' : AnalyticAt ℂ G (root f 0) := hp.symm ▸ hG
  have ha : AnalyticAt ℂ (fun z => G (root f z)) 0 := hG'.comp ((diff_root f).analyticAt _)
  let D (z : ℂ) := (amplitude true f z + amplitude false f z - G (root f z))/(z-0)
  have hm : MeromorphicAt D 0 :=
    (((EdgeResonance.meromorphic true f 0 hk).add
      (EdgeResonance.meromorphic false f 0 hk)).sub ha.meromorphicAt).div
        ((analyticAt_id.sub analyticAt_const).meromorphicAt)
  have hlim : ∀ᶠ z in 𝓝 (0:ℂ), root f z ∈ closedBall (-(j:ℂ)) R ∧
      (root f z ≠ -↑j → Q f j 0 (root f z) = G (root f z)) := by
    have ht : Tendsto (root f) (𝓝 0) (𝓝 (-↑j)) := by
      rw [← hp]
      exact (diff_root f).continuous.tendsto _
    exact ht.eventually ((eventually_mem_set.mpr (closedBall_mem_nhds _ hr)).and
      (eventually_nhdsWithin_iff.mp he))
  have hb : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖D z‖ ≤ B := by
    filter_upwards [CrossBasic.nearby hk,hB,mem_nhdsWithin_of_mem_nhds (hd.and hlim)]
      with z hz hb' hx
    obtain ⟨hD,hw,hg⟩ := hx
    have hn : root f z ≠ -↑j := fun e => (avoids f hz.2 j).1 (by rw [e,neg_add_cancel])
    have hv : amplitude true f z + amplitude false f z = Q f j z (root f z) := by
      have h' := CrossCompare.half (closedBall_subset_closedBall hu hw)
      rw [amp_eq true hz.1 h' (nonzero f _ hz),amp_eq false hz.1 h' (nonzero f _ hz)]
      rfl
    unfold D
    rw [hv,← hg hn]
    exact estimate hz ⟨G,hG,he⟩ hs hr hu hd.self_of_nhds hD hb' hw hn
  obtain ⟨H,hH,he'⟩ := CrossBasic.removable hm ⟨B,hb⟩
  refine ⟨fun z => (z-0)*H z + G (root f z),
    ((analyticAt_id.sub analyticAt_const).mul hH).add ha,by simp [hp,h₀],?_⟩
  filter_upwards [he',self_mem_nhdsWithin] with z hz hn
  rw [← hz]
  unfold D
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hn),sub_add_cancel]

end Cue.CrossSum

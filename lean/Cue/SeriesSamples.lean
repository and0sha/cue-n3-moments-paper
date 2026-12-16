import Cue.PrincipalCharts

/-! # Five independent integral identities instead of six pole tests

The exterior triple coefficient fixes the free normalization. Seven
Mellin shifts place each numerator in the domain of absolute convergence
throughout the small strip. Different identities can be checked on
different accumulating sequences. -/
noncomputable section
namespace Cue.SeriesSamples
open Filter ResidueNormalized ResidueParameter EdgeFactors EdgeResidue MeasureTheory
open scoped Topology

variable {k z : ℂ} {P : ℂ → Prop}

def Narrow (k : ℂ) := k ∈ domain ∧ k.re < -3/4

def OnStrip (P : ℂ → Prop) := ∃ z, Narrow z ∧ ∃ᶠ k in 𝓝[≠] z, Narrow k ∧ P k

theorem OnStrip.iff_seq : OnStrip P ↔ ∃ z, Narrow z ∧ ∃ u : ℕ → ℂ,
    Tendsto u atTop (𝓝[≠] z) ∧ ∀ n, Narrow (u n) ∧ P (u n) := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z,hz,exists_seq_forall_of_frequently h⟩
  rintro ⟨z,hz,u,hu,h⟩
  exact ⟨z,hz,hu.frequently (Eventually.of_forall h).frequently⟩

def N (i : Bool) (f : Face) (k : ℂ) := numerator i 6 k (root f k)

def D (f : Face) (k : ℂ) := tailProd f 6 k (root f k)

def Five :=
  OnStrip (fun k => N true .triple k = N false .triple k) ∧
  (∀ i : Bool, OnStrip (fun k => N i .radial k = D .radial k * radialValue i k)) ∧
  (∀ i : Bool, OnStrip (fun k => N i .pair k = D .pair k * pairValue i k))

theorem shifted (f : Face) (hk : Narrow k) : 0 < (root f k).re + ((6:ℕ):ℝ) := by
  cases f <;> norm_num [root,Cone.w₄,Cone.w₃,Cone.w₂] <;> linarith [hk.2]

def integrand (i : Bool) (f : Face) (k : ℂ) (s : ℝ) :=
  let u := root f k - 1 + (((6:ℕ)+1:ℕ):ℂ)
  let F := (EdgeRec.next k)^[6+1] (EdgeMellin.profile i)
  Physical.original k s * (EdgeTranspose.weight (ResiduePhysical.sign i) u s * F.val u s)

theorem integral (i : Bool) (f : Face) (hk : Narrow k) :
    IntegrableOn (integrand i f k) (EdgeWeak.I i) ∧
      N i f k = ∫ s in EdgeWeak.I i, integrand i f k s := by
  let F := (EdgeRec.next k)^[6+1] (EdgeMellin.profile i)
  have hz : 0 < (root f k - 1 + (((6:ℕ)+1:ℕ):ℂ)).re := by
    have hh := shifted f hk
    norm_num at hh ⊢
    linarith
  exact ⟨EdgeRec.integrable hk.1.1 hz (F.property.1.radial _).continuous i,rfl⟩

theorem ne (f : Face) (hk : k ∈ domain) : D f k ≠ 0 := nonzero f 6 hk

theorem eq (i : Bool) (f : Face) (hk : Narrow k) :
    N i f k = D f k * amplitude i f k := by
  rw [amp_eq i hk.1.1 (shifted f hk) (ne f hk.1),answer,D,N,
    mul_div_cancel₀ _ (nonzero f 6 hk.1)]

theorem accumulation : ∃ z, Narrow z ∧ ∀ᶠ k in 𝓝[≠] z, Narrow k := by
  let z := (-7/8 : ℂ) + Complex.I
  have a : -1 < z.re := by norm_num [z]
  have b : z.re < -3/4 := by norm_num [z]
  have c : z.im ≠ 0 := by norm_num [z]
  refine ⟨z,⟨⟨a,off_axis c⟩,b⟩,?_⟩
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds a,
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds b,
    Complex.continuous_im.continuousAt.eventually_ne c] with x hx hy hz
  exact ⟨⟨hx,off_axis hz⟩,hy⟩

theorem of_all (h : ∀ k, Narrow k → P k) : OnStrip P := by
  obtain ⟨z,hz,he⟩ := accumulation
  exact ⟨z,hz,(he.mono fun x hx => ⟨hx,h x hx⟩).frequently⟩

theorem propagate {F G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F domain)
    (hg : AnalyticOnNhd ℂ G domain) (h : OnStrip P)
    (he : ∀ z, Narrow z → P z → F z = G z) (hk : k ∈ domain) : F k = G k := by
  obtain ⟨z,hz,hp⟩ := h
  exact hf.eqOn_of_preconnected_of_frequently_eq hg connected hz.1
    (hp.mono (fun x hx => he x hx.1 hx.2)) hk

theorem every (h : Five) (hk : k ∈ domain) (i : Bool) (f : Face) :
    amplitude i f k = PrincipalCharts.expected i k (amplitude false .triple k) f := by
  cases f with
  | triple =>
    cases i
    · rfl
    refine propagate (varies true .triple) (varies false .triple) h.1 ?_ hk
    intro x hx he
    rw [eq true .triple hx,eq false .triple hx] at he
    exact mul_left_cancel₀ (ne _ hx.1) he
  | radial =>
    refine propagate (varies i .radial) (radial_analytic i) (h.2.1 i) ?_ hk
    intro x hx he
    rw [eq i .radial hx] at he
    exact mul_left_cancel₀ (ne _ hx.1) he
  | pair =>
    refine propagate (varies i .pair) (pair_analytic i) (h.2.2 i) ?_ hk
    intro x hx he
    rw [eq i .pair hx] at he
    exact mul_left_cancel₀ (ne _ hx.1) he

theorem iff_samples : Five ↔ ∃ z, EdgeRatios.Samples z := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := accumulation
    refine ⟨z,hz.1,he.frequently.mono ?_⟩
    intro x hx
    exact ⟨hx.1,0,1,0,amplitude false .triple x,zero_lt_one,
      (PrincipalCharts.every zero_lt_one hx.1).mpr (every h hx.1)⟩
  rintro ⟨z,h⟩
  refine ⟨of_all ?_,fun i => of_all ?_,fun i => of_all ?_⟩
  · intro x hx
    rw [eq true .triple hx,eq false .triple hx,(EdgeRatios.comparison h hx.1).1]
  · intro x hx
    obtain ⟨_,a,b,_⟩ := EdgeRatios.comparison h hx.1
    rw [eq i .radial hx]
    cases i <;> simp [a,b]
  · intro x hx
    obtain ⟨_,_,_,a,b⟩ := EdgeRatios.comparison h hx.1
    rw [eq i .pair hx]
    cases i <;> simp [a,b]

end Cue.SeriesSamples

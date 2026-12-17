import Cue.ExteriorStatic

/-! # Order bounds for the actual exterior Mellin transform

At every point at most three negative Laurent coefficients can survive.
In the open right half-plane at most two can survive. -/
noncomputable section
namespace Cue.ExteriorMaximum
open Complex Filter Set ExteriorCircle ExteriorPrincipal ExteriorSpectrum ExteriorPoles
open PrincipalPart
open scoped Topology
variable {k p : ℂ} {R : ℝ} {n : ℕ}

theorem lower {F U V : ℂ → ℂ} {m : ℕ} (hm : MeromorphicAt F p)
    (hu : AnalyticAt ℂ U p) (hv : AnalyticAt ℂ V p)
    (he : ∀ᶠ w in 𝓝[≠] p, F w = U w / (w-p)^m + V w) :
    (↑(-(m:ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt F p := by
  let G := fun w : ℂ => (w-p)^m
  have hg : AnalyticAt ℂ G p := (analyticAt_id.sub analyticAt_const).pow m
  have ho : meromorphicOrderAt G p = ((m:ℤ):WithTop ℤ) := by
    apply (meromorphicOrderAt_eq_int_iff hg.meromorphicAt).mpr
    refine ⟨fun _ => 1,analyticAt_const,one_ne_zero,?_⟩
    filter_upwards with w
    simp [G]
  have ha : AnalyticAt ℂ (U + G*V) p := hu.add (hg.mul hv)
  have hh : G * F =ᶠ[𝓝[≠] p] U + G * V := by
    filter_upwards [he,self_mem_nhdsWithin] with w hw hn
    simp only [Pi.mul_apply,Pi.add_apply,hw,G,mul_add,
      mul_div_cancel₀ _ (pow_ne_zero m (sub_ne_zero.mpr (show w ≠ p from hn)))]
  have h := ha.meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr hh,meromorphicOrderAt_mul hg.meromorphicAt hm,ho] at h
  cases hf : meromorphicOrderAt F p with
  | top => exact le_top
  | coe a =>
    rw [hf,← WithTop.coe_add,← WithTop.coe_zero,WithTop.coe_le_coe] at h
    rw [WithTop.coe_le_coe]
    omega

theorem reduce (hp : p ∈ window k n) (R : ℝ) :
    ∃ J : ℂ → ℂ, AnalyticAt ℂ J p ∧
      ∀ᶠ w in 𝓝[≠] p, ExteriorRaw.raw R k w =
        J w / (w-p)^min (mult (n+1) k p) 3 + ExteriorRaw.extra R k w := by
  let m := mult (n+1) k p
  have h₀ := bound (n+1) k p
  have he : ∀ i < m-3, Laurent.coeff p i (U k p n) = 0 := by
    intro i hi
    unfold m at hi
    have h := ExteriorStatic.zeros hp (by omega)
    by_cases e : i = 0
    · subst i;exact h.1
    rw [show i = 1 by omega]
    simpa only [Laurent.coeff,Function.iterate_one,Function.swap,dslope_same]
      using h.2 (by omega)
  refine ⟨rest p (m-3) (U k p n),ExteriorPrincipal.analytic (ExteriorPoles.analytic hp) _,?_⟩
  filter_upwards [local_form hp R,self_mem_nhdsWithin] with w hw hn
  have hx := taylor (U k p n) p w (m-3)
  rw [Finset.sum_eq_zero (fun j hj => by rw [he j (Finset.mem_range.mp hj),zero_mul]),
    zero_add] at hx
  have hy : (w-p)^m = (w-p)^(m-3) * (w-p)^min m 3 := by
    rw [← pow_add,show m-3+min m 3 = m by omega]
  rw [hw]
  change U k p n w / (w-p)^m + _ = _
  rw [← hx,hy,mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr (show w ≠ p from hn)))]

theorem order (hr : 0 < R) (k p : ℂ) :
    ((-3:ℤ):WithTop ℤ) ≤ meromorphicOrderAt (ExteriorRaw.raw R k) p ∧
      (0 < p.re → ((-2:ℤ):WithTop ℤ) ≤ meromorphicOrderAt (ExteriorRaw.raw R k) p) := by
  obtain ⟨n,hp⟩ := ExteriorAtlas.covers k p
  obtain ⟨J,ha,he⟩ := reduce hp R
  have ho := lower (ExteriorRaw.meromorphic hr k p) ha (ExteriorRaw.entire hr _ _) he
  refine ⟨le_trans ?_ ho,fun h => le_trans ?_ ho⟩
  · rw [WithTop.coe_le_coe];omega
  have := ExteriorTaylor.positive h (n+1) k
  rw [WithTop.coe_le_coe]
  omega

end Cue.ExteriorMaximum

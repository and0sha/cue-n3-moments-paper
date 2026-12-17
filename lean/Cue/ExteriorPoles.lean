import Cue.ExteriorPrincipal

/-! # Principal parts of the exterior Mellin transform for arbitrary k

The index j in the finite sum corresponds to (w-p)^(j-m).
The analytic numerator used for the coefficients is obtained from
absolutely convergent shifted integrals and a parameter circle.
It is independent of the interval length. -/
noncomputable section
namespace Cue.ExteriorPoles
open Complex Set Filter ExteriorCircle ExteriorSpectrum ExteriorPrincipal
open ExteriorAtlas EdgeFactors PrincipalPart
open scoped Topology

variable {k p : ℂ} {R : ℝ} {n : ℕ} {f : Face}

def U (k p : ℂ) (n : ℕ) (w : ℂ) :=
  ExteriorAverage.N .triple k (radius k) n w / unit (n+1) k p w

theorem analytic (hp : p ∈ window k n) : AnalyticAt ℂ (U k p n) p :=
  (ExteriorAverage.analytic (good k) hp).div
    (ExteriorSpectrum.analytic _ _ _) (nz _ _ _)

theorem local_form (hp : p ∈ window k n) (R : ℝ) :
    ∀ᶠ w in 𝓝[≠] p, ExteriorRaw.raw R k w =
      U k p n w / (w-p)^mult (n+1) k p + ExteriorRaw.extra R k w := by
  filter_upwards [germ (good k) hp] with w he
  rw [ExteriorRaw.raw,he,ExteriorSpectrum.factor _ k p w,U]
  ring

theorem principal (hr : 0 < R) (hp : p ∈ window k n) :
    Regular p (fun w => ExteriorRaw.raw R k w - part p (mult (n+1) k p) (U k p n) w) :=
  ExteriorPrincipal.split (analytic hp) (ExteriorRaw.entire hr _ _) (local_form hp R)

theorem removable (hr : 0 < R) (hp : p ∈ window k n) :
    Regular p (ExteriorRaw.raw R k) ↔
      ∀ j < mult (n+1) k p, Laurent.coeff p j (U k p n) = 0 :=
  criterion (analytic hp) (ExteriorRaw.entire hr _ _) (local_form hp R)

theorem all (hr : 0 < R) (k p : ℂ) :
    ∃ n : ℕ, p ∈ window k n ∧ mult (n+1) k p ≤ 5 ∧ AnalyticAt ℂ (U k p n) p ∧
      Regular p (fun w => ExteriorRaw.raw R k w -
        ∑ j ∈ Finset.range (mult (n+1) k p),
          Laurent.coeff p j (U k p n) / (w-p)^(mult (n+1) k p - j)) ∧
      (Regular p (ExteriorRaw.raw R k) ↔
        ∀ j < mult (n+1) k p, Laurent.coeff p j (U k p n) = 0) := by
  obtain ⟨n,h⟩ := covers k p
  exact ⟨n,h,bound _ _ _,analytic h,principal hr h,removable hr h⟩

theorem first (hn : ExteriorClearing.sufficient f k < n) :
    Laurent.coeff (root f k) 0 (U k (root f k) n) =
      ExteriorClearing.value f n k / unit (n+1) k (root f k) (root f k) := by
  have hp := ExteriorClearing.in_window hn
  obtain ⟨r,hr,hv⟩ := ExteriorClearing.special hn
  have he : ExteriorAverage.N .triple k (radius k) n =ᶠ[𝓝[≠] (root f k)]
      ExteriorAverage.N f k r n := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((ResidueWindow.open_region _).mem_nhds hp),
      ExteriorMonic.punctured (n+1) k (root f k)] with z hz hd
    exact mul_right_cancel₀ hd (cross (good k) hr (le_refl n) hz)
  have hi := ((ExteriorAverage.analytic (good k) hp).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (ExteriorAverage.analytic hr hp).continuousAt).mp he
  simp only [Laurent.coeff,Function.iterate_zero_apply,U,hi.eq_of_nhds,hv]

end Cue.ExteriorPoles

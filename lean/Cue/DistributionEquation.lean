import Cue.DistributionCut

/-! # The distributional moment equation in ds, including both walls -/
noncomputable section
namespace Cue.DistributionEquation
open TopologicalSpace Filter Set DistributionTests DistributionDisk
  DistributionOrder DistributionGerm DistributionAxis DistributionVarying
open scoped Topology ContDiff Distributions

abbrev Operation := ℂ → (ℝ → ℂ) → ℝ → ℂ

def Local (T : Operation) :=
  ∀ {l r : ℝ} {φ : ℝ → ℂ}, TestFamily.Test l r φ → TestFamily.Family l r (fun k => T k φ)

variable {T : Operation} {a : ℂ} {m : ℕ} {r : ℝ} {H : Family axis}

theorem support (h : Local T) (φ : Test) (k : ℂ) : tsupport (T k φ) ⊆ tsupport φ := by
  intro x
  contrapose
  intro hx
  have hz := notMem_tsupport_iff_eventuallyEq.mp hx
  have ht : TestFamily.Test x x φ := ⟨φ.contDiff,hz,hz⟩
  exact notMem_tsupport_iff_eventuallyEq.mpr ((h ht).test k).2.1

def adj (h : Local T) (φ : Test) (k : ℂ) : Test :=
  ⟨T k φ,((h (tested φ)).test k).1,
    IsCompact.of_isClosed_subset φ.hasCompactSupport (isClosed_tsupport _) (support h φ k),
    (support h φ k).trans φ.tsupport_subset⟩

theorem finite (h : Local T) (φ : Test) : FiniteTest axis (adj h φ) :=
  DistributionCut.promote (win φ).pos (h (tested φ))
    (fun z => (support h φ z).trans (win φ).incl)

theorem localS : Local Lebesgue.transpose := fun h => TestFamily.transpose_family h

abbrev S := adj localS
def Solves (k : ℂ) (L : D) := ∀ φ : Test, L (S φ k) = 0

theorem ordinary (φ : Test) (z : ℂ) (hz : -1 < z.re) : value M z (S φ z) = 0 := by
  rw [value_of_analytic (DistributionPoles.half hz) _ (analytic _ hz)]
  have hs := (support localS φ z).trans (win φ).incl
  have he := compatible (S φ z) (win φ).pos (win φ).le hs z
  have ha := Bernstein.holomorphic (win φ).pos (win φ).le hz _
    ((localS (tested φ)).test z)
  exact (((analytic (S φ z) hz).frequently_eq_iff_eventually_eq ha).mp
    he.frequently).self_of_nhds.trans (Bernstein.weak_half_plane _ _ hz (tested φ))

theorem existsOrder (z : ℂ) : ∃ j, Admits M z j := ⟨4,DistributionPoles.four z⟩

theorem equation (φ : Test) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, value M z (S φ z) = 0 :=
  residual existsOrder (finite localS φ) (fun _ hz => ordinary φ _ (by linarith)) a

theorem regular (ha : Regular M a) : Solves a (value M a) := fun φ =>
  DistributionVarying.regular existsOrder (finite localS φ)
    (fun _ hz => ordinary φ _ (by linarith)) ha

theorem leading (h : Chart M a m H r) : Solves a (h.disk.atPoint h.disk.center) :=
  fun φ => DistributionVarying.leading existsOrder (finite localS φ)
    (fun _ hz => ordinary φ _ (by linarith)) h

theorem around (a : ℂ) : ∀ᶠ z in 𝓝[≠] a, Regular M z ∧ Solves z (value M z) := by
  obtain ⟨j,H,r,h⟩ := existsOrder a
  filter_upwards [near h] with z hz using ⟨hz.1,regular hz.1⟩

theorem global (a : ℂ) :
    ∃ (m : ℕ) (L : D), Minimal M a m ∧ m ≤ 4 ∧
      (m ≠ 0 → SharpPoles.Candidate a ∧ ∃ q : ℚ, q ≤ -1 ∧ a = (q:ℂ)) ∧
      Laurent M a m L ∧ Solves a L := by
  obtain ⟨m,H,r,hm,hb,hp,h,hn⟩ := DistributionPoles.exactOrder a
  exact ⟨m,_,hm,hb,hp,laurent h hn,leading h⟩

end Cue.DistributionEquation

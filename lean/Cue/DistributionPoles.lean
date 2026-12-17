import Cue.DistributionAxis

/-! # Global pole control, existence and uniqueness -/
noncomputable section
namespace Cue.DistributionPoles
open TopologicalSpace Filter Set Metric MeasureTheory DistributionTests DistributionDisk
  DistributionOrder DistributionGerm DistributionAxis
open scoped Topology ContDiff Distributions

variable {a z : ℂ} {n m : ℕ}

theorem clearPower (hp : 0 < a.re + n) (hu : SharpPoles.Clears (den n) a m) :
    Admits M a m := by
  obtain ⟨g,hg,he⟩ := hu
  have ho : ∀ᶠ w in 𝓝 a, 0 < w.re + (n:ℝ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).mem_nhds hp
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.eventually_iff.mp (ho.and hg.eventually_analyticAt)
  have hd := (disk (a := a) (n := n) hr (fun _ hw => (hs hw).1)).multiply
    (g := g) (fun _ hw => (hs hw).2)
  refine ⟨_,_,hd,?_⟩
  filter_upwards [CommonDen.punctured _ SharpRec.entire SharpRec.nonzero n a,
    ho.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds] with w hne hw h φ
  rw [← DistributionAxis.prod φ hw hne,← mul_assoc,h]

theorem choose (a : ℂ) : ∃ n : ℕ, 0 < a.re + n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-a.re)
  exact ⟨n,by linarith⟩

theorem four (a : ℂ) : Admits M a 4 := by
  obtain ⟨n,hn⟩ := choose a
  exact clearPower hn (SharpPoles.four n a)

theorem grid (hn : ¬ Regular M a) : SharpPoles.Candidate a := by
  obtain ⟨n,hp⟩ := choose a
  apply SharpPoles.pole (n := n)
  by_contra he
  apply hn
  exact clearPower hp (SharpPoles.unit
    ((CommonDen.entire _ SharpRec.entire n).analyticAt a) he)

theorem half (ha : -1 < a.re) : Regular M a := by
  by_contra h
  exact SharpPoles.outside ha (grid h)

theorem agreement (φ : Test) (ha : -1 < a.re) :
    Integrable (fun s => Physical.original a s * φ s) ∧
      value M a φ = HalfLine.integral φ a := by
  have hi := (WeylStrip.physical (win φ).pos (win φ).le ha φ.contDiff.continuous).1
  have hz (s : ℝ) (hs : s ∉ Icc (win φ).l (win φ).r) :
      Physical.original a s * φ s = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (fun ht => hs (Ioo_subset_Icc_self ((win φ).incl ht))))
  refine ⟨hi.integrable_of_forall_notMem_eq_zero hz,?_⟩
  rw [value_of_analytic (half ha) _ (analytic φ ha)]
  unfold M HalfLine.integral
  rw [WeylStrip.agreement _ _ ha (tested φ),intervalIntegral.integral_of_le (win φ).le,
    ← integral_Icc_eq_integral_Ioc,setIntegral_eq_integral_of_forall_compl_eq_zero hz]

theorem meromorphic {Ω : Opens ℝ} {F : Family Ω}
    (h : ∀ z, ∃ j, Admits F z j) (φ : Tests Ω) : Meromorphic (F φ) := by
  intro w
  obtain ⟨j,H,r,hh⟩ := h w
  refine ⟨j+1,?_⟩
  have ha : AnalyticAt ℂ (fun z => (z-w)*H φ z) w :=
    (analyticAt_id.sub analyticAt_const).mul (hh.disk.hol φ w hh.disk.center)
  apply ha.congr
  filter_upwards [eventually_nhdsWithin_iff.mp hh.clears] with z hz
  by_cases he : z = w
  · simp [he]
  · simp only [hz he φ,smul_eq_mul,pow_succ',mul_assoc]

theorem unique {F : Family axis} (h : ∀ z, ∃ j, Admits F z j)
    (he : ∀ φ : Test, ∀ z : ℂ, 0 < z.re → F φ z = HalfLine.integral φ z)
    (a : ℂ) (φ : Test) : ∀ᶠ z in 𝓝[≠] a, F φ z = M φ z :=
  HalfLine.unique (win φ).pos (win φ).le φ.contDiff (win φ).incl
    (meromorphic h φ) (he φ) a

theorem exactOrder (a : ℂ) :
    ∃ (m : ℕ) (H : Family axis) (r : ℝ), Minimal M a m ∧
      m ≤ 4 ∧ (m ≠ 0 → SharpPoles.Candidate a ∧ ∃ q : ℚ, q ≤ -1 ∧ a = (q:ℂ)) ∧
      Chart M a m H r ∧ (m = 0 ∨ ∃ φ, H φ a ≠ 0) := by
  obtain ⟨m,hm,H,r,h,hn⟩ := minimal (F := M) (a := a) ⟨4,four a⟩
  refine ⟨m,H,r,hm,hm.2 _ (four a),?_,h,hn⟩
  intro hne
  have hg := grid (a := a) (fun hr => hne (Nat.eq_zero_of_le_zero (hm.2 0 hr)))
  exact ⟨hg,SharpPoles.rational hg⟩

end Cue.DistributionPoles

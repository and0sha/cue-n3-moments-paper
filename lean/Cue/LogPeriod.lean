import Cue.Bernstein

/-! # The continued equation in the second, log-u coordinate

Here the density is dt = du/u. The normalized period on the right
half-plane is Haar.moment, with the 9^(-k) factor. The same beta and
recurrence continue its action on tests. -/
noncomputable section
namespace Cue.LogPeriod
open ShiftIdentity (initial Tests analytic)
open SharpRec (step recurrence)
open SharpShift (beta)
open ShiftTests Continuation TestFamily Filter WeakParts
open scoped Topology ContDiff

variable {l r : ℝ} {φ : ℝ → ℂ}

def scale (k : ℂ) := -((9 : ℂ)^(-k) / (6 * (2 * (Real.pi:ℂ))^3))

theorem entire : Differentiable ℂ scale :=
  fun _ => (((differentiableAt_id.neg).const_cpow
    (Or.inl (by norm_num : (9 : ℂ) ≠ 0))).div_const _).neg

def input (f : TestSpace.space l r) : Tests l r :=
  ⟨fun z t => scale z * f.val t, Ready.mul
    (show Ready l r (fun _ => f.val) from ⟨.rad (show Test l r f.val from f.property).1,
      fun _ => f.property⟩) (.par entire)⟩

theorem original (f : TestSpace.space l r) (z : ℂ) :
    initial (input f) z = ∫ t in l..r, Haar.moment t z * f.val t := by
  apply intervalIntegral.integral_congr
  intro t _
  change WeakShift.raw z t * (scale z * f.val t) = Haar.moment t z * f.val t
  rw [Haar.moment_eq_weight]
  unfold WeakShift.raw scale
  ring

def liftPair (V : Tests l r → ℂ → ℂ)
    (ha : ∀ f g h : Tests l r, (∀ z : ℂ, 0 < z.re → initial f z = initial g z + initial h z) →
      ∀ w : ℂ, V f w = V g w + V h w)
    (hs : ∀ (f g : Tests l r) (c : ℂ), (∀ z : ℂ, 0 < z.re → initial f z = c * initial g z) →
      ∀ w : ℂ, V f w = c * V g w) : TestSpace.space l r →ₗ[ℂ] (ℂ → ℂ) where
  toFun f := V (input f)
  map_add' := by
    intro f g
    funext w
    apply ha _ _ _ _ w
    intro z hz
    have hc : Continuous (fun t => Haar.moment t z) := by
      simp_rw [Physical.moment_eq]
      have hp : Continuous (fun t : ℝ => (Real.exp t : ℂ)^(2*z)) := by
        apply continuous_iff_continuousAt.mpr
        intro t
        exact (Complex.continuousAt_ofReal_cpow_const _ _ (.inr (Real.exp_pos t).ne')).comp
          Real.continuous_exp.continuousAt
      exact (continuous_const.mul hp).mul
        ((Lebesgue.original_continuous hz).comp (Real.continuous_exp.comp continuous_neg))
    simp only [original, Submodule.coe_add, Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add
      ((hc.mul (show Test l r f.val from f.property).1.continuous).intervalIntegrable l r)
      ((hc.mul (show Test l r g.val from g.property).1.continuous).intervalIntegrable l r)
  map_smul' := by
    intro c f
    funext w
    apply hs _ _ c _ w
    intro z _
    simp only [original, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    exact mul_left_comm _ _ _

def family (hlr : l ≤ r) : Pairing l r :=
  TestSpace.pair (liftPair (Glue.continued initial step beta)
    (CommonDen.add initial step beta (analytic hlr) SharpRec.entire recurrence)
    (CommonDen.scale initial step beta (analytic hlr) SharpRec.entire recurrence))

theorem evaluate (hlr : l ≤ r) (h : Test l r φ) (z : ℂ) :
    (family hlr).eval z φ = Glue.continued initial step beta (input ⟨φ,h⟩) z :=
  TestSpace.pair_eval _ h _

theorem meromorphic (hlr : l ≤ r) : WeakMeromorphic (family hlr) := by
  intro φ h
  simp only [evaluate hlr h]
  exact Glue.meromorphic initial step beta (analytic hlr) SharpRec.entire SharpRec.nonzero recurrence _

theorem agreement (hlr : l ≤ r) (h : Test l r φ) {z : ℂ} (hz : 0 < z.re) :
    (family hlr).eval z φ = ∫ t in l..r, Haar.moment t z * φ t := by
  rw [evaluate hlr h,Glue.agreement _ _ _ _ _ hz]
  exact original ⟨φ,h⟩ z

private theorem radial {F : ℂ → ℝ → ℂ} (h : Family l r F) :
    Family l r (fun k x => Complex.exp x * F k x) := by
  induction h with
  | @term a φ ha hφ =>
    have ht : Test l r (fun x : ℝ => Complex.exp x * φ x) :=
      ⟨(Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff).mul hφ.1,
        vanish_product hφ.2.1 _,vanish_product hφ.2.2 _⟩
    convert Family.term ha ht using 1
    funext k x
    ring
  | add _ _ hf hg =>
    simp only [mul_add]
    exact hf.add hg

private theorem polynomial (h : Test l r φ) (q : Ring6) :
    Family l r (fun k x => Period.atPoint (Gauge.coordinates k (Complex.exp x)) q * φ x) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [Period.atPoint, MvPolynomial.eval₂Hom_C]
    exact Family.term (differentiable_const _) h
  | add q v hq hv =>
    simp only [map_add, add_mul]
    exact hq.add hv
  | mul_X q m hq =>
    have hx (k : ℂ) (x : ℝ) : Period.atPoint (Gauge.coordinates k (Complex.exp x))
        (MvPolynomial.X m) = Gauge.coordinates k (Complex.exp x) m := MvPolynomial.eval₂_X _ _ _
    simp only [map_mul, hx]
    by_cases hm : m = 5
    · subst m
      convert radial hq using 1
      funext k x
      rw [show Gauge.coordinates k (Complex.exp x) 5 = Complex.exp x by simp [Gauge.coordinates]]
      ring
    · let b := fun k : ℂ => if m = 4 then k else 0
      have hb : Differentiable ℂ b := by
        by_cases hm4 : m = 4
        · simp only [b, if_pos hm4]; exact differentiable_id
        · simp only [b, if_neg hm4]; exact differentiable_const _
      convert hq.times hb using 1
      funext k x
      rw [show Gauge.coordinates k (Complex.exp x) m = b k from Function.update_of_ne hm _ _]
      ring

private theorem iter {F : ℂ → ℝ → ℂ} (h : Family l r F) (n : ℕ) :
    Family l r (fun k => iteratedDeriv n (F k)) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero]
  | succ n ih => simp only [iteratedDeriv_succ]; exact ih.d

theorem transpose (h : Test l r φ) : Family l r (adjoint φ) := by
  refine Family.sum (Finset.range 7) (G := fun i z t =>
    (-1:ℂ)^i * iteratedDeriv i (fun x : ℝ => Gauge.p z i (Complex.exp x) * φ x) t) ?_
  intro i
  exact (iter (polynomial h Input.P[i]!.denote) i).times (differentiable_const _)

theorem eq32 (hlr : l ≤ r) (h : Test l r φ) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, (family hlr).eval z (adjoint φ z) = 0 :=
  Equation.weak_germ hlr h.1 h.2.1 h.2.2
    (varying_meromorphic (meromorphic hlr) (transpose h))
    (fun z hz => agreement hlr ((transpose h).test z) hz) a

theorem leading (hlr : l ≤ r) (a : ℂ) :
    ∃ (m : ℕ) (U : Pairing l r), WeakAnalytic U a ∧
      (∀ φ, Test l r φ → ∀ᶠ z in 𝓝[≠] a, U.eval z φ = (z-a)^m * (family hlr).eval z φ) ∧
      (m = 0 ∨ ∃ φ, Test l r φ ∧ U.eval a φ ≠ 0) ∧
      ∀ φ, Test l r φ → U.eval a (adjoint φ a) = 0 := by
  obtain ⟨m,V,hv,ha,hs⟩ := PowerDen.regularize initial step beta (analytic hlr)
    SharpRec.entire SharpRec.nonzero recurrence a
  let L := liftPair V ha hs
  have hex : ∃ (n : ℕ) (U : Pairing l r), WeakAnalytic U a ∧
      (∀ φ, Test l r φ → ∀ᶠ z in 𝓝[≠] a, U.eval z φ = (z-a)^n * (family hlr).eval z φ) := by
    refine ⟨m,TestSpace.pair L,?_,?_⟩
    · intro φ h
      simp only [TestSpace.pair_eval L h]
      exact hv.analytic (input ⟨φ,h⟩)
    · intro φ h
      simp only [TestSpace.pair_eval L h,evaluate hlr h]
      exact hv.clears (input ⟨φ,h⟩)
  obtain ⟨n,U,hu,he,hn⟩ := ExactPole.minimal hex
  refine ⟨n,U,hu,he,hn,fun φ h => ?_⟩
  have hz : ∀ᶠ z in 𝓝[≠] a, U.eval z (adjoint φ z) = 0 := by
    filter_upwards [varying_clears he (transpose h), eq32 hlr h a] with z hx hy
    rw [hx,hy,mul_zero]
  exact ((varying_analytic hu (transpose h)).frequently_zero_iff_eventually_zero.mp
    hz.frequently).self_of_nhds

theorem weyl (hlr : l ≤ r) :
    ∃ M : Pairing l r, WeakMeromorphic M ∧
      (∀ φ, Test l r φ → ∀ z : ℂ, 0 < z.re →
        M.eval z φ = ∫ t in l..r, Haar.moment t z * φ t) ∧
      ∀ (a : ℂ) (φ : ℝ → ℂ), Test l r φ →
        (∀ᶠ z in 𝓝[≠] a, M.eval z (adjoint φ z) = 0) ∧
        (WeakAnalytic M a → M.eval a (adjoint φ a) = 0) := by
  refine ⟨family hlr,meromorphic hlr,fun _ h _ hz => agreement hlr h hz,
    fun a _ h => ⟨eq32 hlr h a,fun ha => ?_⟩⟩
  exact ((varying_analytic ha (transpose h)).frequently_zero_iff_eventually_zero.mp
    (eq32 hlr h a).frequently).self_of_nhds


theorem grid (hlr : l ≤ r) {z : ℂ} (h : ¬ WeakAnalytic (family hlr) z) :
    SharpPoles.Candidate z := by
  obtain ⟨n,_,_,_,_,hreg⟩ := CommonDen.common initial step beta (analytic hlr)
    SharpRec.entire SharpRec.nonzero recurrence z
  apply SharpPoles.pole (n := n)
  by_contra he
  apply h
  intro φ hφ
  simp only [evaluate hlr hφ]
  exact hreg he _

theorem holomorphic (hlr : l ≤ r) {z : ℂ} (hz : -1 < z.re) :
    WeakAnalytic (family hlr) z := by
  by_contra h
  exact SharpPoles.outside hz (grid hlr h)

theorem weak_half_plane (hlr : l ≤ r) {z : ℂ} (hz : -1 < z.re) (h : Test l r φ) :
    (family hlr).eval z (adjoint φ z) = 0 :=
  ((varying_analytic (holomorphic hlr hz) (transpose h)).frequently_zero_iff_eventually_zero.mp
    (eq32 hlr h z).frequently).self_of_nhds

theorem order_le_four (hlr : l ≤ r) (a : ℂ) :
    ∃ (m : ℕ) (U : Pairing l r), m ≤ 4 ∧ WeakAnalytic U a ∧
      (∀ φ, Test l r φ → ∀ᶠ z in 𝓝[≠] a, U.eval z φ = (z-a)^m * (family hlr).eval z φ) ∧
      (m = 0 ∨ ∃ φ, Test l r φ ∧ U.eval a φ ≠ 0) ∧
      ∀ φ, Test l r φ → U.eval a (adjoint φ a) = 0 := by
  obtain ⟨m,U,hU,he,hn,ho⟩ := leading hlr a
  refine ⟨m,U,?_,hU,he,hn,ho⟩
  rcases hn with h|⟨φ,hφ,hne⟩
  · omega
  obtain ⟨n,hpos,_,hd,hg,_⟩ := CommonDen.common initial step beta (analytic hlr)
    SharpRec.entire SharpRec.nonzero recurrence a
  refine SharpPoles.bound (n := n) (hU φ hφ) hne (hg a hpos (input ⟨φ,hφ⟩)) (he φ hφ) ?_
  filter_upwards [hd] with z hz
  rw [evaluate hlr hφ]
  exact hz.2 _

end Cue.LogPeriod

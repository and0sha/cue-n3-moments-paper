import Cue.Outer
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Uniform double Taylor subtraction in the outer Mellin chart

The two Taylor projections of §4.3 are finite directional jets in a
real normed space. Their product remainder is controlled by a single
mixed derivative. The extra coordinates may include the Mellin parameter
and both remaining integration variables.
-/

noncomputable section
namespace Cue.MixedTaylor

open Complex Set MeasureTheory Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → ℂ} {M : ℝ}

def D (v : E) (F : E → ℂ) (p : E) : ℂ := fderiv ℝ F p v

theorem smooth_D (hf : ContDiff ℝ ∞ F) (v : E) : ContDiff ℝ ∞ (D v F) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const

theorem smooth_iter (hf : ContDiff ℝ ∞ F) (v : E) (n : ℕ) :
    ContDiff ℝ ∞ ((D v)^[n] F) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact smooth_D ih v

private theorem second (hf : ContDiff ℝ ∞ F) (u v p : E) :
    D u (D v F) p = fderiv ℝ (fderiv ℝ F) p u v := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ F) := hf.fderiv_right (by simp)
  have hd := ((hh.differentiable (by simp)) p).hasFDerivAt.clm_apply
    (hasFDerivAt_const v p (𝕜 := ℝ))
  unfold D
  rw [hd.fderiv]
  simp

theorem commute (hf : ContDiff ℝ ∞ F) (u v : E) : D u (D v F) = D v (D u F) := by
  funext p
  rw [second hf, second hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).eq _ _

theorem commute_iter (hf : ContDiff ℝ ∞ F) (u v : E) (n : ℕ) :
    D u ((D v)^[n] F) = (D v)^[n] (D u F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', commute (smooth_iter hf _ _), ih,
      Function.iterate_succ_apply']

def coeff (n : ℕ) (t : ℝ) : ℂ := (t : ℂ)^n / (n.factorial : ℂ)

/-- Taylor polynomial through degree N−1 evaluated at displacement t along v. -/
def T (v : E) (N : ℕ) (t : ℝ) (F : E → ℂ) (p : E) : ℂ :=
  ∑ i ∈ Finset.range N, coeff i t * (D v)^[i] F p

def R (v : E) (N : ℕ) (t : ℝ) (F : E → ℂ) (p : E) : ℂ :=
  F (p + t • v) - T v N t F p

private theorem coeff_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (coeff (n+1)) (coeff n t) t := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa using (ofRealCLM.hasDerivAt (x := t))
  unfold coeff
  convert (h.fun_pow (n+1)).div_const ((n+1).factorial : ℂ) using 1
  simp only [Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul]
  have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp

theorem T_deriv (F : E → ℂ) (v p : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => T v (n+1) x F p) (T v n t (D v F) p) t := by
  simp only [T, Finset.sum_range_succ', Function.iterate_succ_apply,
    show ∀ x, coeff 0 x = 1 by simp [coeff], one_mul, Function.iterate_zero_apply]
  apply HasDerivAt.add_const
  exact HasDerivAt.fun_sum (fun i _ => (coeff_deriv i t).mul_const _)

theorem R_deriv (hf : ContDiff ℝ ∞ F) (v p : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => R v (n+1) x F p) (R v n t (D v F) p) t := by
  have h : HasDerivAt (fun x : ℝ => p + x • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add p)
  exact (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h).sub
    (T_deriv F v p n t)

theorem R_bound (hf : ContDiff ℝ ∞ F) (v p : E) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M)
    (h : ∀ x ∈ Icc 0 t, ‖(D v)^[n] F (p + x • v)‖ ≤ M) :
    ‖R v n t F p‖ ≤ M * t^n := by
  induction n generalizing F t with
  | zero => simpa [R,T] using h t (right_mem_Icc.mpr ht)
  | succ n ih =>
    have h0 : R v (n+1) 0 F p = 0 := by
      simp [R,T,Finset.sum_range_succ', coeff]
    have hb (x : ℝ) (hx : x ∈ Icc 0 t) :
        ‖R v n x (D v F) p‖ ≤ M * t^n := by
      rw [Function.iterate_succ_apply] at h
      exact (ih (smooth_D hf v) hx.1 (fun y hy => h y ⟨hy.1,hy.2.trans hx.2⟩)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) hM)
    have hi := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (R_deriv hf v p n x).hasDerivWithinAt) hb
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    simpa [h0, Real.norm_of_nonneg ht, pow_succ, mul_assoc] using hi

theorem smooth_T (hf : ContDiff ℝ ∞ F) (v : E) (n : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (T v n t F) :=
  ContDiff.sum (fun i _ => contDiff_const.mul (smooth_iter hf v i))

theorem smooth_R (hf : ContDiff ℝ ∞ F) (v : E) (n : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (R v n t F) :=
  (hf.comp (contDiff_id.add contDiff_const)).sub (smooth_T hf v n t)

theorem D_T (hf : ContDiff ℝ ∞ F) (u v : E) (n : ℕ) (t : ℝ) :
    D u (T v n t F) = T v n t (D u F) := by
  funext p
  unfold T
  rw [D]
  have ha (i : ℕ) := ((((smooth_iter hf v i).differentiable (by simp)) p).hasFDerivAt.const_mul
    (coeff i t))
  rw [(HasFDerivAt.fun_sum (u := Finset.range n) (fun i _ => ha i)).fderiv,
    ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← commute_iter hf u v i]
  rfl

theorem D_R (hf : ContDiff ℝ ∞ F) (u v : E) (n : ℕ) (t : ℝ) :
    D u (R v n t F) = R v n t (D u F) := by
  funext p
  have hd := ((hf.differentiable (by simp)) _).hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).add_const (t • v))
  have ht := ((smooth_T hf v n t).differentiable (by simp) p).hasFDerivAt
  unfold R
  rw [← D_T hf u v n t, D]
  change (fderiv ℝ ((F ∘ fun y => id y + t • v) - T v n t F) p) u = _
  rw [(hd.sub ht).fderiv]
  rfl

theorem iter_R (hf : ContDiff ℝ ∞ F) (u v : E) (m n : ℕ) (t : ℝ) :
    (D u)^[m] (R v n t F) = R v n t ((D u)^[m] F) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, D_R (smooth_iter hf _ _),
      Function.iterate_succ_apply']

/-- The overlap is a genuine polynomial in ρ and ξ. -/
def overlap (u v : E) (m n : ℕ) (ρ ξ : ℝ) (F : E → ℂ) (p : E) : ℂ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
    coeff i ρ * coeff j ξ * (D v)^[j] ((D u)^[i] F) p

def mixed (u v : E) (m n : ℕ) (ρ ξ : ℝ) (F : E → ℂ) (p : E) : ℂ :=
  R u m ρ (R v n ξ F) p

/-- Exact decomposition with the two faces, their overlap and the double remainder. -/
theorem expansion (hf : ContDiff ℝ ∞ F) (u v p : E) (m n : ℕ) (ρ ξ : ℝ) :
    F (p + ρ • u + ξ • v) =
      T u m ρ F (p + ξ • v) + T v n ξ F (p + ρ • u) -
        overlap u v m n ρ ξ F p + mixed u v m n ρ ξ F p := by
  have ht : T u m ρ (R v n ξ F) p = T u m ρ F (p + ξ • v) - overlap u v m n ρ ξ F p := by
    unfold T overlap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iter_R hf, R, mul_sub, T, Finset.mul_sum]
    simp only [mul_assoc]
  rw [mixed, R, ht, R]
  ring

theorem mixed_bound (hf : ContDiff ℝ ∞ F) (u v p : E) (m n : ℕ) {ρ ξ : ℝ}
    (hρ : 0 ≤ ρ) (hξ : 0 ≤ ξ) (hM : 0 ≤ M)
    (h : ∀ x ∈ Icc 0 ρ, ∀ y ∈ Icc 0 ξ, ‖(D v)^[n] ((D u)^[m] F) (p + x • u + y • v)‖ ≤ M) :
    ‖mixed u v m n ρ ξ F p‖ ≤ M * ρ^m * ξ^n := by
  rw [mul_right_comm]
  apply R_bound (smooth_R hf _ _ _) u p m hρ (mul_nonneg hM (pow_nonneg hξ _))
  rw [iter_R hf]
  exact fun x hx => R_bound (smooth_iter hf u m) v _ n hξ hM (h x hx)

/-- Simultaneous choice of the constant for every base point in a compact set. -/
theorem uniform (hf : ContDiff ℝ ∞ F) (u v : E) (m n : ℕ)
    {K : Set E} (hK : IsCompact K) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ ρ ∈ Icc 0 a, ∀ ξ ∈ Icc 0 b,
      ‖mixed u v m n ρ ξ F p‖ ≤ C * ρ^m * ξ^n := by
  let L := K ×ˢ (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)
  have hc : IsCompact L := hK.prod (isCompact_Icc.prod isCompact_Icc)
  let g (q : E × ℝ × ℝ) := q.1 + q.2.1 • u + q.2.2 • v
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (((smooth_iter (smooth_iter hf u m) v n).continuous.comp hg).continuousOn)
  refine ⟨max C 0, le_max_right _ _, fun p hp ρ hρ ξ hξ =>
    mixed_bound hf u v p m n hρ.1 hξ.1 (le_max_right _ _) ?_⟩
  intro x hx y hy
  exact (hC (p,x,y) ⟨hp, ⟨hx.1,hx.2.trans hρ.2⟩,hy.1,hy.2.trans hξ.2⟩).trans
    (le_max_left _ _)

private theorem contT {X : Type*} [TopologicalSpace X] {P : X → E} {t : X → ℝ}
    (hf : ContDiff ℝ ∞ F) (v : E) (n : ℕ) (hp : Continuous P) (ht : Continuous t) :
    Continuous (fun x => T v n (t x) F (P x)) := by
  unfold T coeff
  exact continuous_finset_sum _ fun i _ =>
    (((continuous_ofReal.comp ht).pow _).div_const _).mul ((smooth_iter hf v i).continuous.comp hp)

theorem continuous_mixed {X : Type*} [TopologicalSpace X] {P : X → E} {r s : X → ℝ}
    (hf : ContDiff ℝ ∞ F) (u v : E) (m n : ℕ) (hp : Continuous P)
    (hr : Continuous r) (hs : Continuous s) :
    Continuous (fun x => mixed u v m n (r x) (s x) F (P x)) := by
  have hu := hp.add (hr.smul (continuous_const (y := u)))
  have hv := hp.add (hs.smul (continuous_const (y := v)))
  have hh := hu.add (hs.smul (continuous_const (y := v)))
  have hov : Continuous (fun x => overlap u v m n (r x) (s x) F (P x)) := by
    unfold overlap coeff
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((((continuous_ofReal.comp hr).pow _).div_const _).mul
        (((continuous_ofReal.comp hs).pow _).div_const _)).mul
        ((smooth_iter (smooth_iter hf u i) v j).continuous.comp hp)
  have he (x : X) := eq_sub_of_add_eq'
    (expansion hf u v (P x) m n (r x) (s x)).symm
  simp_rw [he]
  exact (hf.continuous.comp hh).sub
    (((contT hf u m hv hr).add (contT hf v n hu hs)).sub hov)

/-! A real projection in a spatial direction preserves holomorphy in w. -/
section Parameter
variable {G : ℂ × E → ℂ} {z : ℂ}

/-- Complex differentiability of a slice iff its real derivative is complex-linear. -/
private theorem parameter_iff (hf : ContDiff ℝ ∞ G) (p : E) :
    DifferentiableAt ℂ (fun w => G (w,p)) z ↔
      ∀ a : ℂ, D (a,0) G (z,p) = a * D (1,0) G (z,p) := by
  have hh := ((hf.differentiable (by simp)) _).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const p z))
  have he (a : ℂ) : fderiv ℝ (fun w => G (w,p)) z a = D (a,0) G (z,p) := by
    change fderiv ℝ (G ∘ fun w => (id w,p)) z a = _
    rw [hh.fderiv]
    rfl
  rw [differentiableAt_iff_restrictScalars ℝ
    (show DifferentiableAt ℝ (fun w => G (w,p)) z from hh.differentiableAt)]
  simp_rw [← he]
  constructor
  · rintro ⟨L,heq⟩ a
    rw [← heq]
    change L a = a * L 1
    simpa using L.map_smul a 1
  · intro h
    refine ⟨(fderiv ℝ (fun w => G (w,p)) z 1) • ContinuousLinearMap.id ℂ ℂ, ?_⟩
    ext a
    exact (mul_comm _ a).trans (h a).symm

private theorem spatial (hf : ContDiff ℝ ∞ G) (v p : E) (z : ℂ) :
    HasDerivAt (fun t : ℝ => G (z,p + t • v)) (D (0,v) G (z,p)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  simpa [Function.comp_def,D] using (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) ((hasDerivAt_const (0:ℝ) z).prodMk ht))

theorem parameter_D (hf : ContDiff ℝ ∞ G)
    (hd : ∀ p, DifferentiableAt ℂ (fun w => G (w,p)) z) (v p : E) :
    DifferentiableAt ℂ (fun w => D (0,v) G (w,p)) z := by
  apply (parameter_iff (smooth_D hf _) p).mpr
  intro a
  rw [commute hf, commute hf (1,0) (0,v)]
  have h₁ := spatial (smooth_D hf (a,0)) v p z
  have h₂ := (spatial (smooth_D hf (1,0)) v p z).const_mul a
  exact h₁.unique (h₂.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (parameter_iff hf _).mp (hd _) a))

theorem parameter_iter (hf : ContDiff ℝ ∞ G)
    (hd : ∀ p, DifferentiableAt ℂ (fun w => G (w,p)) z) (v : E) (n : ℕ) :
    ∀ p, DifferentiableAt ℂ (fun w => (D (0,v))^[n] G (w,p)) z := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact parameter_D (smooth_iter hf _ _) ih v

theorem parameter_R (hf : ContDiff ℝ ∞ G)
    (hd : ∀ p, DifferentiableAt ℂ (fun w => G (w,p)) z) (v : E) (n : ℕ) (t : ℝ) (p : E) :
    DifferentiableAt ℂ (fun w => R (0,v) n t G (w,p)) z := by
  have h (w : ℂ) : (w,p) + t • ((0:ℂ),v) = (w,p + t • v) := by ext <;> simp
  simp only [R,T,h]
  exact (hd _).fun_sub (DifferentiableAt.fun_sum fun i _ => (parameter_iter hf hd v i p).const_mul _)

theorem parameter_mixed (hf : ContDiff ℝ ∞ G)
    (hd : ∀ p, DifferentiableAt ℂ (fun w => G (w,p)) z) (u v : E) (m n : ℕ) (ρ ξ : ℝ) (p : E) :
    DifferentiableAt ℂ (fun w => mixed (0,u) (0,v) m n ρ ξ G (w,p)) z :=
  parameter_R (smooth_R hf _ _ _) (parameter_R hf hd v n ξ) u m ρ p

end Parameter

/-- Global compact-parameter estimate of the integrated remainder, including
the logarithm when the moving exponent has real part zero. -/
theorem integrated_bound (hf : ContDiff ℝ ∞ F) (u v : E) (n : ℕ)
    {K : Set E} (hK : IsCompact K) {C δ : ℝ} (hC : 1 ≤ C) (hδ : δ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ q : ℝ, 0 < q → C*q ≤ δ → ∀ d : ℂ,
      IntervalIntegrable (fun ρ : ℝ => (ρ:ℂ)^(d-1) *
        mixed u v n n ρ (q/ρ) F p) volume (C*q) δ ∧
      ‖∫ ρ : ℝ in C*q..δ, (ρ:ℂ)^(d-1) * mixed u v n n ρ (q/ρ) F p‖ ≤
        B * q ^ ((n:ℝ) + min 0 d.re) * |Real.log q| := by
  obtain ⟨B,hB,hb⟩ := uniform hf u v n n hK δ (1/C)
  refine ⟨B,hB, fun p hp q hq hq' d =>
    Outer.remainder hC hq hq' hδ hB d n (fun ρ ξ => mixed u v n n ρ ξ F p) ?_ (hb p hp)⟩
  have hc : Continuous (fun y : ℝ × ℝ => mixed u v n n y.1 y.2 F p) :=
    continuous_mixed hf u v n n continuous_const continuous_fst continuous_snd
  have hpath : ContinuousOn (fun x : ℝ => (x,q/x)) (Icc (C*q) δ) := by
    apply ContinuousOn.prodMk continuousOn_id
    exact continuousOn_const.div continuousOn_id
      (fun _ hx => ((mul_pos (zero_lt_one.trans_le hC) hq).trans_le hx.1).ne')
  have h := hc.comp_continuousOn hpath
  exact h

/-! The outer chart in §4.3, with an arbitrary nonseparable amplitude. -/
open Outer
open Cue.Cone (radial d)

abbrev Space := (ℝ × ℝ) × ℝ × ℝ
abbrev Amplitude := ℂ × Space → ℂ

def eρ : Space := (0,1,0)
def eξ : Space := (0,0,1)
def base (x : ℝ × ℝ) : Space := (x,0,0)

def rest (G : Amplitude) (N : ℕ) (w : ℂ) (x : ℝ × ℝ) (ρ ξ : ℝ) : ℂ :=
  mixed (0,eρ) (0,eξ) N N ρ ξ G (w,base x)

theorem chart_expansion {G : Amplitude} (hf : ContDiff ℝ ∞ G)
    (N : ℕ) (w : ℂ) (x : ℝ × ℝ) (ρ ξ : ℝ) :
    G (w,x,ρ,ξ) =
      T (0,eρ) N ρ G (w,x,0,ξ) + T (0,eξ) N ξ G (w,x,ρ,0) -
        overlap (0,eρ) (0,eξ) N N ρ ξ G (w,base x) + rest G N w x ρ ξ := by
  have hρ : (w,base x) + ρ • ((0:ℂ), eρ) = (w,x,ρ,0) := by
    ext <;> simp [base,eρ]
  have hξ : (w,base x) + ξ • ((0:ℂ), eξ) = (w,x,0,ξ) := by
    ext <;> simp [base,eξ]
  have hh : (w,x,ρ,(0:ℝ)) + ξ • ((0:ℂ), eξ) = (w,x,ρ,ξ) := by ext <;> simp [eξ]
  simpa only [hρ,hξ,hh,rest] using expansion hf (0,eρ) (0,eξ) (w,base x) N N ρ ξ

/-- The product bound and all regularity assumptions on the remainder in
Outer.double_remainder follow from smoothness of the original amplitude
and holomorphic dependence on the Mellin variable. -/
theorem analytic_rest {G : Amplitude} (hf : ContDiff ℝ ∞ G)
    {A C δ r : ℝ} {w₀ : ℂ} (k : ℂ) (hC : 1 ≤ C) (hA : C * (2*A) ≤ δ) (hδ : δ ≤ 1)
    (hd : ∀ p, DifferentiableOn ℂ (fun w => G (w,p)) (ball w₀ r)) :
    ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
      AnalyticOnNhd ℂ (fun z => ∫ x in corner A,
        weighted (radial z k) x.1 x.2 (outerIntegral C δ (d z k) (rest G N z) x))
        (ball w₀ r) := by
  obtain ⟨L,hL⟩ := truncation_order k w₀ r
  refine ⟨L, fun N hN => ?_⟩
  have hbase : Continuous base := by unfold base; fun_prop
  let K := closedBall w₀ r ×ˢ (base '' (Icc (0:ℝ) A ×ˢ Icc (0:ℝ) 2))
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_Icc.prod isCompact_Icc).image hbase)
  obtain ⟨M,hM,hb⟩ := uniform hf (0,eρ) (0,eξ) N N hK δ (1/C)
  have hc (z : ℂ) : Continuous (fun y : Space => rest G N z y.1 y.2.1 y.2.2) :=
    continuous_mixed hf (0,eρ) (0,eξ) N N
      (continuous_const.prodMk (hbase.comp continuous_fst)) (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)
  apply double_remainder k hC hA hδ hM isOpen_ball (hL N hN)
  · intro z
    have hpath : Measurable
        (fun y : (ℝ × ℝ) × ℝ => (y.1,y.2,y.1.1 * y.1.2 / y.2)) := by fun_prop
    have h := (hc z).measurable.comp hpath
    exact h
  · intro x hx z _
    have hpath : ContinuousOn (fun ρ : ℝ => (x,ρ,x.1*x.2/ρ)) (Icc (C*(x.1*x.2)) δ) := by
      apply ContinuousOn.prodMk continuousOn_const
      apply ContinuousOn.prodMk continuousOn_id
      exact continuousOn_const.div continuousOn_id (fun _ hρ =>
        ((mul_pos (zero_lt_one.trans_le hC) (mul_pos hx.1.1 hx.2.1)).trans_le hρ.1).ne')
    have h := (hc z).comp_continuousOn hpath
    exact h
  · intro x _ ρ _ z hz
    exact (parameter_mixed hf (fun p => (hd p).differentiableAt (isOpen_ball.mem_nhds hz))
      eρ eξ N N ρ (x.1*x.2/ρ) (base x)).differentiableWithinAt
  · intro x hx z hz
    exact hb (z,base x) ⟨ball_subset_closedBall hz,
      x, ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩, rfl⟩

end Cue.MixedTaylor

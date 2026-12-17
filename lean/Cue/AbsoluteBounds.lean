import Cue.AbsoluteDominant

/-! # Two real moments bound a whole strip after rescaling

The logarithm of the absolute value of the scaled angular kernel is
affine in Re k. Its maximum lies at one of the two real endpoints,
which can be chosen before t tends to zero. -/
noncomputable section
namespace Cue.AbsoluteBounds
open Complex Filter Set EdgeFactors AbsoluteDominant MeasureTheory
open Cone (w₄ w₃ w₂)
open Torus (cube)
open scoped Topology

variable {a b t x : ℝ} {k : ℂ}

private theorem powers (f : Face) (ht : 0 < t) (hx : 0 < x)
    (ha : a < k.re) (hb : k.re < b) :
    ‖(t:ℂ)^root f k‖ * ‖(x:ℂ)^k‖ ≤
      ‖(t:ℂ)^root f (a:ℂ)‖ * ‖(x:ℂ)^(a:ℂ)‖ +
      ‖(t:ℂ)^root f (b:ℂ)‖ * ‖(x:ℂ)^(b:ℂ)‖ := by
  have h (m c : ℝ) : Real.exp (m*k.re+c) ≤ Real.exp (m*a+c) + Real.exp (m*b+c) := by
    rcases le_total m 0 with hm|hm
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr
        (add_le_add_left (mul_le_mul_of_nonpos_left ha.le hm) c)) (Real.exp_pos _).le
    · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr
        (add_le_add_left (mul_le_mul_of_nonneg_left hb.le hm) c))
  simp only [norm_cpow_eq_rpow_re_of_pos ht,norm_cpow_eq_rpow_re_of_pos hx,
    Real.rpow_def_of_pos ht,Real.rpow_def_of_pos hx,ofReal_re,← Real.exp_add]
  cases f
  · convert h (Real.log x-4*Real.log t) (-9*Real.log t) using 2 <;>
      norm_num [root,w₄] <;> ring_nf
  · convert h (Real.log x-3*Real.log t) (-5*Real.log t) using 2 <;>
      norm_num [root,w₃] <;> ring_nf
  · convert h (Real.log x-2*Real.log t) (-5/2*Real.log t) using 2 <;>
      norm_num [root,w₂] <;> ring_nf

theorem strip (f : Face) (ha : a < k.re) (hb : k.re < b)
    (ht : 0 < t) (hs : 1+t ∈ EdgeWeak.I false) :
    ‖scaled f k t‖ ≤ ‖scaled f a t‖ + ‖scaled f b t‖ := by
  let W (z : ℂ) (u : ZeroLocus.Angles) :=
    ‖(t:ℂ)^root f z‖ * ‖WallSmooth.weight z (1+t) u‖
  have hi (z : ℂ) : IntegrableOn (W z) cube :=
    (FirstMoment.angular z hs).norm.const_mul _
  have hreal (d : ℝ) : ‖scaled f d t‖ =
      ‖WallSmooth.normFactor‖ * ∫ u in cube, W d u := by
    rw [scaled,norm_mul,MellinPositive.positive_integral,Complex.norm_of_nonneg
      (mul_nonneg MellinPositive.c_pos.le (integral_nonneg fun _ => norm_nonneg _))]
    rw [show WallSmooth.normFactor = (MellinPositive.c:ℂ) by
      unfold WallSmooth.normFactor MellinPositive.c;push_cast;rfl,
      Complex.norm_of_nonneg MellinPositive.c_pos.le]
    unfold W
    rw [integral_const_mul,mul_left_comm]
  rw [hreal a,hreal b,← mul_add,← integral_add (hi a) (hi b)]
  have hm : (∫ u in cube, W k u) ≤ ∫ u in cube, W a u + W b u := by
    apply integral_mono (hi k) ((hi a).add (hi b))
    intro u
    have hx : 0 < WeylAE.B (1+t) u :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (FirstMoment.nz hs u))
    simp only [Pi.add_apply,W,WallSmooth.weight,norm_mul,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (powers f ht hx ha hb) (norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
  change ‖(t:ℂ)^root f k * (WallSmooth.normFactor *
    ∫ u in cube, WallSmooth.weight k (1+t) u)‖ ≤ _
  unfold W
  rw [norm_mul,norm_mul,mul_left_comm,integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _))
    (norm_nonneg _)

theorem near : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 1+t ∈ EdgeWeak.I false := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 3/4 by norm_num))] with t ht hu
  change 0 < t at ht
  change t < 3/4 at hu
  exact ⟨ht,by norm_num [EdgeWeak.I,EdgeWeak.l,EdgeWeak.r,EdgeWeak.endpt,
    ResiduePhysical.sign];constructor <;> linarith⟩

theorem holomorphic (f : Face) (ht : 0 < t) (hs : 1+t ∈ EdgeWeak.I false) :
    Differentiable ℂ (fun z => scaled f z t) := by
  intro z
  have hd : Differentiable ℂ (root f) := by
    cases f
    · simp only [root];unfold w₄;fun_prop
    · simp only [root];unfold w₃;fun_prop
    · simp only [root];unfold w₂;fun_prop
  exact ((hd z).const_cpow (.inl (ofReal_ne_zero.mpr ht.ne'))).mul
    (FirstMoment.analytic hs z).differentiableAt

end Cue.AbsoluteBounds

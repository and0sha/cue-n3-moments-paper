import Cue.UnitaryPolynomial

/-! # Polynomial consequences of a common table of moments -/
noncomputable section
namespace Cue.WeylPolynomial
open Complex MeasureTheory WeylWords WeylModel UnitaryPolynomial
open scoped ComplexConjugate

abbrev Obs := ℂ → ℂ → ℂ

inductive Span : Obs → Prop
  | gen (p q a b : ℕ) : Span (word p q a b)
  | add {f g : Obs} : Span f → Span g → Span (fun x d => f x d + g x d)
  | scale {f : Obs} : Span f → (c : ℂ) → Span (fun x d => c*f x d)

variable {f g : Obs} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]

theorem Span.sub (hf : Span f) (hg : Span g) : Span (fun x d => f x d - g x d) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Span.times (hf : Span f) (p q a b : ℕ) :
    Span (fun x d => f x d * word p q a b x d) := by
  induction hf with
  | gen l m u v =>
    convert Span.gen (l+p) (m+q) (u+a) (v+b) using 1
    funext x d
    simp only [word,pow_add]
    ring
  | add _ _ ih ih' => simpa only [add_mul] using ih.add ih'
  | scale _ c ih => simpa only [mul_assoc] using ih.scale c

theorem Span.mul (hf : Span f) (hg : Span g) : Span (fun x d => f x d * g x d) := by
  induction hg with
  | gen p q a b => exact hf.times _ _ _ _
  | add _ _ ih ih' => simpa only [mul_add] using ih.add ih'
  | @scale g _ c ih =>
    rw [show (fun x d => f x d * (c*g x d)) = fun x d => c*(f x d*g x d) by
      funext x d;ring]
    exact ih.scale c

theorem Span.star (hf : Span f) : Span (fun x d => conj (f x d)) := by
  induction hf with
  | gen p q a b =>
    convert Span.gen q p b a using 1
    funext x d
    simp only [word,map_mul,map_pow,conj_conj]
    ring
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | scale _ c ih => simpa only [map_mul] using ih.scale (conj c)

theorem Span.pow (hf : Span f) (n : ℕ) : Span (fun x d => f x d ^ n) := by
  induction n with
  | zero => convert Span.gen 0 0 0 0 using 1;funext x d;simp [word]
  | succ n ih => simpa only [pow_succ] using ih.mul hf

omit [OpensMeasurableSpace X] in
theorem Span.continuous (hf : Span f) (m : Model X) :
    Continuous (fun t => f (m.tr t) (m.dt t)) := by
  induction hf with
  | gen p q a b =>
    exact (((m.ct.pow _).mul ((continuous_conj.comp m.ct).pow _)).mul
      (m.cd.pow _)).mul ((continuous_conj.comp m.cd).pow _)
  | add _ _ ih ih' => exact ih.add ih'
  | scale _ c ih => exact continuous_const.mul ih

theorem Span.agree (hf : Span f) {m : Model X} {m' : Model Y}
    (he : table m = table m') : mean m f = mean m' f := by
  induction hf with
  | gen p q a b => exact congrArg (fun h : Table => h p q a b) he
  | @add f g hf hg ih ih' =>
    unfold mean at *
    rw [integral_add (m.integrable (hf.continuous m)) (m.integrable (hg.continuous m)),
      integral_add (m'.integrable (hf.continuous m')) (m'.integrable (hg.continuous m')),ih,ih']
  | scale _ c ih =>
    unfold mean at *
    rw [integral_const_mul,integral_const_mul,ih]

theorem polynomial (z : ℂ) : Span (slope z) := by
  have hx : Span (fun x _ => x) := by convert Span.gen 1 0 0 0 using 1;funext x d;simp [word]
  have hd : Span (fun _ d => d) := by convert Span.gen 0 0 1 0 using 1;funext x d;simp [word]
  simpa only [neg_one_mul] using
    ((hx.star.scale (-1)).add ((hd.star.mul hx).scale (2*z))).sub (hd.star.scale (3*z^2))

theorem powers (z : ℂ) (n : ℕ) : Span (fun x d => ((‖slope z x d‖^2:ℝ):ℂ)^n) := by
  have h := polynomial z
  simpa only [Complex.mul_conj,← Complex.sq_norm] using (h.mul h.star).pow n

end Cue.WeylPolynomial

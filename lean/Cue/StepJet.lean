import Cue.StepEuler

/-! Second order Taylor arithmetic, with coefficient of degree two
normalized by the factorial. -/
noncomputable section
namespace Cue.StepJet
open StepEuler
open scoped ContDiff

abbrev Fn := ℝ → ℂ
def J (f : Fn) := iteratedDeriv 2 f 0 / 2

structure Has (f : Fn) (x y z : ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  val : f 0 = x
  first : deriv f 0 = y
  second : J f = z

variable {f g : Fn} {x y z u v w : ℂ}

theorem Has.convert (hf : Has f x y z) (a : x = u) (b : y = v) (c : z = w) :
    Has f u v w := a ▸ b ▸ c ▸ hf

theorem Has.add (hf : Has f x y z) (hg : Has g u v w) :
    Has (fun t => f t + g t) (x+u) (y+v) (z+w) := by
  obtain ⟨h,rfl,rfl,rfl⟩ := hf
  obtain ⟨h',rfl,rfl,rfl⟩ := hg
  refine ⟨h.add h',rfl,deriv_fun_add ((contDiff_infty_iff_deriv.mp h).1 _)
    ((contDiff_infty_iff_deriv.mp h').1 _),?_⟩
  have hn : ((2:ℕ):WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)
  rw [J,iteratedDeriv_fun_add (h.of_le hn).contDiffAt (h'.of_le hn).contDiffAt,add_div]
  rfl

theorem Has.mul (hf : Has f x y z) (hg : Has g u v w) :
    Has (fun t => f t * g t) (x*u) (y*u+x*v) (z*u+y*v+x*w) := by
  obtain ⟨h,rfl,rfl,rfl⟩ := hf
  obtain ⟨h',rfl,rfl,rfl⟩ := hg
  refine ⟨h.mul h',rfl,deriv_fun_mul ((contDiff_infty_iff_deriv.mp h).1 _)
    ((contDiff_infty_iff_deriv.mp h').1 _),?_⟩
  have hn : ((2:ℕ):WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)
  unfold J
  rw [iteratedDeriv_fun_mul (h.of_le hn).contDiffAt (h'.of_le hn).contDiffAt]
  norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_one]
  ring

theorem known (h : ContDiff ℝ ∞ f) : Has f (f 0) (deriv f 0) (J f) :=
  ⟨h,rfl,rfl,rfl⟩

theorem C (x : ℂ) : Has (fun _ => x) x 0 0 := by
  exact ⟨contDiff_const,rfl,by simp,by simp [J,iteratedDeriv_succ]⟩

theorem id : Has (fun t => (t:ℂ)) 0 1 0 := by
  have h : deriv (fun t : ℝ => (t:ℂ)) = fun _ => 1 := by
    funext t
    change deriv (Complex.ofRealCLM) t = 1
    simp
  exact ⟨Complex.ofRealCLM.contDiff,Complex.ofReal_zero,by rw [h],
    by simp [J,iteratedDeriv_succ,h]⟩

theorem Has.raise (hf : Has f x y z) (r : ℂ) :
    Has (StepEuler.raise r f) (r*x) ((r+1)*y+r*x) ((r+2)*z+(r+1)*y) := by
  have hh : Has (deriv f) y (2*z) (J (deriv f)) :=
    ⟨(contDiff_infty_iff_deriv.mp hf.smooth).2,hf.first,by
      rw [← hf.second,J,iteratedDeriv_succ,iteratedDeriv_one]
      ring,rfl⟩
  exact (((C 1).add id).mul (((C r).mul hf).add (id.mul hh))).convert
    (by ring) (by ring) (by ring)

theorem expand (hf : ContDiff ℝ ∞ f) :
    Has (fun t : ℝ => x + t*y + (t:ℂ)^2*z + (t:ℂ)^3*f t) x y z := by
  have h := (((C x).add (id.mul (C y))).add ((id.mul id).mul (C z))).add
    (((id.mul id).mul id).mul (known hf))
  simpa [pow_succ] using h

theorem vanish_eq (hf : Has f x y z) (hg : Has g u v w)
    (h : ∀ n, iteratedDeriv n (fun t => f t - g t) 0 = 0) :
    x = u ∧ y = v ∧ z = w := by
  have he (n : ℕ) : iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
    have hn : ((n:ℕ):WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (n:ℕ∞) ≤ ⊤ from le_top)
    have hx := h n
    rw [iteratedDeriv_fun_sub (hf.smooth.of_le hn).contDiffAt
      (hg.smooth.of_le hn).contDiffAt,sub_eq_zero] at hx
    exact hx
  rw [← hf.val,← hf.first,← hf.second,← hg.val,← hg.first,← hg.second]
  exact ⟨by simpa using he 0,by simpa using he 1,by rw [J,he];rfl⟩

end Cue.StepJet

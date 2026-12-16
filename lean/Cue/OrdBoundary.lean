import Cue.OrdKernel

/-! # A polynomial test with a single surviving boundary jet -/
noncomputable section
namespace Cue.OrdBoundary
open OrdBase OrdKernel Complex Set
open scoped Topology ContDiff

variable {l s a : ℝ} {f g : ℝ → ℂ} {k : ℂ} {j m : ℕ}

theorem pow_jet (hg : ContDiff ℝ ∞ g) {n : ℕ} (hj : j ≤ n) :
    iteratedDeriv j (fun x : ℝ => ((x:ℂ)-a)^n * g x) a =
      if j = n then (n.factorial:ℂ) * g a else 0 := by
  induction n generalizing j g with
  | zero => simp [show j = 0 by omega]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      let G (x : ℝ) := ((n:ℂ)+1) * g x + ((x:ℂ)-a) * deriv g x
      have hG : ContDiff ℝ ∞ G := (contDiff_const.mul hg).add
        ((ofRealCLM.contDiff.sub contDiff_const).mul (contDiff_infty_iff_deriv.mp hg).2)
      have he : deriv (fun x : ℝ => ((x:ℂ)-a)^(n+1) * g x) =
          fun x : ℝ => ((x:ℂ)-a)^n * G x := by
        funext x
        have hx : HasDerivAt (fun u : ℝ => (u:ℂ) - a) 1 x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (a:ℂ)
        rw [((hx.fun_pow _).fun_mul (((contDiff_infty_iff_deriv.mp hg).1 x).hasDerivAt)).deriv]
        simp only [G,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
        ring
      rw [iteratedDeriv_succ',he,ih hG (by omega)]
      simp only [Nat.succ.injEq,G,sub_self,zero_mul,add_zero,Nat.factorial_succ,Nat.cast_mul,
        Nat.cast_succ]
      split <;> ring

theorem left (hj : j < 6) (k : ℂ) (l s : ℝ) (m : ℕ) :
    iteratedDeriv j (weighted l m k s) l = 0 := by
  let g (x : ℝ) := q k m x * ((x:ℂ)-s)^5
  have hg : ContDiff ℝ ∞ g := ((coeff m).radial k s).mul
    ((ofRealCLM.contDiff.sub contDiff_const).pow _)
  rw [show weighted l m k s = fun x : ℝ => ((x:ℂ)-l)^6 * g x by
    funext;unfold g weighted test;ring,pow_jet hg hj.le,if_neg hj.ne]

theorem right (hj : j ≤ 5) (k : ℂ) (l s : ℝ) (m : ℕ) :
    iteratedDeriv j (weighted l m k s) s =
      if j = 5 then 120 * (q k m s * ((s:ℂ)-l)^6) else 0 := by
  let g (x : ℝ) := q k m x * ((x:ℂ)-l)^6
  have hg : ContDiff ℝ ∞ g := ((coeff m).radial k s).mul
    ((ofRealCLM.contDiff.sub contDiff_const).pow _)
  rw [show weighted l m k s = fun x : ℝ => ((x:ℂ)-s)^5 * g x by
    funext;unfold g weighted test;ring,pow_jet hg hj]
  norm_num [g,Nat.factorial]

theorem local_jet {x : ℝ} (hf : ContDiffAt ℝ 6 f x) (hj : j ≤ 6) :
    ContDiffAt ℝ ((6-j:ℕ):WithTop ℕ∞) (iteratedDeriv j f) x := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (ih (by omega)).derivWithin (by exact_mod_cast (show 6-(j+1)+1 ≤ 6-j by omega))

theorem regular (hf : ∀ x ∈ uIcc l s, ContDiffAt ℝ 6 f x) (hj : j ≤ 6) :
    ContinuousOn (iteratedDeriv j f) (uIcc l s) :=
  fun x hx => (local_jet (hf x hx) hj).continuousAt.continuousWithinAt

theorem parts (hf : ∀ x ∈ uIcc l s, ContDiffAt ℝ 6 f x) (hg : ContDiff ℝ ∞ g)
    (hj : j ≤ 6) (hl : ∀ m, m < j → iteratedDeriv m g l = 0)
    (hs : ∀ m, m+1 < j → iteratedDeriv m g s = 0) :
    (∫ u in l..s, g u * iteratedDeriv j f u) =
      (if j = 0 then 0 else (-1:ℂ)^(j-1) * iteratedDeriv (j-1) g s * f s) +
      (-1:ℂ)^j * ∫ u in l..s, iteratedDeriv j g u * f u := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    have hc := regular hf hj
    have hd (x : ℝ) (hx : x ∈ uIcc l s) := OrdEuler.deriv_at (hf x hx) (j := j) hj
    obtain ⟨dg,hg'⟩ := contDiff_infty_iff_deriv.mp hg
    rw [iteratedDeriv_succ] at hc ⊢
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => (dg x).hasDerivAt) (fun x h => (hd x h).hasDerivAt)
      (hg'.continuous.intervalIntegrable l s) hc.intervalIntegrable]
    have hl' : g l = 0 := by simpa using hl 0 (Nat.zero_lt_succ _)
    have hi := ih hg' (by omega) (fun m h => by rw [← iteratedDeriv_succ'];exact hl _ (by omega))
      (fun m h => by rw [← iteratedDeriv_succ'];exact hs _ (by omega))
    rw [hl',hi]
    simp only [← iteratedDeriv_succ']
    by_cases h : j = 0
    · subst j;simp;ring
    have hs' : g s = 0 := by simpa using hs 0 (by omega)
    simp only [if_neg h,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,hs',zero_mul,sub_zero]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j),pow_succ,
      show (-1:ℂ)^j = (-1:ℂ)^(j-1) * (-1) by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring

def scale (l s : ℝ) := (120:ℂ) * ((s:ℂ)-l)^6

theorem one (hf : ∀ x ∈ uIcc l s, ContDiffAt ℝ 6 f x) (hj : j ≤ 6) (k : ℂ) :
    (∫ u in l..s, weighted l j k s u * iteratedDeriv j f u) =
      (if j = 6 then -(scale l s * q k 6 s * f s) else 0) +
      ∫ u in l..s, f u * ((-1:ℂ)^j * iteratedDeriv j (weighted l j k s) u) := by
  rw [parts hf ((supported l j).radial k s) hj (fun m hm => left (by omega) _ _ _ _)
    (fun m hm => by rw [right (by omega),if_neg (by omega)])]
  congr 1
  · rw [right (by omega)]
    by_cases h : j = 6
    · subst j;norm_num [scale];ring_nf;simp
    · simp [h,show j - 1 ≠ 5 by omega]
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun u _ => by ring)

theorem reconstruct (hf : ∀ x ∈ uIcc l s, ContDiffAt ℝ 6 f x)
    (he : ∀ x ∈ uIcc l s, ∑ j ∈ Finset.range 7, q k j x * iteratedDeriv j f x = 0) :
    (∫ u in l..s, f u * dual l k s u) = scale l s * q k 6 s * f s := by
  have hz : (∑ j ∈ Finset.range 7, ∫ u in l..s,
      weighted l j k s u * iteratedDeriv j f u) = 0 := by
    rw [← intervalIntegral.integral_finset_sum]
    · apply (intervalIntegral.integral_congr (g := fun _ => (0:ℂ)) ?_).trans
        intervalIntegral.integral_zero
      intro u hu
      rw [← mul_zero (test l s u),← he u hu,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by unfold weighted;ring)
    · intro j hj
      exact (((supported l j).radial k s).continuous.continuousOn.mul
        (regular hf (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).intervalIntegrable
  rw [Finset.sum_congr rfl (fun j hj => one hf (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) k),
    Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (by decide : 6 ∈ Finset.range 7)] at hz
  simp only [dual,Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · exact neg_add_eq_zero.mp hz |>.symm
  · intro j _
    exact ((show ContinuousOn f (uIcc l s) from fun x hx =>
      (hf x hx).continuousAt.continuousWithinAt).mul (continuous_const.mul
        ((contDiff_iff_iteratedDeriv.mp ((supported l j).radial k s)).1 j le_top)).continuousOn).intervalIntegrable

end Cue.OrdBoundary

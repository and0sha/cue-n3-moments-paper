import Cue.SharpRec

/-!
# Multiplicities of the sharp shift denominator

Each translate is a product of seven linear factors. Group these
into four blocks with distinct roots modulo the integers within
each block. This gives a common order bound on every half-plane.
-/
noncomputable section
namespace Cue.SharpPoles

open Filter SharpShift CommonDen
open scoped Topology

def seq (j n : ℕ) (z : ℂ) :=
  ∏ i ∈ Finset.range n, (z + i + 1 + (j:ℂ)/4)

def Clears (f : ℂ → ℂ) (a : ℂ) (m : ℕ) :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ ∀ᶠ z in 𝓝 a, g z * f z = (z-a)^m

variable {f g : ℂ → ℂ} {a : ℂ} {m n j : ℕ}

theorem Clears.mul (hf : Clears f a m) (hg : Clears g a n) :
    Clears (fun z => f z * g z) a (m+n) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  refine ⟨fun z => u z * v z,hu.mul hv,?_⟩
  filter_upwards [he,hv'] with z h h'
  rw [mul_mul_mul_comm,h,h',pow_add]

theorem unit (hf : AnalyticAt ℂ f a) (h : f a ≠ 0) : Clears f a 0 := by
  refine ⟨fun z => (f z)⁻¹,hf.inv h,?_⟩
  filter_upwards [hf.continuousAt.eventually_ne h] with z hz
  rw [inv_mul_cancel₀ hz,pow_zero]

theorem seq_analytic (j n : ℕ) (a : ℂ) : AnalyticAt ℂ (seq j n) a := by
  refine Differentiable.analyticAt ?_ _
  unfold seq
  fun_prop

theorem seq_zero (h : seq j n a = 0) :
    ∃ i : ℕ, i < n ∧ a + i + 1 + (j:ℂ)/4 = 0 := by
  by_contra! h₁
  exact Finset.prod_ne_zero_iff.mpr (fun i hi => h₁ i (Finset.mem_range.mp hi)) h

theorem distinct {b c : ℕ} (h : seq b n a = 0) (h' : seq c n a = 0) : b % 4 = c % 4 := by
  obtain ⟨i,_,hi⟩ := seq_zero h
  obtain ⟨l,_,hl⟩ := seq_zero h'
  have hx : 4*(i:ℂ)+b = 4*(l:ℂ)+c := by linear_combination 4*hi - 4*hl
  have hy : 4*i+b = 4*l+c := by exact_mod_cast hx
  omega

theorem simple (a : ℂ) (j n : ℕ) : Clears (seq j n) a 1 := by
  induction n with
  | zero =>
    exact ⟨fun z => z-a,analyticAt_id.sub analyticAt_const,Eventually.of_forall fun _ => by simp [seq]⟩
  | succ n ih =>
    let h := fun z : ℂ => z + n + 1 + (j:ℂ)/4
    have e : seq j (n+1) = fun z => seq j n z * h z := by
      funext z
      exact Finset.prod_range_succ _ _
    rw [e]
    by_cases h₀ : h a = 0
    · have hn : seq j n a ≠ 0 := by
        intro he
        obtain ⟨i,hi,hz⟩ := seq_zero he
        unfold h at h₀
        have he' : (n:ℂ) = i := by linear_combination h₀ - hz
        exact hi.ne (Nat.cast_injective (R := ℂ) he'.symm)
      have h₁ : Clears h a 1 := by
        refine ⟨fun _ => 1,analyticAt_const,Eventually.of_forall fun z => ?_⟩
        rw [one_mul,pow_one]
        unfold h at *
        linear_combination h₀
      exact (unit (seq_analytic _ _ _) hn).mul h₁
    · have hh : AnalyticAt ℂ h a := by unfold h; fun_prop
      exact ih.mul (unit hh h₀)

theorem merge (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hf' : Clears f a 1) (hg' : Clears g a 1) (h : f a = 0 → g a ≠ 0) :
    Clears (fun z => f z * g z) a 1 := by
  by_cases ht : f a = 0
  · exact hf'.mul (unit hg (h ht))
  exact (unit hf ht).mul hg'

def offset (_z : ℂ) := (576:ℂ) * ↑SharpData.scale

theorem factorization (n : ℕ) : denom beta n = fun z =>
    (offset z)^n * (((seq 0 n z * seq 14 n z) * seq 13 n z) *
      (seq 0 n z * seq 6 n z) * seq 4 n z * seq 8 n z) := by
  funext z
  have he (x : ℂ) : beta x =
      offset z * (((x + (0:ℂ)/4) * (x+14/4) * (x+13/4)) *
        ((x+0/4) * (x+6/4)) * (x+4/4) * (x+8/4)) := by
    unfold beta ShiftIdentity.constant SharpData.factor offset
    ring
  simp only [denom,he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,seq]
  push_cast
  rfl

theorem four (n : ℕ) (a : ℂ) : Clears (denom beta n) a 4 := by
  have hs := simple a
  have ha (i j : ℕ) (h : i%4 ≠ j%4) : Clears (fun z => seq i n z * seq j n z) a 1 :=
    merge (seq_analytic _ _ _) (seq_analytic _ _ _) (hs i n) (hs j n)
      (fun h₁ h₂ => h (distinct h₁ h₂))
  have h₁ := merge ((seq_analytic 0 n a).mul (seq_analytic 14 n a)) (seq_analytic 13 n a)
    (ha 0 14 (by decide)) (hs 13 n) (by
      intro hh hh'
      rcases mul_eq_zero.mp hh with h|h
      · exact (by decide : 0%4 ≠ 13%4) (distinct h hh')
      · exact (by decide : 14%4 ≠ 13%4) (distinct h hh'))
  have h₂ := ha 0 6 (by decide)
  have h₀ : Clears (fun z => (offset z)^n) a 0 := by
    unfold offset
    apply unit analyticAt_const
    apply pow_ne_zero
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by decide))
  rw [factorization]
  exact h₀.mul (((h₁.mul h₂).mul (hs 4 n)).mul (hs 8 n))

/-- The possible parameters lie on a quarter-integer grid. -/
def Candidate (a : ℂ) := ∃ j : ℕ, a = -1 - (j:ℂ)/4

theorem pole (h : denom beta n a = 0) : Candidate a := by
  by_contra hc
  have hv (j : ℕ) : seq j n a ≠ 0 := by
    intro hz
    obtain ⟨i,_,hi⟩ := seq_zero hz
    apply hc
    refine ⟨4*i+j,?_⟩
    push_cast
    linear_combination hi
  have ho : offset a ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by decide))
  rw [factorization] at h
  exact (mul_ne_zero (pow_ne_zero _ ho)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hv 0) (hv 14))
      (hv 13)) (mul_ne_zero (hv 0) (hv 6))) (hv 4)) (hv 8))) h

theorem rational (h : Candidate a) : ∃ q : ℚ, q ≤ -1 ∧ a = (q:ℂ) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨-1-(j:ℚ)/4,sub_le_self _ (by positivity),?_⟩
  simpa using hj

theorem outside (h : -1 < a.re) : ¬ Candidate a := by
  rintro ⟨j,rfl⟩
  norm_num at h
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- A nonzero leading coefficient on a test cannot have order above four. -/
theorem bound {y : ℂ → ℂ} (hy : AnalyticAt ℂ y a) (hne : y a ≠ 0)
    (hg : AnalyticAt ℂ g a)
    (he : ∀ᶠ z in 𝓝[≠] a, y z = (z-a)^m * f z)
    (hd : ∀ᶠ z in 𝓝[≠] a, denom beta n z * f z = g z) : m ≤ 4 := by
  by_contra! h
  obtain ⟨v,hv,hr⟩ := four n a
  have ha : AnalyticAt ℂ (fun z => (z-a)^(m-4) * (v z * g z)) a :=
    (((analyticAt_id.sub analyticAt_const).pow _).mul (hv.mul hg))
  have hh : ∀ᶠ z in 𝓝[≠] a, y z = (z-a)^(m-4) * (v z * g z) := by
    filter_upwards [he,hd,mem_nhdsWithin_of_mem_nhds hr] with z h₁ h₂ h₃
    rw [h₁,← h₂,← mul_assoc (v z),h₃,← mul_assoc,← pow_add,Nat.sub_add_cancel h.le]
  have hv' := ((hy.frequently_eq_iff_eventually_eq ha).mp hh.frequently).self_of_nhds
  exact hne (hv'.trans (by rw [sub_self,zero_pow (by omega : m-4 ≠ 0),zero_mul]))

end Cue.SharpPoles

import Cue.EdgeResidue

/-!
# Uniform order bounds for all Mellin poles

Every factor of the indicial polynomial produces an arithmetic
progression of possible poles. On each progression at most one
denominator vanishes at any prescribed point. Coincident progressions
are counted separately.
-/
noncomputable section
namespace Cue.EdgeOrder
open Filter EdgeData Cone EdgeRec EdgeMellin EdgeResidue ResidueParameter
open scoped Topology

variable {p a k : ℂ} {m n : ℕ} {D E : ℂ → ℂ}

/-- Analytic cancellation of the denominator D after multiplication
by m powers of the local coordinate. -/
def Cancels (p : ℂ) (m : ℕ) (D : ℂ → ℂ) :=
  ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ ∀ᶠ w in 𝓝 p, H w * D w = (w-p)^m

theorem Cancels.mul (h : Cancels p m D) (h' : Cancels p n E) :
    Cancels p (m+n) (fun w => D w * E w) := by
  obtain ⟨F,hf,he⟩ := h
  obtain ⟨G,hg,he'⟩ := h'
  refine ⟨_,hf.mul hg,?_⟩
  filter_upwards [he,he'] with w hw hw'
  simp only [Pi.mul_apply,pow_add,← hw,← hw']
  ring

theorem Cancels.unit (hd : AnalyticAt ℂ D p) (hn : D p ≠ 0) (m : ℕ) :
    Cancels p m D := by
  refine ⟨fun w => (w-p)^m / D w,((analyticAt_id.sub analyticAt_const).pow m).div hd hn,?_⟩
  filter_upwards [hd.continuousAt.eventually_ne hn] with w hw
  exact div_mul_cancel₀ _ hw

def row (a : ℂ) (n : ℕ) (w : ℂ) := ∏ j ∈ Finset.range n, (w + j - a)

theorem chain (n : ℕ) (h : ∀ j : ℕ, p + j = a → 0 < m) :
    Cancels p m (row a n) := by
  have hd (s : Finset ℕ) :
      AnalyticAt ℂ (fun w => ∏ j ∈ s, (w + j - a)) p := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact analyticAt_const
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact ((analyticAt_id.add analyticAt_const).sub analyticAt_const).mul ih
  by_cases hx : ∃ j ∈ Finset.range n, p + j = a
  · obtain ⟨j,hj,he⟩ := hx
    have hm := h j he
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hn : (∏ t ∈ (Finset.range n).erase j, (p+t-a)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro t ht
      apply sub_ne_zero.mpr
      intro h'
      exact (Finset.mem_erase.mp ht).1 (by exact_mod_cast add_left_cancel (h'.trans he.symm))
    obtain ⟨H,hH,hE⟩ := Cancels.unit (hd ((Finset.range n).erase j)) hn m
    refine ⟨H,hH,?_⟩
    filter_upwards [hE] with w hw
    rw [row,← Finset.prod_erase_mul _ _ hj,← mul_assoc,hw,pow_succ]
    rw [show w+j-a = w-p by rw [← he];ring]
  apply Cancels.unit (hd (Finset.range n))
  exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun he => hx ⟨j,hj,he⟩

theorem denominator (k : ℂ) (n : ℕ) (w : ℂ) :
    CommonDen.denom (ind k) n (w-1) =
      (2*c k)^n * row 0 n w * row (-1) n w * row (-2) n w *
        row (w₄ k) n w * row (w₃ k) n w * row (w₂ k) n w := by
  unfold CommonDen.denom row
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.prod_range_succ,pow_succ,ih]
    unfold ind w₄ w₃ w₂
    ring

def Clears (k p : ℂ) (m : ℕ) :=
  ∀ n : ℕ, Cancels p m (fun w => CommonDen.denom (ind k) n (w-1))

theorem combine (hk : -1 < k.re) {m₀ m₁ m₂ m₄ m₃ mₚ : ℕ}
    (h₀ : ∀ j : ℕ, p + j = 0 → 0 < m₀)
    (h₁ : ∀ j : ℕ, p + j = -1 → 0 < m₁)
    (h₂ : ∀ j : ℕ, p + j = -2 → 0 < m₂)
    (h₄ : ∀ j : ℕ, p + j = w₄ k → 0 < m₄)
    (h₃ : ∀ j : ℕ, p + j = w₃ k → 0 < m₃)
    (hₚ : ∀ j : ℕ, p + j = w₂ k → 0 < mₚ) :
    Clears k p (0+m₀+m₁+m₂+m₄+m₃+mₚ) := by
  intro n
  have hc : c k ≠ 0 := by
    intro h
    apply EdgeRec.nz hk (show 0 < (1:ℂ).re by norm_num)
    simp [ind,h]
  have h : Cancels p 0 (fun _ => (2*c k)^n) :=
    Cancels.unit analyticAt_const (pow_ne_zero _ (mul_ne_zero (by norm_num) hc)) _
  simp only [denominator]
  exact (((((h.mul (chain n h₀)).mul (chain n h₁)).mul (chain n h₂)).mul
    (chain n h₄)).mul (chain n h₃)).mul (chain n hₚ)

/-- The analytic germ after clearing at most m powers of w-p. -/
def OrderLE (F : ℂ → ℂ) (p : ℂ) (m : ℕ) :=
  ∃ G : ℂ → ℂ, AnalyticAt ℂ G p ∧ ∀ᶠ w in 𝓝[≠] p, G w = (w-p)^m * F w

theorem order (i : Bool) (hk : -1 < k.re) (h : Clears k p m) :
    OrderLE (transform i k) p m := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-p.re)
  have hn' : 0 < p.re + n := by linarith
  obtain ⟨H,hH,he⟩ := h (n+1)
  refine ⟨_,hH.mul (numerator_w i hk hn'),?_⟩
  have hp : ∀ᶠ w in 𝓝 p, 0 < w.re + (n:ℝ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).mem_nhds hn'
  have ht : Tendsto (fun w : ℂ => w-1) (𝓝[≠] p) (𝓝[≠] (p-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.sub continuousAt_const).continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun e => hw (by simpa using congrArg (fun t : ℂ => t+1) e)
  have ha := CommonDen.punctured (ind k) (entire k) (nz hk (by norm_num)) (n+1) (p-1)
  filter_upwards [ht.eventually ha,mem_nhdsWithin_of_mem_nhds he,
    mem_nhdsWithin_of_mem_nhds hp] with w hw he' hx
  have h' := CommonDen.formula (initial (i := i) k) (EdgeRec.next k) (ind k)
    (EdgeRec.analytic hk) (entire k) (recurrence hk) (profile i) (n+1) (w-1)
    (by rw [Complex.sub_re,Complex.one_re];push_cast;linarith) hw
  change H w * numerator i n k w = _
  rw [numerator,← h',← mul_assoc,he']
  rfl

theorem six (i : Bool) (hk : -1 < k.re) (p : ℂ) : OrderLE (transform i k) p 6 :=
  order i hk (combine hk (m₀ := 1) (m₁ := 1) (m₂ := 1) (m₄ := 1) (m₃ := 1)
    (mₚ := 1) (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide))

end Cue.EdgeOrder

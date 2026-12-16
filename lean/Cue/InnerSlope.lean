import Cue.InnerCenter

/-!
# Smooth divided differences of the exact radial adjustment

Factoring after recentering requires a genuine two-point divided
difference, including the diagonal through the vanishing scale.
We construct it by closure under the elementary operations in B.
-/
noncomputable section
namespace Cue.InnerSlope
open TripleCone Set Filter
open scoped Topology ContDiff

abbrev Args := (ℝ × ℝ) × ℝ × ℝ
abbrev Fn := ℝ → ℝ → ℝ → ℝ

def left (f : Fn) (p : Args) := f p.1.1 p.1.2 p.2.1
def right (f : Fn) (p : Args) := f p.1.1 p.1.2 p.2.2
def tip (a v : ℝ) : Args := ((a,v),0,0)

def OK (f : Fn) :=
  ∃ s : Args → ℝ, ∀ a v : ℝ, ContDiffAt ℝ ∞ (left f) (tip a v) ∧
    ContDiffAt ℝ ∞ (right f) (tip a v) ∧ ContDiffAt ℝ ∞ s (tip a v) ∧
    ∀ᶠ p in 𝓝 (tip a v), left f p - right f p = (p.2.1-p.2.2)*s p

variable {f g : Fn}

theorem fixed {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : OK (fun a v _ => h (a,v)) := by
  refine ⟨fun _ => 0, fun a v => ⟨hh.contDiffAt.comp _ contDiffAt_fst,
    hh.contDiffAt.comp _ contDiffAt_fst,contDiffAt_const,?_⟩⟩
  exact Eventually.of_forall (fun p => by simp [left,right])

theorem const (x : ℝ) : OK (fun _ _ _ => x) :=
  fixed (h := fun _ => x) contDiff_const

theorem x : OK (fun _ _ z => z) :=
  ⟨fun _ => 1, fun _ _ => ⟨contDiffAt_snd.fst,contDiffAt_snd.snd,contDiffAt_const,
    Eventually.of_forall fun _ => (mul_one _).symm⟩⟩

theorem OK.add (hf : OK f) (hg : OK g) : OK (fun a v z => f a v z + g a v z) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨fun p => s p + t p,fun a v => ?_⟩
  obtain ⟨hl,hr,hd,he⟩ := hs a v
  obtain ⟨hl',hr',hd',he'⟩ := ht a v
  refine ⟨hl.add hl',hr.add hr',hd.add hd',?_⟩
  filter_upwards [he,he'] with p h h'
  change left f p + left g p - (right f p + right g p) = _
  linear_combination h + h'

theorem OK.mul (hf : OK f) (hg : OK g) : OK (fun a v z => f a v z * g a v z) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨fun p => s p * left g p + right f p * t p, fun a v => ?_⟩
  obtain ⟨hl,hr,hd,he⟩ := hs a v
  obtain ⟨hl',hr',hd',he'⟩ := ht a v
  refine ⟨hl.mul hl',hr.mul hr',(hd.mul hl').add (hr.mul hd'),?_⟩
  filter_upwards [he,he'] with p h h'
  change left f p * left g p - right f p * right g p = _
  linear_combination left g p * h + right f p * h'

theorem OK.sub (hf : OK f) (hg : OK g) : OK (fun a v z => f a v z - g a v z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem OK.sq (hf : OK f) : OK (fun a v z => f a v z ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem OK.inv (hf : OK f) (hn : ∀ a v, f a v 0 ≠ 0) :
    OK (fun a v z => (f a v z)⁻¹) := by
  obtain ⟨s,hs⟩ := hf
  refine ⟨fun p => -(s p) / (left f p * right f p), fun a v => ?_⟩
  obtain ⟨hl,hr,hd,he⟩ := hs a v
  have hl₀ : left f (tip a v) ≠ 0 := hn a v
  have hr₀ : right f (tip a v) ≠ 0 := hn a v
  refine ⟨hl.inv hl₀,hr.inv hr₀,hd.neg.div (hl.mul hr) (mul_ne_zero hl₀ hr₀),?_⟩
  filter_upwards [he, hl.continuousAt.eventually_ne hl₀,hr.continuousAt.eventually_ne hr₀]
    with p h h₁ h₂
  change (left f p)⁻¹ - (right f p)⁻¹ = _
  field_simp
  linear_combination -h

theorem OK.div (hf : OK f) (hg : OK g) (hn : ∀ a v, g a v 0 ≠ 0) :
    OK (fun a v z => f a v z / g a v z) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

theorem OK.sqrt (hf : OK f) (hn : ∀ a v, 0 < f a v 0) :
    OK (fun a v z => Real.sqrt (f a v z)) := by
  obtain ⟨s,hs⟩ := hf
  refine ⟨fun p => s p / (Real.sqrt (left f p) + Real.sqrt (right f p)), fun a v => ?_⟩
  obtain ⟨hl,hr,hd,he⟩ := hs a v
  have hl₀ : 0 < left f (tip a v) := hn a v
  have hr₀ : 0 < right f (tip a v) := hn a v
  have hl' := hl.sqrt hl₀.ne'
  have hr' := hr.sqrt hr₀.ne'
  refine ⟨hl',hr',hd.div (hl'.add hr') (add_pos (Real.sqrt_pos.mpr hl₀)
    (Real.sqrt_pos.mpr hr₀)).ne',?_⟩
  filter_upwards [he,hl.continuousAt.eventually (lt_mem_nhds hl₀),
    hr.continuousAt.eventually (lt_mem_nhds hr₀)] with p h h₁ h₂
  change Real.sqrt (left f p) - Real.sqrt (right f p) = _
  have hm := (add_pos (Real.sqrt_pos.mpr h₁) (Real.sqrt_pos.mpr h₂)).ne'
  rw [← mul_div_assoc,eq_div_iff hm,← h,mul_comm,← sq_sub_sq, Real.sq_sqrt h₁.le,Real.sq_sqrt h₂.le]

theorem ok_B (σ : ℝ) : OK (B σ) := by
  have ha : OK (fun a _ _ => a) := fixed (h := Prod.fst) contDiff_fst
  have hv : OK (fun _ v _ => v) := fixed (h := Prod.snd) contDiff_snd
  have hd : OK (fun a _ z => denom σ a z) :=
    (const 1).add (((const (2*σ)).mul ha).mul x)
  have ht : OK (fun a _ z => T σ a z 0) :=
    (const 3).add (((const 0).sub ((const 3).mul x.sq)).div hd (by simp [denom]))
  have hr : OK (fun a _ z => root (T σ a z 0)) :=
    (ht.sqrt (by norm_num [T])).div (const (Real.sqrt 3)) (by intros; positivity)
  have hc := const (root 3)
  have hs : OK (fun a v z => TripleCone.slope (T σ a z 0) 3 v) :=
    (const (-1)).add ((((const 2).mul ((const 1).sub hv)).mul
       ((hr.sq.add (hr.mul hc)).add hc.sq)).div ((const 3).mul (hr.add hc))
       (by norm_num [T, root_three]))
  exact ((const 1).add (((const 3).mul hs).div hd (by simp [denom]))).div (const 2) (by norm_num)

def S (σ : ℝ) (p : Args) :=
  let b := p.2.1
  let c := p.2.2
  1 + σ*p.1.1*((b+c)*left (B σ) p+c^2*(ok_B σ).choose p)

theorem slope (σ a v : ℝ) : ContDiffAt ℝ ∞ (S σ) (tip a v) ∧ S σ (tip a v) = 1 ∧
    ∀ᶠ p in 𝓝 (tip a v),
      adjust σ p.1.1 p.1.2 p.2.1 - adjust σ p.1.1 p.1.2 p.2.2 =
        (p.2.1-p.2.2)*S σ p := by
  obtain ⟨hl,_,hd,he⟩ := (ok_B σ).choose_spec a v
  refine ⟨contDiffAt_const.add ((contDiffAt_const.mul contDiffAt_fst.fst).mul
    (((contDiffAt_snd.fst.add contDiffAt_snd.snd).mul hl).add
      ((contDiffAt_snd.snd.pow 2).mul hd))), by simp [S,tip],?_⟩
  filter_upwards [he] with p h
  unfold S adjust
  simp only [left,right] at h ⊢
  linear_combination σ*p.1.1*p.2.2^2*h

end Cue.InnerSlope

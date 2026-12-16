import Cue.IContInterior
import Cue.IContCoeff

/-! # Continuation of the full scaled inner integral

A tube about q=0 works for both signs, all the auxiliary variables and
all Mellin orders. The transverse singularity is allowed inside the tube.
-/
noncomputable section
namespace Cue.IContActual

open IContBase IContSplit InnerFactor MeasureTheory Set Filter Mellin ConeInner TripleCone
open scoped Topology ContDiff

variable {σ q : ℝ} {k : ℂ} {b : Z} {H : Envelope}

abbrev Y := ℝ × Z × Z
def tubeSet := params ×ˢ (Icc (-(1/2:ℝ)) (1/2) ×ˢ line)

def radial (p : Y) := p.1*p.2.2.1
def transverse (p : Y) := p.1*p.2.2.2
def component (σ : ℝ) (p : Y) :=
  inside σ p.2.1.1 p.2.1.2 p.1 p.2.2.1 p.2.2.2
def normSq (σ : ℝ) (p : Y) := p.2.2.2^2 + component σ p ^ 2

def good (σ : ℝ) (p : Y) :=
  denom σ p.2.1.1 (radial p) ≠ 0 ∧ 0 < T σ p.2.1.1 (radial p) (transverse p) ∧
    0 < T σ p.2.1.1 (radial p) 0 ∧ 0 < normSq σ p

theorem positive (hs : σ = 1 ∨ σ = -1) {p : Z × Z} (hp : p ∈ tubeSet) :
    0 < normSq σ (0,p) := by
  have h : 0 < 1+σ*p.2.1 := by
    obtain ⟨h₁,h₂⟩ := hp.2.1
    rcases hs with rfl|rfl <;> linarith
  unfold normSq
  by_cases ht : p.2.2 = 0
  · have h' : component σ (0,p) ≠ 0 := by
      simpa [component,inside,ht,add_comm] using h.ne'
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _)

theorem tube (hs : σ = 1 ∨ σ = -1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ tubeSet, ∀ q ∈ Icc 0 δ, good σ (q,p) := by
  have hc : IsCompact tubeSet :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  apply InnerTaylor.tube hc
  intro p hp
  let x : Y := (0,p)
  have hd : ContinuousAt (fun y : Y => denom σ y.2.1.1 (radial y)) x := by
    unfold denom radial; fun_prop
  have hh : denom σ x.2.1.1 (radial x) ≠ 0 := by simp [denom,radial,x]
  have ht : ContinuousAt (fun y : Y => T σ y.2.1.1 (radial y) (transverse y)) x :=
    (smooth_T (n := 1) contDiffAt_snd.fst.fst (contDiffAt_fst.mul contDiffAt_snd.snd.fst)
      (contDiffAt_fst.mul contDiffAt_snd.snd.snd) hh).continuousAt
  have ht' : ContinuousAt (fun y : Y => T σ y.2.1.1 (radial y) 0) x :=
    (smooth_T (n := 1) contDiffAt_snd.fst.fst (contDiffAt_fst.mul contDiffAt_snd.snd.fst)
      contDiffAt_const hh).continuousAt
  have h₁ : 0 < T σ x.2.1.1 (radial x) (transverse x) := by norm_num [T,x,radial,transverse]
  have h₂ : 0 < T σ x.2.1.1 (radial x) 0 := by norm_num [T,x,radial]
  have hu : ContinuousAt (component σ) x :=
    (smooth_inside σ contDiffAt_snd.fst.fst contDiffAt_snd.fst.snd contDiffAt_fst
      contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd rfl).continuousAt
  have hn : ContinuousAt (normSq σ) x := (continuousAt_snd.snd.snd.pow 2).add (hu.pow 2)
  exact (hd.eventually_ne hh).and ((ht.eventually (lt_mem_nhds h₁)).and
    ((ht'.eventually (lt_mem_nhds h₂)).and (hn.eventually (lt_mem_nhds (positive hs hp)))))

def core (H : Envelope) (σ : ℝ) (k : ℂ) (p : Y) := (normSq σ p:ℂ)^k * H p

theorem smooth (hH : ContDiff ℝ ∞ H) (k : ℂ) {p : Y} (hp : good σ p) :
    ContDiffAt ℝ ∞ (core H σ k) p := by
  obtain ⟨hd,ht,h₀,h⟩ := hp
  have hr : ContDiffAt ℝ ∞ radial p := contDiffAt_fst.mul contDiffAt_snd.snd.fst
  have hz : ContDiffAt ℝ ∞ transverse p := contDiffAt_fst.mul contDiffAt_snd.snd.snd
  have hb := smooth_B (σ := σ) contDiffAt_snd.fst.fst
    (contDiffAt_snd.fst.snd (x := p)) hr hd h₀
  have hw := smooth_W (σ := σ) contDiffAt_snd.fst.fst
    (contDiffAt_snd.fst.snd (x := p)) hr hz hd ht h₀
  have hi : ContDiffAt ℝ ∞ (component σ) p := by
    unfold component inside
    exact (contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_snd.snd.fst.add
      ((((contDiffAt_const.mul contDiffAt_snd.fst.fst).mul contDiffAt_fst).mul
        (contDiffAt_snd.snd.fst.pow 2)).mul hb))).add contDiffAt_const)).add
      ((contDiffAt_snd.fst.fst.mul contDiffAt_snd.snd.snd).mul hw)
  exact (IContCoeff.smooth_power (f := normSq σ)
    ((contDiffAt_snd.snd.snd.pow 2).add (hi.pow 2)) h k).mul hH.contDiffAt

def amplitude (H : Envelope) (σ : ℝ) (k : ℂ) (q : ℝ) (b z : Z) :=
  core H σ k (q,b,z)

theorem raw_eq (H : Envelope) (σ : ℝ) (k w : ℂ) (q : ℝ) (b : Z) :
    raw H σ k w q b = weight w (amplitude H σ k q b) := by
  funext z
  simp only [raw,weight,amplitude,core,normSq,component,Complex.sq_norm,
    Complex.normSq_apply,model,mul_assoc]
  simp only [sq]

theorem off (h : InnerExpansion.Supported H) (hb : b ∈ params) (σ : ℝ) (k : ℂ) (q : ℝ) :
    Off (amplitude H σ k q b) := by
  intro z hy hz
  have he : H (q,b,z) = 0 := by
    by_contra hn
    have hh := (h q b hb z hy.le hn).2
    exact hz ⟨⟨hy.le,by nlinarith [sq_nonneg z.2]⟩,
      by nlinarith [sq_nonneg z.1],by nlinarith [sq_nonneg z.1]⟩
  rw [amplitude,core,he,mul_zero]


def ac (H : Envelope) (σ : ℝ) (k : ℂ) (q : ℝ) (b : Z) :=
  AC (amplitude H σ k q b) (amplitude H σ k q b)

theorem near (hH : ContDiff ℝ ∞ H) (hs : σ = 1 ∨ σ = -1) (k : ℂ) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params, Near (amplitude H σ k q b) := by
  obtain ⟨δ,hδ,h⟩ := tube hs
  filter_upwards [Icc_mem_nhdsGT hδ] with q hq
  intro b hb z hz ht
  have hc := smooth hH k (h (b,z) ⟨hb,abs_le.mp hz,ht⟩ q hq)
  exact hc.comp (f := fun x => (q,b,x)) z (contDiffAt_const.prodMk
    (contDiffAt_const.prodMk contDiffAt_id))

theorem at_one (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params, Integrable (amplitude H σ k q b) halfPlane := by
  let G : InnerParameters.Weight := fun p => H p.2
  have hG : ContDiff ℝ ∞ G := hH.comp contDiff_snd
  have hd : ({(k,1)} : Set InnerMajorant.Param) ⊆ InnerMajorant.Domain :=
    singleton_subset_iff.mpr ⟨hk,by simp⟩
  obtain ⟨_,_,hu⟩ := InnerUniform.absolute hG (fun _ _ => h) hs isCompact_singleton hd 0
  filter_upwards [hu] with q hq
  intro b hb
  have he : raw H σ k 1 q b = amplitude H σ k q b := by
    funext z
    simp [raw_eq, weight]
  rw [← he]
  exact (hq (k,1) (mem_singleton _) b hb).1

theorem actual (hH : ContDiff ℝ ∞ H) (h : InnerExpansion.Supported H)
    (hs : σ = 1 ∨ σ = -1) (hk : -1 < k.re) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ b ∈ params,
      (∀ w : ℂ, 0 < w.re → Integrable (raw H σ k w q b) halfPlane) ∧
      Extends (fun w => ∫ z, raw H σ k w q b z ∂halfPlane) (ac H σ k q b) ∧
      ∀ n : ℕ, Endpoint.HasResidue (ac H σ k q b) (-↑n)
        ((deriv^[n] (profile (truncated (amplitude H σ k q b)))) 0 / (n.factorial:ℂ)) := by
  filter_upwards [near hH hs k, at_one hH h hs hk] with q hq hi
  intro b hb
  have hh : Match (amplitude H σ k q b) (amplitude H σ k q b) := fun _ _ _ _ => rfl
  have ho := off h hb σ k q
  simp_rw [raw_eq]
  exact ⟨fun _ hw => IContInterior.integrable (hq b hb) ho hh (hi b hb) hw,
    IContInterior.continuation (hq b hb) ho hh (hi b hb),
    IContInterior.residue (hq b hb) (hi b hb)⟩

end Cue.IContActual

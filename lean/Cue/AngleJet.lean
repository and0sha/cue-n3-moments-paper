import Cue.AngleShift

/-! # Radial jets, analytic in the exponent and jointly continuous -/
noncomputable section
namespace Cue.AngleJet
open Filter Set Complex
open scoped ContDiff Topology

abbrev Family := ℂ → ℝ → ℂ

def jet (F : Family) (j : ℕ) (z : ℂ) (s : ℝ) := iteratedDeriv j (F z) s

structure Basic (F : Family) (k : ℂ) : Prop where
  par : ∀ s, AnalyticAt ℂ (fun z => F z s) k
  joint : ∀ s, ContinuousAt (fun p : ℂ × ℝ => F p.1 p.2) (k,s)

structure Reg (n : ℕ) (F : Family) (k : ℂ) : Prop where
  smooth : ∀ᶠ z in 𝓝 k, ContDiff ℝ n (F z)
  good : ∀ j ≤ n, Basic (jet F j) k

variable {n j : ℕ} {k : ℂ} {F G : Family} {c : ℂ → ℂ}

theorem Basic.add (hf : Basic F k) (hg : Basic G k) :
    Basic (fun z s => F z s + G z s) k :=
  ⟨fun t => (hf.par t).add (hg.par t),fun t => (hf.joint t).add (hg.joint t)⟩

theorem Basic.sub (hf : Basic F k) (hg : Basic G k) :
    Basic (fun z s => F z s - G z s) k :=
  ⟨fun t => (hf.par t).sub (hg.par t),fun t => (hf.joint t).sub (hg.joint t)⟩

theorem Basic.mul (hf : Basic F k) (hc : AnalyticAt ℂ c k) :
    Basic (fun z s => c z * F z s) k :=
  ⟨fun t => hc.mul (hf.par t),fun t =>
    (hc.continuousAt.comp (continuousAt_fst (p := (k,t)))).mul (hf.joint t)⟩

theorem Basic.change (hf : Basic F (c k)) (hc : AnalyticAt ℂ c k) :
    Basic (fun z => F (c z)) k :=
  ⟨fun t => (hf.par t).comp hc,fun t =>
    (hf.joint t).comp (x := (k,t)) (f := fun p : ℂ × ℝ => (c p.1,p.2))
      ((hc.continuousAt.comp (continuousAt_fst (p := (k,t)))).prodMk continuousAt_snd)⟩

theorem Basic.congr (hf : Basic F k) (he : ∀ᶠ z in 𝓝 k, ∀ s, F z s = G z s) :
    Basic G k := by
  refine ⟨fun s => (hf.par s).congr (he.mono fun _ h => h s),fun s => (hf.joint s).congr ?_⟩
  filter_upwards [(continuousAt_fst (p := (k,s))).eventually he] with p hp using hp p.2

theorem Reg.basic (hf : Reg n F k) : Basic F k := by
  simpa only [jet,iteratedDeriv_zero] using hf.good 0 (Nat.zero_le _)

theorem Reg.cd (hf : Reg n F k) : ContDiff ℝ n (F k) := hf.smooth.self_of_nhds

theorem Reg.add (hf : Reg n F k) (hg : Reg n G k) :
    Reg n (fun z s => F z s + G z s) k := by
  refine ⟨(hf.smooth.and hg.smooth).mono fun z h => h.1.add h.2,fun j hj => ?_⟩
  apply ((hf.good j hj).add (hg.good j hj)).congr
  filter_upwards [hf.smooth,hg.smooth] with z hz hz' t
  have hle : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  exact (iteratedDeriv_fun_add (hz.of_le hle).contDiffAt (hz'.of_le hle).contDiffAt).symm

theorem Reg.sub (hf : Reg n F k) (hg : Reg n G k) :
    Reg n (fun z s => F z s - G z s) k := by
  refine ⟨(hf.smooth.and hg.smooth).mono fun z h => h.1.sub h.2,fun j hj => ?_⟩
  apply ((hf.good j hj).sub (hg.good j hj)).congr
  filter_upwards [hf.smooth,hg.smooth] with z hz hz' t
  have hle : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  exact (iteratedDeriv_fun_sub (hz.of_le hle).contDiffAt (hz'.of_le hle).contDiffAt).symm

theorem Reg.mul (hf : Reg n F k) (hc : AnalyticAt ℂ c k) :
    Reg n (fun z s => c z * F z s) k := by
  refine ⟨hf.smooth.mono fun z h => contDiff_const.mul h,fun j hj => ?_⟩
  apply ((hf.good j hj).mul hc).congr
  exact Eventually.of_forall fun z t => (iteratedDeriv_const_mul_field (c z) (F z)).symm

theorem Reg.change (hf : Reg n F (c k)) (hc : AnalyticAt ℂ c k) :
    Reg n (fun z => F (c z)) k :=
  ⟨hc.continuousAt.eventually hf.smooth,fun j hj => (hf.good j hj).change hc⟩

theorem Reg.congr (hf : Reg n F k) (he : F =ᶠ[𝓝 k] G) : Reg n G k := by
  refine ⟨(hf.smooth.and he).mono fun z h => h.2 ▸ h.1,fun j hj => ?_⟩
  exact (hf.good j hj).congr (he.mono fun z hz t => by unfold jet;rw [hz])

theorem succ (hs : ∀ᶠ z in 𝓝 k, ContDiff ℝ (↑(n+1 : ℕ)) (F z))
    (hb : Basic F k) (hd : Reg n (fun z => deriv (F z)) k) :
    Reg (n+1) F k := by
  refine ⟨hs,?_⟩
  rintro (_|j) hj
  · simpa only [jet,iteratedDeriv_zero] using hb
  · rw [show jet F (j+1) = jet (fun z => deriv (F z)) j by
      funext z t
      simp only [jet,iteratedDeriv_succ']]
    exact hd.good j (Nat.le_of_succ_le_succ hj)

end Cue.AngleJet

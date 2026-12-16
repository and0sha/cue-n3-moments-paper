import Cue.StepEuler

/-! Cubic remainders for both Euler operator rows, checked in the sparse
integer polynomial ring. All explicit coefficients only depend on k. -/
namespace Cue.StepPoly
open Poly Input Period EdgeData

def row (b : Bool) := if b then SharpData.q else SharpData.p

def drop (p : Poly) (n : ℕ) := ((fun q => (divD q).reduce)^[n]) p
def head (p : Poly) := (p - D*divD p).reduce

def z (b : Bool) (j m : ℕ) := head (drop ((row b j * D^3).reduce) (j+m))
def tail₃ (b : Bool) (j : ℕ) := drop ((row b j * D^3).reduce) (j+3)
def mult := drop dn[0]! 1
def scale := 1152*k^2*(k+1)*(k+2)*(2*k+7)*(4*k+13)
def pureK (p : Poly) := ∀ t ∈ p.terms,
  t.1.a = 0 ∧ t.1.b = 0 ∧ t.1.c = 0 ∧ t.1.d = 0 ∧ t.1.u = 0

instance (p : Poly) : Decidable (pureK p) := by unfold pureK; infer_instance

private theorem verified : ∀ b : Bool, ∀ j : Fin 8,
    check (row b j * D^3)
      (D^j.val*(z b j 0 + D*z b j 1 + D^2*z b j 2 + D^3*tail₃ b j)) = true ∧
    pureK (z b j 0) ∧ pureK (z b j 1) ∧ pureK (z b j 2) := by native_decide

private theorem leading :
    check dn[0]! (D*mult) = true ∧
    check mult (scale + D*drop dn[0]! 2) = true := by native_decide

noncomputable section
open scoped ContDiff

def E (v x y z : ℂ) := Period.atPoint ![x,y,z,0,v,0]

theorem ev_pure {p : Poly} (hp : pureK p) (v u x y z : ℂ) :
    E v x y z p.denote = ev v u p := by
  rcases p with ⟨l⟩
  change ∀ t ∈ l, _ at hp
  change E v x y z (denL l) = Period.atPoint (Gauge.coordinates v u) (denL l)
  induction l with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨m,r⟩ := t
    obtain ⟨ha,hb,hc,hd,hu⟩ := hp (m,r) (List.mem_cons_self ..)
    rw [denL_cons,map_add,map_add,ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))]
    unfold E Period.atPoint Poly.denT
    rw [MvPolynomial.eval₂Hom_monomial,MvPolynomial.eval₂Hom_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 2
    apply Finset.prod_congr rfl
    intro i _
    rw [Exps.idx_apply]
    dsimp only at ha hb hc hu
    fin_cases i <;> simp [Exps.get,ha,hb,hc,hu,Gauge.coordinates]

def q (b : Bool) (j : ℕ) (v : ℂ) (x : ℝ) :=
  ev v 0 (z b j 0) + x * ev v 0 (z b j 1) + (x:ℂ)^2 * ev v 0 (z b j 2) +
    (x:ℂ)^3 * ev v (1+x) (tail₃ b j)

theorem specialize (b : Bool) {j : ℕ} (hj : j < 8) (m : ℕ) (hm : m < 3)
    (v x y t : ℂ) : E v x y t (z b j m).denote = ev v 0 (z b j m) := by
  apply ev_pure
  obtain ⟨h₀,h₁,h₂⟩ := (verified b ⟨j,hj⟩).2
  interval_cases m <;> assumption

theorem regular (b : Bool) {j : ℕ} (hj : j < 8) (v : ℂ) (x : ℝ) :
    ev v (1+x) (row b j) * (x:ℂ)^3 = (x:ℂ)^j * q b j v x := by
  have h := congrArg (Period.atPoint (Gauge.coordinates v (1+x))) (sound _ _
    (verified b ⟨j,hj⟩).1)
  have ht (m : ℕ) (hm : m < 3) : ev v (1+x) (z b j m) = ev v 0 (z b j m) :=
    (ev_pure (p := z b j m) (by
      obtain ⟨h₀,h₁,h₂⟩ := (verified b ⟨j,hj⟩).2
      interval_cases m <;> assumption) _ _ 0 0 0).symm.trans (specialize b hj m hm _ _ _ _)
  have hD : ev v (1+x) D = (x:ℂ) := by
    simp [D,ev,Period.u,Period.atPoint,Period.nat_1,Gauge.coordinates]
  unfold q
  unfold ev at hD ht ⊢
  simpa only [denote_mul,denote_pow,denote_add,map_mul,map_add,map_pow,hD,
    ht 0 (by decide),ht 1 (by decide),ht 2 (by decide)] using h

def d (v : ℂ) := 1152*v^2*(v+1)*(v+2)*(2*v+7)*(4*v+13)

theorem denominator (v : ℂ) (x : ℝ) :
    ev v (1+x) dn[0]! = x * ev v (1+x) mult := by
  have h := congrArg (Period.atPoint (Gauge.coordinates v (1+x))) (sound _ _ leading.1)
  have hD : ev v (1+x) D = (x:ℂ) := by
    simp [D,ev,Period.u,Period.atPoint,Period.nat_1,Gauge.coordinates]
  unfold ev at hD ⊢
  simpa only [denote_mul,map_mul,hD] using h

theorem at_zero (v : ℂ) : ev v 1 mult = d v := by
  have hD : ev v 1 D = 0 := by
    simp [D,ev,Period.u,Period.atPoint,Period.nat_1,Gauge.coordinates]
  unfold ev at hD ⊢
  rw [sound _ _ leading.2,denote_add,denote_mul,map_add,map_mul,hD,zero_mul,add_zero]
  simp only [scale,d,k,denote_mul,denote_pow,denote_add,Period.nat_1,Period.nat_2,
    Period.nat_4,denote_ofNat 7,denote_ofNat 13,denote_ofNat 1152,map_add,map_mul,map_pow,
    map_one,map_ofNat,Period.atPoint,denote_var,MvPolynomial.eval₂Hom_X']
  simp [Gauge.coordinates]

end

end Cue.StepPoly

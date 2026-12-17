import Cue.Theorem31
import Lean.Util.CollectAxioms

/-!
# Trust audit for Theorem 3.1 in isolation

Check the intended statement and the exact axiom set of the final proof.
Verify that all ten arithmetic steps remain on its dependency path.
Also check every project module imported by the theorem for new
assumptions and native Boolean reduction.
-/

-- Detect stale Lake products if any embedded data file has changed.
example : Cue.Input.uSource = (include_str "../../data/operator_L_u.txt") := rfl
example : Cue.Input.sSource = (include_str "../../data/operator_L_s.txt") := rfl
example : Cue.Input.mSource = (include_str "../../data/certificate.json") := rfl
example : Cue.Input.upSource = (include_str "../../data/certificate_up.json") := rfl
example : Cue.Input.dnSource = (include_str "../../data/certificate_down.json") := rfl
example : Cue.Input.cySource = (include_str "../../data/certificate_cy.json") := rfl
example : Cue.Input.upShift = (include_str "../../data/shift_up.json") := rfl
example : Cue.Input.dnShift = (include_str "../../data/shift_down.json") := rfl

example : Cue.SharpData.source = (include_str "../descent/sharp.json") := rfl

example : Cue.Theorem31.Statement := Cue.Theorem31.complete

-- Independent statement checks. Restate the two requested conclusions
-- using the matrix determinant and the Euler derivatives directly.
noncomputable section
namespace MomentAudit
open MeasureTheory Matrix Set
open scoped Cue.UnitaryBase ContDiff

def integrand (k : ℂ) (s : ℝ) (A : Matrix.unitaryGroup (Fin 3) ℂ) :=
  (‖deriv (fun z : ℂ => (1 - z • A.valᴴ).det) (Real.sqrt s : ℂ)‖ : ℂ) ^ (2*k)

def M (k : ℂ) (s : ℝ) := ∫ A, integrand k s A ∂Cue.UnitaryBase.μ
def F (k : ℂ) (u : ℝ) := (9:ℂ)^(-k) * (u:ℂ)^(2*k) * M k u⁻¹
def θ (f : ℝ → ℂ) (s : ℝ) := (s:ℂ) * deriv f s
def δ (f : ℂ → ℂ) (s : ℂ) := s * deriv f s

example (k : ℂ) (s : ℝ) (hk : -1 < k.re) (hs : 0 < s) (ht : s < 1) (hn : s ≠ 1/9) :
    Integrable (integrand k s) Cue.UnitaryBase.μ ∧
    ContDiffAt ℝ ∞ (M k) s ∧ ContDiffAt ℝ 6 (F k) s⁻¹ ∧
    (∑ j ∈ Finset.range 7, Cue.Gauge.q k j s * (θ^[j] (M k)) s) = 0 ∧
    (∑ j ∈ Finset.range 7, Cue.Gauge.p k j ((s⁻¹:ℝ):ℂ) * (θ^[j] (F k)) s⁻¹) = 0 := by
  obtain ⟨hi,_,hu,he⟩ := Cue.Theorem31.complete.interior k s hs ht hn hk
  exact ⟨hi,(Cue.Theorem31.complete.smooth k s ⟨hs,ht,hn⟩ hk).1,hu,he⟩

example : ∃ G : ℂ → ℂ → ℂ,
    (∀ k z : ℂ, -1 < k.re → ‖z‖ < 1/9 →
      AnalyticAt ℂ (fun p : ℂ × ℂ => G p.1 p.2) (k,z)) ∧
    (∀ k : ℂ, -1 < k.re → ∀ s ∈ Ico (0:ℝ) (1/9),
      Integrable (integrand k s) Cue.UnitaryBase.μ ∧ G k s = M k s) ∧
    (∀ k z : ℂ, -1 < k.re → ‖z‖ < 1/9 →
      (∑ j ∈ Finset.range 7, Cue.Gauge.q k j z * (δ^[j] (G k)) z) = 0) := by
  obtain ⟨G,ha,hm,he,_⟩ := Cue.Theorem31.complete.origin
  exact ⟨G,ha,hm,he⟩

end MomentAudit
end

-- Independent file reads and reconstruction checks. No result of this
-- command occurs in a proof term.
set_option maxHeartbeats 0 in
run_cmd do
  unless Cue.Input.parsed && Cue.Input.matchesFiles &&
      Cue.Packed.sameTable Cue.SharpData.data Cue.SharpData.parse do
    throwError "The reconstructed integer tables differ from the input files."
  unless Cue.Period.certify 5389 (Cue.Period.lhs Cue.Input.mainF) Cue.Period.rhs do
    throwError "Unexpected sparse moment identity or support count."
  unless Cue.Period.certify 5372 (Cue.Period.shiftLHS Cue.Input.downF false)
      Cue.Period.shiftDownRHS do
    throwError "Unexpected sparse descending identity or support count."
  Lean.logInfo "PASS: integer tables and independent sparse checks (5389 and 5372 terms)."

-- Equal integer evaluations alone must never suffice. At e₀ = 1 the
-- two terms agree, but their homogeneous degrees differ. The second
-- example exceeds the permitted coefficient bound.
open Cue.Packed in
example : Witness.verify ⟨10,2,1,1⟩ Model.e₀ 1 = false := by decide +kernel
open Cue.Packed in
example : Witness.verify ⟨2,1,1,1⟩ 2 2 = false := by decide +kernel

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let (_, deps) := ((CollectAxioms.collect ``Cue.Theorem31.complete).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for a in deps.axioms do
    unless allowed.contains a do throwError "Unexpected axiom {a}"
  for a in allowed do
    unless deps.axioms.contains a do throwError "Missing expected axiom {a}"
  let calculations := #[
    `Cue.Certificates.degreeBounds, `Cue.Certificates.gauge_all,
    `Cue.Certificates.leading_factor, `Cue.Certificates.moment_check,
    `Cue.Certificates.shift_check, `Cue.DownField.degree_c,
    `Cue.FieldAlgebra.degree_c, `Cue.Lowering.univariate,
    `Cue.SharpData.denominator, `Cue.SharpData.identities]
  let mut found : NameSet := {}
  let mut reached : NameSet := {}
  let mut total := 0
  let mut modules := 0
  let mut proofs := 0
  let mut allProofs : CollectAxioms.State := deps
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Cue).isPrefixOf mod do continue
    modules := modules + 1
    for ci in data.constants do
      if ci matches .axiomInfo _ then throwError "Project axiom {ci.name}"
      let refs := ci.getUsedConstantsAsSet
      if refs.contains ``Lean.ofReduceBool || refs.contains ``Lean.trustCompiler then
        throwError "Native dependency in {ci.name}"
      unless ci matches .thmInfo _ do continue
      proofs := proofs + 1
      if deps.visited.contains ci.name && !reached.contains ci.name then
        reached := reached.insert ci.name
        total := total + 1
        found := found.insert (privateToUserName ci.name)
      let (_, more) := ((CollectAxioms.collect ci.name).run env).run allProofs
      allProofs := more
  for a in allProofs.axioms do
    unless allowed.contains a do throwError "Unexpected axiom in an imported proof: {a}"
  for name in calculations do
    unless found.contains name do throwError "Missing arithmetic step {name}"
  logInfo m!"PASS: the final proof uses all {calculations.size} arithmetic steps."
  logInfo m!"PASS: {total} reachable project theorems, {proofs} theorem entries in {modules} project modules, zero native checks."

#print axioms Cue.Theorem31.complete

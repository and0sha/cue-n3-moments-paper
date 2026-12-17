import Cue.Theorem31
import Lean.Util.CollectAxioms

/-!
# Trust audit for Theorem 3.1 in isolation

Check that the final theorem is closed and has the intended type.
Traverse only the declarations reachable from its type and proof.
Each direct use of native Boolean reduction must belong to one of the
ten listed certificate calculations. The generated helper names and
private namespace prefixes may differ between Lean releases.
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

example : Cue.DescentData.source = (include_str "../descent/certificate.json") := rfl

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

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let (_, deps) := ((CollectAxioms.collect ``Cue.Theorem31.complete).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound, `Lean.ofReduceBool, `Lean.trustCompiler]
  for a in deps.axioms do
    unless allowed.contains a do throwError "Unexpected axiom {a}"
  let certificates := #[
    `Cue.Certificates.degreeBounds, `Cue.Certificates.gauge_all,
    `Cue.Certificates.leading_factor, `Cue.Certificates.moment_check,
    `Cue.Certificates.shift_down, `Cue.DownField.degree_c,
    `Cue.FieldAlgebra.degree_c, `Cue.Lowering.univariate,
    `Cue.SharpData.denominator, `Cue.SharpData.identities]
  let mut native : Array Name := #[]
  let mut total := 0
  for name in deps.visited do
    let some ci := env.checked.get.find? name | throwError "Missing declaration {name}"
    if ci.getUsedConstantsAsSet.contains ``Lean.ofReduceBool then
      let some cert := certificates.find? (·.isPrefixOf (privateToUserName name))
        | throwError "Unexpected native dependency {name}"
      if native.contains cert then throwError "Multiple native checks under {cert}"
      native := native.push cert
    if ci matches .thmInfo _ then
      if let some idx := env.getModuleIdxFor? name then
        if (`Cue).isPrefixOf env.header.moduleNames[idx.toNat]! then
          total := total + 1
  for cert in certificates do
    unless native.contains cert do throwError "Missing certificate {cert}"
    logInfo m!"  {cert}"
  logInfo m!"PASS: Theorem 3.1 reaches {total} project theorems (including generated proofs) and {native.size} direct native checks."

#print axioms Cue.Theorem31.complete

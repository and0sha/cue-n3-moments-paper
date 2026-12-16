import Cue
import Lean.Util.CollectAxioms

/-!
This is a separate executable audit of the imported theorems.
The numerical count refers to the statements listed here.
Run from lean/ with "lake env lean audit/Audit.lean".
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

open Lean in
run_cmd do
  let pureClaims := #[
    ``Cue.Poly.sound, ``Cue.Poly.denote_mul, ``Cue.Poly.denote_diff,
    ``Cue.Period.certify_sound, ``Cue.Period.EA_HA, ``Cue.Period.tangent,
    ``Cue.Period.tangent_axes, ``Cue.Period.logarithmic, ``Cue.Period.discriminant_weights,
    ``Cue.Period.q_succ, ``Cue.Period.weighted_sum, ``Cue.Identity.q_eq, ``Cue.Identity.Y_eq,
    ``Cue.Period.eval_reverse11, ``Cue.Period.eval_gaugeCoeff,
    ``Cue.Euler.eq31, ``Cue.Euler.iterate_gauge, ``Cue.Euler.operator_factor,
    ``Cue.Euler.shifted_binomial, ``Cue.Euler.transformed_expansion, ``Cue.Euler.eq32_iff,
    ``Cue.Laurent.continueFromHalfPlane, ``Cue.Laurent.regularValue, ``Cue.Laurent.coeff_eq,
    ``Cue.Laurent.meromorphicResidual, ``Cue.Laurent.continueEquation,
    ``Cue.Laurent.compareCoefficients, ``Cue.Laurent.poleAndFinitePart,
    ``Cue.Cone.endpoint_denominators, ``Cue.Cone.pole_coefficients, ``Cue.Cone.face_exponents,
    ``Cue.Cone.face_real_parts, ``Cue.Cone.avoid_taylor, ``Cue.Cone.avoid_radial,
    ``Cue.Cone.avoid_translates, ``Cue.Cone.angular_counterterm_ne_zero, ``Cue.Cone.match_constants,
    ``Cue.Cone.cancel_cutoff, ``Cue.Cone.angle_derivative, ``Cue.Cone.chord, ``Cue.Cone.angular_weight,
    ``Cue.Cone.cone_value, ``Cue.Cone.cone_derivative, ``Cue.Cone.triple_chart,
    ``Cue.Cone.inner_zero, ``Cue.Cone.scaled_weight, ``Cue.Cone.recombine, ``Cue.Cone.endpoint_limits,
    ``Cue.Mellin.sineRatio₂, ``Cue.Mellin.sineRatio₃, ``Cue.Mellin.betaReduction,
    ``Cue.Mellin.scaledRatios, ``Cue.Mellin.beta_eq_integral, ``Cue.Mellin.radialFactor_ne,
    ``Cue.Mellin.pairFactor_ne, ``Cue.Mellin.gammaRatios, ``Cue.Mellin.pairExterior,
    ``Cue.Mellin.beta_meromorphic, ``Cue.Mellin.split_meromorphic, ``Cue.Mellin.split_original,
    ``Cue.Mellin.angular_meromorphic, ``Cue.Mellin.angular_original,
    ``Cue.Mellin.firstExterior_ne, ``Cue.Mellin.frozen_normsq, ``Cue.Mellin.frozen_invariant,
    ``Cue.Mellin.firstRatio, ``Cue.Mellin.modelRatios, ``Cue.Mellin.connectionRatios]
  let computedClaims := #[
    ``Cue.Certificates.inputs, ``Cue.Certificates.degreeBounds, ``Cue.Certificates.degree_u,
    ``Cue.Certificates.gauge_all, ``Cue.Certificates.gauge, ``Cue.Certificates.leading_factor,
    ``Cue.Certificates.moment_check, ``Cue.Certificates.moment32, ``Cue.Identity.divergence,
    ``Cue.Identity.specialize, ``Cue.Certificates.shift_down, ``Cue.Certificates.shift_up,
    ``Cue.Certificates.flat56, ``Cue.Gauge.coefficients, ``Cue.Gauge.factor32, ``Cue.Gauge.eq32_iff]
  let base := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  -- Share the visitor state within each group, as the proofs import
  -- overlapping parts of Mathlib. Use a fresh state for each group.
  for (names, allowed) in [(pureClaims, base),
      (computedClaims, base ++ #[`Lean.trustCompiler, `Lean.ofReduceBool])] do
    let visit : CollectAxioms.M Unit := names.forM CollectAxioms.collect
    let (_, state) := (visit.run env).run {}
    for a in state.axioms do
      unless allowed.contains a do
        throwError "Unexpected axiom {a} in group of {names.size} declarations"
    logInfo m!"{names.size} declarations: {state.axioms}"
  logInfo m!"PASS: {pureClaims.size} kernel checks, {computedClaims.size} checks allowing native evaluation."

#check Cue.Identity.divergence
#check Cue.Gauge.eq32_iff
#check Cue.Laurent.poleAndFinitePart
#check Cue.Mellin.connectionRatios

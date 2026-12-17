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

example : Cue.DescentData.source = (include_str "../descent/certificate.json") := rfl

example : Cue.SharpData.source = (include_str "../descent/sharp.json") := rfl

-- Limit the size of each array expression passed to the code generator.
private def auditPureClaims1 : Array Lean.Name := #[
    ``Cue.AbsoluteAnchor.polar, ``Cue.AbsoluteAnchor.section_value, ``Cue.AbsoluteAnchor.frozen_value,
    ``Cue.AbsoluteAnchor.value, ``Cue.AbsoluteBeta.common, ``Cue.AbsoluteBeta.pairPower,
    ``Cue.AbsoluteBeta.radialPower, ``Cue.AbsoluteBlend.dp, ``Cue.AbsoluteBlend.pos,
    ``Cue.AbsoluteBlend.derivative, ``Cue.AbsoluteBlend.integral, ``Cue.AbsoluteBounds.strip,
    ``Cue.AbsoluteBounds.near, ``Cue.AbsoluteBounds.holomorphic, ``Cue.AbsoluteBridge.room,
    ``Cue.AbsoluteBridge.analyticN, ``Cue.AbsoluteCharts.sub, ``Cue.AbsoluteCharts.shifted,
    ``Cue.AbsoluteCoalesce.mode_analytic, ``Cue.AbsoluteCoalesce.mode_deriv,
    ``Cue.AbsoluteCoalesce.circle, ``Cue.AbsoluteCoalesce.mode_growth,
    ``Cue.AbsoluteCoalesce.moment_growth, ``Cue.AbsoluteCoalesce.specified,
    ``Cue.AbsoluteCoalesce.combined, ``Cue.AbsoluteCoalesce.difference, ``Cue.AbsoluteCollision.cont,
    ``Cue.AbsoluteCollision.finish, ``Cue.AbsoluteDecay.positive, ``Cue.AbsoluteDecay.small_t,
    ``Cue.AbsoluteDecay.w_mul, ``Cue.AbsoluteDecay.w_norm, ``Cue.AbsoluteDecay.w_power,
    ``Cue.AbsoluteDecay.w_t, ``Cue.AbsoluteDecay.w_zero, ``Cue.AbsoluteDecay.w_shift,
    ``Cue.AbsoluteDecay.Small.congr, ``Cue.AbsoluteDecay.Small.add, ``Cue.AbsoluteDecay.Small.sub,
    ``Cue.AbsoluteDecay.Small.shift, ``Cue.AbsoluteDecay.decay, ``Cue.AbsoluteDecay.slow,
    ``Cue.AbsoluteDecay.correction, ``Cue.AbsoluteDominant.isOpen_region, ``Cue.AbsoluteDouble.agreement,
    ``Cue.AbsoluteDouble.meromorphic, ``Cue.AbsoluteDouble.principal, ``Cue.AbsoluteDouble.specified,
    ``Cue.AbsoluteDouble.double, ``Cue.AbsoluteEdges.modes, ``Cue.AbsoluteFinite.telescopes,
    ``Cue.AbsoluteFirst.triple, ``Cue.AbsoluteForm.entire, ``Cue.AbsoluteForm.next,
    ``Cue.AbsoluteForm.analyticP, ``Cue.AbsoluteForm.analyticQ, ``Cue.AbsoluteForm.triple,
    ``Cue.AbsoluteForm.radial, ``Cue.AbsoluteForm.pair, ``Cue.AbsoluteGamma.pn, ``Cue.AbsoluteGamma.sn,
    ``Cue.AbsoluteGamma.un, ``Cue.AbsoluteGamma.vn, ``Cue.AbsoluteGamma.sqS, ``Cue.AbsoluteGamma.sqU,
    ``Cue.AbsoluteGamma.sqV, ``Cue.AbsoluteGamma.half, ``Cue.AbsoluteGamma.three,
    ``Cue.AbsoluteGamma.sqrtTwo, ``Cue.AbsoluteGamma.positive, ``Cue.AbsoluteGamma.pow_mul,
    ``Cue.AbsoluteGamma.two, ``Cue.AbsoluteGamma.four, ``Cue.AbsoluteGamma.six,
    ``Cue.AbsoluteGamma.sin_cos, ``Cue.AbsoluteGamma.sin3, ``Cue.AbsoluteGamma.cos2,
    ``Cue.AbsoluteGamma.reflection, ``Cue.AbsoluteGamma.reflect, ``Cue.AbsoluteGamma.inv_reflect,
    ``Cue.AbsoluteGamma.double, ``Cue.AbsoluteGrowth.fixed, ``Cue.AbsoluteGrowth.prod,
    ``Cue.AbsoluteGrowth.sub, ``Cue.AbsoluteGrowth.add, ``Cue.AbsoluteGrowth.shift,
    ``Cue.AbsoluteGrowth.wave, ``Cue.AbsoluteGrowth.near, ``Cue.AbsoluteGrowth.holomorphic,
    ``Cue.AbsoluteGrowth.moment, ``Cue.AbsoluteGrowth.mono, ``Cue.AbsoluteGrowth.div_center,
    ``Cue.AbsoluteGrowth.divided, ``Cue.AbsoluteInterval.moment_continuous,
    ``Cue.AbsoluteInterval.weighted, ``Cue.AbsoluteInterval.cutoff, ``Cue.AbsoluteInterval.sharp,
    ``Cue.AbsoluteInterval.difference, ``Cue.AbsoluteInterval.correction, ``Cue.AbsoluteInterval.replace,
    ``Cue.AbsoluteInterval.transfer, ``Cue.AbsoluteInterval.raw, ``Cue.AbsoluteJensen.continuous,
    ``Cue.AbsoluteJensen.jensen, ``Cue.AbsoluteJensen.bound_log, ``Cue.AbsoluteJensen.averaged,
    ``Cue.AbsoluteJensen.transfer, ``Cue.AbsoluteJensen.vanish, ``Cue.AbsoluteLaurent.ofRates,
    ``Cue.AbsoluteLaurent.minus, ``Cue.AbsoluteLaurent.down, ``Cue.AbsoluteLaurent.times,
    ``Cue.AbsoluteLaurent.up, ``Cue.AbsoluteLaurent.triple, ``Cue.AbsoluteLaurent.radial_left,
    ``Cue.AbsoluteLaurent.radial_right, ``Cue.AbsoluteLaurent.pair, ``Cue.AbsoluteLaurent.four,
    ``Cue.AbsoluteLaurent.halves, ``Cue.AbsoluteLeading.isOpen_domain, ``Cue.AbsoluteLeading.nonzero,
    ``Cue.AbsoluteLine.derivative, ``Cue.AbsoluteLine.top, ``Cue.AbsoluteLine.integral,
    ``Cue.AbsoluteLinear.det, ``Cue.AbsoluteLinear.change, ``Cue.AbsoluteLocal.away,
    ``Cue.AbsoluteLog.log_limit, ``Cue.AbsoluteLog.specified, ``Cue.AbsoluteLog.change,
    ``Cue.AbsoluteLog.leading, ``Cue.AbsoluteLogModel.tail, ``Cue.AbsoluteLogModel.power,
    ``Cue.AbsoluteLogModel.derivative, ``Cue.AbsoluteLogModel.transform, ``Cue.AbsoluteLogModel.locally,
    ``Cue.AbsoluteLogModel.error, ``Cue.AbsoluteMeet.continuous, ``Cue.AbsoluteMeet.product_nonzero,
    ``Cue.AbsoluteMeet.four, ``Cue.AbsoluteMeet.halves, ``Cue.AbsoluteMix.radius,
    ``Cue.AbsoluteMix.int_core, ``Cue.AbsoluteMix.int_shift, ``Cue.AbsoluteMix.each,
    ``Cue.AbsoluteMix.undo, ``Cue.AbsoluteMix.finite, ``Cue.AbsoluteMix.value, ``Cue.AbsoluteModels.pair,
    ``Cue.AbsoluteModels.radial, ``Cue.AbsoluteMultiply.double_rate, ``Cue.AbsoluteMultiply.third_rate,
    ``Cue.AbsoluteNormal.regular, ``Cue.AbsoluteNormal.analytic, ``Cue.AbsoluteNormal.endpoints,
    ``Cue.AbsolutePhysical.unique, ``Cue.AbsolutePlane.horizontal, ``Cue.AbsolutePlane.squared,
    ``Cue.AbsolutePlane.differences, ``Cue.AbsolutePlane.vandermonde, ``Cue.AbsolutePlane.angular,
    ``Cue.AbsolutePositive.formula, ``Cue.AbsoluteQuarter.nz, ``Cue.AbsoluteQuarter.power,
    ``Cue.AbsoluteQuarter.product, ``Cue.AbsoluteQuarter.at_center, ``Cue.AbsoluteQuarter.residue,
    ``Cue.AbsoluteRadius.deriv, ``Cue.AbsoluteRadius.formula, ``Cue.AbsoluteRadius.integral,
    ``Cue.AbsoluteRates.Rate.mul, ``Cue.AbsoluteRates.Rate.div, ``Cue.AbsoluteRates.Rate.neg,
    ``Cue.AbsoluteRates.Rate.sq, ``Cue.AbsoluteRates.Rate.unique, ``Cue.AbsoluteRates.fixed,
    ``Cue.AbsoluteRates.power, ``Cue.AbsoluteRates.simple, ``Cue.AbsoluteRates.dg,
    ``Cue.AbsoluteRates.shift, ``Cue.AbsoluteRates.half, ``Cue.AbsoluteRates.d3, ``Cue.AbsoluteRates.d7,
    ``Cue.AbsoluteRates.d32, ``Cue.AbsoluteRates.d52, ``Cue.AbsoluteRates.d72, ``Cue.AbsoluteRates.log8,
    ``Cue.AbsoluteRates.log128, ``Cue.AbsoluteRatio.duplication, ``Cue.AbsoluteRatio.power,
    ``Cue.AbsoluteRational.rational, ``Cue.AbsoluteReflect.single, ``Cue.AbsoluteReflect.line,
    ``Cue.AbsoluteReflect.halfLine, ``Cue.AbsoluteReflect.fourth, ``Cue.AbsoluteReflect.threeHalf,
    ``Cue.AbsoluteReflect.threeFull, ``Cue.AbsoluteReflect.twoFull, ``Cue.AbsoluteReflect.fourFull,
    ``Cue.AbsoluteScale.scale_rate, ``Cue.AbsoluteScale.normalized, ``Cue.AbsoluteScale.cn,
    ``Cue.AbsoluteScale.B_ne, ``Cue.AbsoluteScale.Q_ne, ``Cue.AbsoluteSecond.power,
    ``Cue.AbsoluteSecond.constant, ``Cue.AbsoluteSecond.radial, ``Cue.AbsoluteSpecial.g_pos,
    ``Cue.AbsoluteSpecial.g1, ``Cue.AbsoluteSpecial.g2, ``Cue.AbsoluteSpecial.g4,
    ``Cue.AbsoluteSpecial.g5, ``Cue.AbsoluteSpecial.g7, ``Cue.AbsoluteSpecial.g12,
    ``Cue.AbsoluteSpecial.g32, ``Cue.AbsoluteSpecial.g52, ``Cue.AbsoluteSpecial.g72,
    ``Cue.AbsoluteSpecial.g92, ``Cue.AbsoluteSpecial.g112, ``Cue.AbsoluteSpecial.sqrtPower,
    ``Cue.AbsoluteSpecial.power18, ``Cue.AbsoluteSpecial.power16, ``Cue.AbsoluteSpecial.c₂_eq,
    ``Cue.AbsoluteTelescope.limit, ``Cue.AbsoluteTelescope.ratio, ``Cue.AbsoluteTelescope.geometric,
    ``Cue.AbsoluteTelescope.finish, ``Cue.AbsoluteThirds.cp, ``Cue.AbsoluteThirds.pos,
    ``Cue.AbsoluteThirds.one, ``Cue.AbsoluteThirds.step, ``Cue.AbsoluteThirds.log_f,
    ``Cue.AbsoluteThirds.convex, ``Cue.AbsoluteThirds.real, ``Cue.AbsoluteThirds.triplication,
    ``Cue.AbsoluteTransitions.slope₄, ``Cue.AbsoluteTransitions.slope₃, ``Cue.AbsoluteTransitions.slope₂,
    ``Cue.AbsoluteTransitions.around, ``Cue.AbsoluteValues.at_five, ``Cue.AbsoluteValues.at_four₄,
    ``Cue.AbsoluteValues.g3, ``Cue.AbsoluteValues.at_four₃, ``Cue.AbsoluteValues.at_half₃,
    ``Cue.AbsoluteValues.at_half₂, ``Cue.AbsoluteValues.nz_a, ``Cue.AbsoluteValues.nz_b,
    ``Cue.AbsoluteValues.nz_c, ``Cue.AbsoluteValues.nz_five, ``Cue.AbsoluteValues.nz_four,
    ``Cue.AbsoluteValues.nz_half, ``Cue.AngleCubic.unit, ``Cue.AngleCubic.root_nice,
    ``Cue.AngleCubic.mass_nice, ``Cue.AngleCubic.rad_nice, ``Cue.AngleCubic.nice,
    ``Cue.AngleCubic.physical, ``Cue.AngleCubic.ang_root, ``Cue.AngleCubic.ang_rad,
    ``Cue.AngleCubic.ang_star, ``Cue.AngleCubic.ang_mul, ``Cue.AngleCubic.ang_add,
    ``Cue.AngleCubic.ang_sub, ``Cue.AngleCubic.ang_const, ``Cue.AngleCubic.grad, ``Cue.AngleCubic.det_I,
    ``Cue.AngleCubic.transverse, ``Cue.AngleEntire.analytic, ``Cue.AngleEntire.next,
    ``Cue.AngleEntire.nz, ``Cue.AngleEntire.regular, ``Cue.AngleEntire.right,
    ``Cue.AngleEntire.compatible, ``Cue.AngleEntire.exists_depth, ``Cue.AngleEntire.use_layer,
    ``Cue.AngleEntire.reg, ``Cue.AngleEntire.hol, ``Cue.AngleEntire.positive, ``Cue.AngleEntire.shift,
    ``Cue.AngleField.nz, ``Cue.AngleField.minor_nice, ``Cue.AngleField.denom_nice,
    ``Cue.AngleField.V_nice, ``Cue.AngleField.U_nice, ``Cue.AngleField.g_nice, ``Cue.AngleField.anti,
    ``Cue.AngleField.symm, ``Cue.AngleField.first, ``Cue.AngleField.second, ``Cue.AngleField.third,
    ``Cue.AngleField.fourth, ``Cue.AngleInitial.initial, ``Cue.AngleInitial.basic,
    ``Cue.AngleInitial.speed_nice, ``Cue.AngleInitial.radial, ``Cue.AngleInitial.cd,
    ``Cue.AngleInitial.reg, ``Cue.AngleJet.Basic.add, ``Cue.AngleJet.Basic.sub, ``Cue.AngleJet.Basic.mul,
    ``Cue.AngleJet.Basic.change, ``Cue.AngleJet.Basic.congr, ``Cue.AngleJet.Reg.basic,
    ``Cue.AngleJet.Reg.cd, ``Cue.AngleJet.Reg.add, ``Cue.AngleJet.Reg.sub, ``Cue.AngleJet.Reg.mul,
    ``Cue.AngleJet.Reg.change, ``Cue.AngleJet.Reg.congr, ``Cue.AngleJet.succ,
    ``Cue.AnglePhysical.constant, ``Cue.AnglePhysical.interior, ``Cue.AnglePhysical.safe,
    ``Cue.AnglePhysical.opened, ``Cue.AnglePhysical.path_eq, ``Cue.AnglePhysical.ray_reg,
    ``Cue.AnglePhysical.sqrt_path, ``Cue.AnglePhysical.original, ``Cue.AnglePhysical.integrable,
    ``Cue.AnglePhysical.holomorphic, ``Cue.AnglePhysical.good, ``Cue.AnglePoles.iff_scale,
    ``Cue.AnglePoles.right, ``Cue.AnglePoles.zero, ``Cue.AnglePoles.minus_one, ``Cue.AnglePoles.vanish,
    ``Cue.AnglePoles.jet_zero, ``Cue.AnglePoles.jet_formula, ``Cue.AnglePoles.mero,
    ``Cue.AnglePoles.analytic_jet, ``Cue.AnglePoles.scale_factor, ``Cue.AnglePoles.remove_one,
    ``Cue.AnglePoles.simple, ``Cue.AnglePower.value, ``Cue.AnglePower.smooth, ``Cue.AnglePower.per,
    ``Cue.AnglePower.up, ``Cue.AnglePower.D_apply, ``Cue.AnglePower.direction, ``Cue.AnglePower.action,
    ``Cue.AnglePower.on_K, ``Cue.AnglePower.on_L, ``Cue.AngleRank.other, ``Cue.AngleRank.repeated,
    ``Cue.AngleRank.distinct, ``Cue.AngleRank.rank, ``Cue.AngleRecover.cont, ``Cue.AngleRecover.ae,
    ``Cue.AngleRecover.reg, ``Cue.AngleRecover.log_bound, ``Cue.AngleRecover.one,
    ``Cue.AngleRecover.weight, ``Cue.AngleRecover.par, ``Cue.AngleRecover.agree, ``Cue.AngleRecover.jets,
    ``Cue.AngleRegional.radial, ``Cue.AngleRegional.standard, ``Cue.AngleRegional.regular,
    ``Cue.AngleRegional.jets, ``Cue.AngleRegional.Local.smooth, ``Cue.AngleRegional.Local.analytic,
    ``Cue.AngleRegional.Local.joint, ``Cue.AngleRegional.Local.vanish, ``Cue.AngleRegional.formula,
    ``Cue.AngleRegional.Local.mero, ``Cue.AngleRegional.Local.ordinary, ``Cue.AngleRegional.Local.simple,
    ``Cue.AngleRegional.main_original, ``Cue.AngleRegional.ordinary, ``Cue.AngleRegional.smooth,
    ``Cue.AngleRegional.analytic, ``Cue.AngleShift.div_nice, ``Cue.AngleShift.div_zero,
    ``Cue.AngleShift.shift, ``Cue.AngleShift.na, ``Cue.AngleShift.nb, ``Cue.AngleShift.nc,
    ``Cue.AngleShift.nd, ``Cue.AngleShift.step₁, ``Cue.AngleShift.step₂, ``Cue.AngleShift.lower,
    ``Cue.AngleSmooth.opened, ``Cue.AngleSmooth.restrict_id, ``Cue.AngleSmooth.localize,
    ``Cue.AngleSmooth.Nice.one, ``Cue.AngleSmooth.Nice.diff, ``Cue.AngleSmooth.const,
    ``Cue.AngleSmooth.Nice.add, ``Cue.AngleSmooth.Nice.sub, ``Cue.AngleSmooth.Nice.mul,
    ``Cue.AngleSmooth.Nice.div, ``Cue.AngleSmooth.Nice.star, ``Cue.AngleSmooth.sum,
    ``Cue.AngleSmooth.Nice.dir, ``Cue.AngleSmooth.Nice.angle, ``Cue.AngleSmooth.Nice.time,
    ``Cue.AngleSmooth.boundary, ``Cue.AngleSmooth.Nice.cancel, ``Cue.AngleZero.unit_ae,
    ``Cue.AngleZero.fixed]

private def auditPureClaims2 : Array Lean.Name := #[
    ``Cue.AngleZero.angular, ``Cue.Angular.V_add, ``Cue.Angular.V_sub, ``Cue.Angular.V_mul,
    ``Cue.Angular.V_const, ``Cue.Angular.angle_roots, ``Cue.Angular.angle_root, ``Cue.Angular.V_root,
    ``Cue.Angular.V_u, ``Cue.Angular.V_e₁, ``Cue.Angular.V_e₂, ``Cue.Angular.V_e₃, ``Cue.Angular.V_delta,
    ``Cue.Angular.V_var, ``Cue.Angular.V_eval, ``Cue.BasisCoordinates.represents,
    ``Cue.BasisCoordinates.diff_det, ``Cue.BasisCoordinates.coord_diff, ``Cue.BasisLandau.disk,
    ``Cue.BasisLandau.scale, ``Cue.BasisLead.sw, ``Cue.BasisLead.cont, ``Cue.BasisLead.joint,
    ``Cue.BasisLead.special, ``Cue.BasisLift.q_analytic, ``Cue.BasisLift.positive,
    ``Cue.BasisLift.agreement, ``Cue.BasisLift.compact, ``Cue.BasisLift.lower,
    ``Cue.BasisLift.integrable, ``Cue.BasisModes.power, ``Cue.BasisMoment.approx,
    ``Cue.BasisPhysical.ray, ``Cue.BasisPhysical.expand, ``Cue.BasisRoots.root,
    ``Cue.BasisRoots.distinct_of_nonresonant, ``Cue.BasisRoots.distinct, ``Cue.BasisRoots.multiply,
    ``Cue.BasisRoots.nonsingular, ``Cue.BasisRoots.scaling, ``Cue.BasisRoots.det_ne_of_nonresonant,
    ``Cue.BasisRoots.det_ne, ``Cue.BasisSpan.extend, ``Cue.BasisSpan.stationary, ``Cue.BasisSpan.span,
    ``Cue.BasisZero.unit_ae, ``Cue.BasisZero.fixed, ``Cue.BasisZero.angular, ``Cue.Bernstein.order,
    ``Cue.Bernstein.original, ``Cue.Bernstein.evaluate, ``Cue.Bernstein.extends_weyl,
    ``Cue.Bernstein.meromorphic, ``Cue.Bernstein.product, ``Cue.Bernstein.regular, ``Cue.Bernstein.pole,
    ``Cue.Bernstein.regularization, ``Cue.Bernstein.eq32, ``Cue.Bernstein.leading, ``Cue.Bernstein.weyl,
    ``Cue.Bernstein.grid, ``Cue.Bernstein.rational, ``Cue.Bernstein.holomorphic,
    ``Cue.Bernstein.weak_half_plane, ``Cue.Bernstein.order_le_four, ``Cue.CayleyWeyl.den_norm,
    ``Cue.CayleyWeyl.den_ne, ``Cue.CayleyWeyl.cayley, ``Cue.CayleyWeyl.jacobian,
    ``Cue.CayleyWeyl.polynomial, ``Cue.CayleyWeyl.derivative_sq, ``Cue.CayleyWeyl.gap,
    ``Cue.CayleyWeyl.density, ``Cue.CayleyWeyl.polar, ``Cue.CayleyWeyl.polar_Q,
    ``Cue.Certificates.moment_check, ``Cue.Certificates.moment32, ``Cue.Certificates.shift_check,
    ``Cue.Certificates.shift_down, ``Cue.Certificates.degreeBounds, ``Cue.Certificates.degree_u,
    ``Cue.Certificates.gauge_all, ``Cue.Certificates.gauge, ``Cue.Certificates.leading_factor,
    ``Cue.Charts.angular, ``Cue.Charts.tau_distance, ``Cue.Charts.tau_derivative,
    ``Cue.Charts.tau_mellin, ``Cue.Charts.factor_limit, ``Cue.Charts.radial_substitution,
    ``Cue.Chord.continuous_power, ``Cue.Chord.power_even, ``Cue.Chord.cayley_cutoff, ``Cue.Chord.cayley,
    ``Cue.Chord.cone_beta, ``Cue.Chord.integral, ``Cue.Chord.recombine, ``Cue.CommonDen.succ,
    ``Cue.CommonDen.entire, ``Cue.CommonDen.punctured, ``Cue.CommonDen.formula,
    ``Cue.CommonDen.numerator, ``Cue.CommonDen.regular, ``Cue.CommonDen.candidate,
    ``Cue.CommonDen.common, ``Cue.CommonDen.combine, ``Cue.CommonDen.add, ``Cue.CommonDen.scale,
    ``Cue.CompleteAbsolute.convert_formula, ``Cue.CompleteAbsolute.nonzero,
    ``Cue.CompleteAbsolute.models, ``Cue.Cone.endpoint_denominators, ``Cue.Cone.pole_coefficients,
    ``Cue.Cone.face_exponents, ``Cue.Cone.face_real_parts, ``Cue.Cone.avoid_taylor,
    ``Cue.Cone.avoid_radial, ``Cue.Cone.avoid_translates, ``Cue.Cone.angular_counterterm_ne_zero,
    ``Cue.Cone.match_constants, ``Cue.Cone.cancel_cutoff, ``Cue.Cone.angle_derivative, ``Cue.Cone.chord,
    ``Cue.Cone.angular_weight, ``Cue.Cone.cone_value, ``Cue.Cone.cone_derivative,
    ``Cue.Cone.triple_chart, ``Cue.Cone.inner_zero, ``Cue.Cone.scaled_weight, ``Cue.Cone.recombine,
    ``Cue.Cone.endpoint_limits, ``Cue.ConeAmplitude.uniform_l1, ``Cue.ConeAmplitude.amplitude_bound,
    ``Cue.ConeAmplitude.integrated, ``Cue.ConeAmplitude.weighted_limit, ``Cue.ConeBounds.box,
    ``Cue.ConeBounds.slope_bound, ``Cue.ConeBounds.errors, ``Cue.ConeBounds.adjustment,
    ``Cue.ConeBounds.adjustment_range, ``Cue.ConeBounds.outer, ``Cue.ConeBounds.rescale,
    ``Cue.ConeBounds.uniform, ``Cue.ConeBounds.power_scale, ``Cue.ConeBounds.smooth_direction,
    ``Cue.ConeBounds.smooth_power, ``Cue.ConeInner.at_tip, ``Cue.ConeInner.partial_b,
    ``Cue.ConeInner.uniform_derivative, ``Cue.ConeInner.scale_zero, ``Cue.ConeInner.partial_y,
    ``Cue.ConeInner.plus, ``Cue.ConeInner.minus, ``Cue.ConeMajorant.centers, ``Cue.ConeMajorant.lower,
    ``Cue.ConeMajorant.measurable, ``Cue.ConeMajorant.integrable_dominating, ``Cue.ConeMajorant.almost,
    ``Cue.ConeMajorant.bound, ``Cue.ConeMajorant.displacement, ``Cue.ConeMajorant.tip,
    ``Cue.ConeMajorant.choose_center, ``Cue.ConeMajorant.pointwise, ``Cue.ConeMajorant.scaled_limit,
    ``Cue.ConeMajorant.unscale, ``Cue.ConeMajorant.undo_center, ``Cue.ConeMajorant.inner_limit,
    ``Cue.ConeOuter.valid_box, ``Cue.ConeOuter.smooth_factor, ``Cue.ConeOuter.smooth,
    ``Cue.ConeOuter.raw_eq, ``Cue.ConeOuter.integrated, ``Cue.ConeOuter.expansion,
    ``Cue.Connection.continue_eq, ``Cue.Connection.congr_residue, ``Cue.Connection.mul_residue,
    ``Cue.Connection.radial, ``Cue.Connection.Profiles.model_meromorphic,
    ``Cue.Connection.Profiles.actual_endpoints, ``Cue.Connection.Profiles.model_residues,
    ``Cue.Connection.Profiles.extract, ``Cue.Connection.Profiles.ratios,
    ``Cue.Connection.Profiles.normalized, ``Cue.Continuation.varying_meromorphic,
    ``Cue.Continuation.varying_analytic, ``Cue.Continuation.varying_clears, ``Cue.Continuation.eq32,
    ``Cue.Continuation.regular, ``Cue.Continuation.leading, ``Cue.CrossBasic.removable,
    ``Cue.CrossBasic.nearby, ``Cue.CrossCenter.regular, ``Cue.CrossCircle.maximum,
    ``Cue.CrossCircle.continuous_tail, ``Cue.CrossCircle.inverse, ``Cue.CrossCompare.half,
    ``Cue.CrossCompare.bound, ``Cue.CrossCot.inverse, ``Cue.CrossCot.parity, ``Cue.CrossCot.sine,
    ``Cue.CrossCot.analytic, ``Cue.CrossCot.value, ``Cue.CrossDen.nonzero, ``Cue.CrossDen.punctured,
    ``Cue.CrossDen.nearby, ``Cue.CrossHalf.denominator, ``Cue.CrossHalf.nonzero,
    ``Cue.CrossHalf.analytic, ``Cue.CrossHalf.joint, ``Cue.CrossHalf.analytic_N, ``Cue.CrossHalf.equal,
    ``Cue.CrossNatPole.clean, ``Cue.CrossNatPole.ordinary, ``Cue.CrossNatural.smooth,
    ``Cue.CrossNatural.localized, ``Cue.CrossNatural.equality, ``Cue.CrossPair.avoid,
    ``Cue.CrossPair.analytic_S, ``Cue.CrossPair.analytic_T, ``Cue.CrossPair.nat_of_sine,
    ``Cue.CrossPair.S_deriv, ``Cue.CrossParam.lipschitz, ``Cue.CrossParam.diff_tail,
    ``Cue.CrossParam.uniform, ``Cue.CrossRows.tail, ``Cue.CrossRows.around, ``Cue.CrossSum.analytic,
    ``Cue.CrossSum.uniform, ``Cue.CrossSum.difference, ``Cue.CrossThird.analytic,
    ``Cue.CrossThird.parity, ``Cue.Torus.dAngle_continuous, ``Cue.Torus.dAngle_circle,
    ``Cue.Torus.periodic_cancellation, ``Cue.Torus.field_contDiff, ``Cue.Torus.field_cancellation,
    ``Cue.Torus.flux_sum_cancellation, ``Cue.Torus.rotation_cancellation,
    ``Cue.Torus.jet_fixed_derivative, ``Cue.Density.product, ``Cue.Density.jet_form,
    ``Cue.Density.derivative, ``Cue.DescentData.scalar, ``Cue.Distribution.single,
    ``Cue.Distribution.moved_jet, ``Cue.Distribution.as_integral, ``Cue.Distribution.numerator_analytic,
    ``Cue.Distribution.clearing, ``Cue.Distribution.uniform, ``Cue.Distribution.linear,
    ``Cue.DistributionAxis.enclose, ``Cue.DistributionAxis.tested, ``Cue.DistributionAxis.mero,
    ``Cue.DistributionAxis.analytic, ``Cue.DistributionAxis.compatible, ``Cue.DistributionAxis.fixed,
    ``Cue.DistributionAxis.prod, ``Cue.DistributionAxis.disk, ``Cue.DistributionBoth.same,
    ``Cue.DistributionBoth.both, ``Cue.DistributionBoth.around, ``Cue.DistributionBoth.weak,
    ``Cue.DistributionBoth.holomorphic, ``Cue.DistributionBoth.global, ``Cue.DistributionBoth.unique,
    ``Cue.DistributionBoth.unique_u, ``Cue.DistributionCut.zero, ``Cue.DistributionCut.supported,
    ``Cue.DistributionCut.finite, ``Cue.DistributionCut.promote, ``Cue.DistributionDisk.Disk.center,
    ``Cue.DistributionDisk.Disk.diff, ``Cue.DistributionDisk.Disk.closure,
    ``Cue.DistributionDisk.Disk.multiply, ``Cue.DistributionDivision.scaled,
    ``Cue.DistributionDivision.analytic, ``Cue.DistributionDivision.cancel,
    ``Cue.DistributionDivision.divide, ``Cue.DistributionEquation.support,
    ``Cue.DistributionEquation.finite, ``Cue.DistributionEquation.localS,
    ``Cue.DistributionEquation.ordinary, ``Cue.DistributionEquation.existsOrder,
    ``Cue.DistributionEquation.equation, ``Cue.DistributionEquation.regular,
    ``Cue.DistributionEquation.leading, ``Cue.DistributionEquation.around,
    ``Cue.DistributionEquation.global, ``Cue.DistributionGerm.near, ``Cue.DistributionGerm.laurent,
    ``Cue.DistributionOrder.Chart.cancel, ``Cue.DistributionOrder.minimal,
    ``Cue.DistributionOrder.Chart.compare, ``Cue.DistributionOrder.Chart.least,
    ``Cue.DistributionOrder.eval, ``Cue.DistributionOrder.value_of_analytic,
    ``Cue.DistributionOrder.shrink, ``Cue.DistributionPoles.clearPower, ``Cue.DistributionPoles.choose,
    ``Cue.DistributionPoles.four, ``Cue.DistributionPoles.grid, ``Cue.DistributionPoles.half,
    ``Cue.DistributionPoles.agreement, ``Cue.DistributionPoles.meromorphic,
    ``Cue.DistributionPoles.unique, ``Cue.DistributionPoles.exactOrder,
    ``Cue.DistributionStrong.separates, ``Cue.DistributionStrong.strong,
    ``Cue.DistributionStrong.expansion, ``Cue.DistributionTaylor.estimate,
    ``Cue.DistributionTaylor.scalar, ``Cue.DistributionTaylor.majorant, ``Cue.DistributionTests.nonneg,
    ``Cue.DistributionTests.jet, ``Cue.DistributionTests.continuous, ``Cue.DistributionTests.linear_cont,
    ``Cue.DistributionTests.eval, ``Cue.DistributionUnique.holomorphic, ``Cue.DistributionUnique.weak,
    ``Cue.DistributionUnique.scalar, ``Cue.DistributionUnique.unique, ``Cue.DistributionVarying.varying,
    ``Cue.DistributionVarying.mero, ``Cue.DistributionVarying.residual,
    ``Cue.DistributionVarying.leading, ``Cue.DistributionVarying.regular, ``Cue.DownField.degree_c,
    ``Cue.DownField.action_F_c, ``Cue.DownField.action_sum, ``Cue.DownField.action_X,
    ``Cue.DownField.action_X_A, ``Cue.DownField.action_X_B, ``Cue.DownField.eval_e₀,
    ``Cue.DownField.trace_eq, ``Cue.DownField.tangent_eq, ``Cue.DownField.field_A,
    ``Cue.DownField.field_B, ``Cue.DownField.field_delta, ``Cue.DownField.field_e,
    ``Cue.DownField.e_flux, ``Cue.DownField.cert, ``Cue.DownFlux.B_smooth, ``Cue.DownFlux.D_smooth,
    ``Cue.DownFlux.G_smooth, ``Cue.DownFlux.smoothY, ``Cue.DownFlux.continuous_divY,
    ``Cue.DownFlux.cancellationY, ``Cue.DownFlux.divY_eq, ``Cue.DownFlux.product_rule,
    ``Cue.DownFlux.D_field, ``Cue.DownFlux.integrated, ``Cue.DualPoly.coeff_mul,
    ``Cue.DualPoly.coeff_add, ``Cue.DualPoly.coeff_lower, ``Cue.DualPoly.diff_val,
    ``Cue.DualPoly.coeff_theta, ``Cue.DualPoly.iter_coeff, ``Cue.DualPoly.smooth,
    ``Cue.DualPoly.entry_eval, ``Cue.DualPoly.column_eval, ``Cue.EdgeCharts.test_of_local,
    ``Cue.EdgeCharts.equal, ``Cue.EdgeCharts.all_to_three, ``Cue.EdgeCharts.compare,
    ``Cue.EdgeData.start_eq, ``Cue.EdgeData.indicial, ``Cue.EdgeFactors.factor,
    ``Cue.EdgeFactors.product, ``Cue.EdgeFactors.diff_root, ``Cue.EdgeFactors.diff_w,
    ``Cue.EdgeFactors.diff_k, ``Cue.EdgeFactors.avoids, ``Cue.EdgeFactors.c_ne,
    ``Cue.EdgeFactors.c_ne_of_nonresonant, ``Cue.EdgeFactors.ind_zero_of_nonresonant,
    ``Cue.EdgeFactors.rest_ne_of_nonresonant, ``Cue.EdgeFactors.rest_ne,
    ``Cue.EdgeFactors.nonzero_of_nonresonant, ``Cue.EdgeFactors.nonzero, ``Cue.EdgeForm.smoothδ,
    ``Cue.EdgeForm.smooth_ev, ``Cue.EdgeForm.smoothR, ``Cue.EdgeForm.smooth_step, ``Cue.EdgeForm.split,
    ``Cue.EdgeJoint.bound, ``Cue.EdgeJoint.moment_bound, ``Cue.EdgeJoint.joint,
    ``Cue.EdgeMellin.ray_image, ``Cue.EdgeMellin.initial_eq, ``Cue.EdgeMellin.agreement,
    ``Cue.EdgeMellin.ind_zero, ``Cue.EdgeOrder.Cancels.mul, ``Cue.EdgeOrder.Cancels.unit,
    ``Cue.EdgeOrder.chain, ``Cue.EdgeOrder.denominator, ``Cue.EdgeOrder.combine,
    ``Cue.EdgeParams.ev_good, ``Cue.EdgeParams.lead_good, ``Cue.EdgeParams.split,
    ``Cue.EdgeParams.next_ready]

private def auditPureClaims3 : Array Lean.Name := #[
    ``Cue.EdgeParams.shifted, ``Cue.EdgeRec.entire, ``Cue.EdgeRec.nz, ``Cue.EdgeRec.integrable,
    ``Cue.EdgeRec.analytic, ``Cue.EdgeRec.move, ``Cue.EdgeResidue.numerator_w,
    ``Cue.EdgeResidue.numerator_k, ``Cue.EdgeResonance.isolated, ``Cue.EdgeSeq.seq_cut,
    ``Cue.EdgeSeq.Seq.smooth, ``Cue.EdgeSeq.Seq.limit, ``Cue.EdgeSeq.Seq.bound, ``Cue.EdgeSeq.Seq.euler,
    ``Cue.EdgeSeq.Seq.steps, ``Cue.EdgeSeq.Seq.operator, ``Cue.EdgeSeries.numerator_k,
    ``Cue.EdgeShift.product, ``Cue.EdgeShift.apart, ``Cue.EdgeShift.head_ne, ``Cue.EdgeShift.regular,
    ``Cue.EdgeShift.diff_node, ``Cue.EdgeShift.diff_w, ``Cue.EdgeShift.diff_k,
    ``Cue.EdgeTranspose.t_deriv, ``Cue.EdgeTranspose.t_cont, ``Cue.EdgeTranspose.smooth_weight,
    ``Cue.EdgeTranspose.weight_deriv, ``Cue.EdgeTranspose.weighted, ``Cue.EdgeTranspose.one,
    ``Cue.EdgeTranspose.many, ``Cue.EdgeTranspose.zero, ``Cue.EdgeTranspose.smooth_test,
    ``Cue.EdgeWeak.pos, ``Cue.EdgeWeak.le, ``Cue.EdgeWeak.inside, ``Cue.EdgeWeak.ae, ``Cue.EdgeWeak.base,
    ``Cue.EdgeWeak.wcont, ``Cue.EdgeWeak.wle, ``Cue.EdgeWeak.meas, ``Cue.Endpoint.raw_eq_mellin,
    ``Cue.Endpoint.raw_analytic, ``Cue.Endpoint.raw_parts, ``Cue.Endpoint.ac_stage,
    ``Cue.Endpoint.ac_eq_raw, ``Cue.Endpoint.ac_parts, ``Cue.Endpoint.ac_pos,
    ``Cue.Endpoint.ac_meromorphic, ``Cue.Endpoint.ac_regular, ``Cue.Endpoint.zero_residue,
    ``Cue.Endpoint.HasResidue.add, ``Cue.Endpoint.HasResidue.unique, ``Cue.Endpoint.residue_zero,
    ``Cue.Endpoint.residue_nonpos, ``Cue.Equation.ode, ``Cue.Equation.normalize,
    ``Cue.Equation.classical, ``Cue.Equation.weak_analytic, ``Cue.Equation.weak_positive,
    ``Cue.Equation.exterior, ``Cue.Equation.weak_germ, ``Cue.Euler.theta_gauge, ``Cue.Euler.eq31,
    ``Cue.Euler.iterate_gauge, ``Cue.Euler.operator_gauge, ``Cue.Euler.operator_zero_iff,
    ``Cue.Euler.operator_factor, ``Cue.Euler.shifted_binomial, ``Cue.Euler.transformed_expansion,
    ``Cue.Euler.eq32_iff, ``Cue.Torus.euler_step, ``Cue.Torus.euler_integral, ``Cue.Torus.euler_operator,
    ``Cue.Torus.eval_P, ``Cue.Torus.jet_Y, ``Cue.Torus.integrated_Y, ``Cue.EulerReal.from_exp,
    ``Cue.EulerReal.chain, ``Cue.EulerReal.expand, ``Cue.EulerReal.ordinary, ``Cue.EulerReal.relation,
    ``Cue.EulerReal.gauge, ``Cue.ExactPole.minimal, ``Cue.Exterior.box_analytic,
    ``Cue.Exterior.jet_analytic, ``Cue.Exterior.integral_analytic, ``Cue.Exterior.jet_continuous,
    ``Cue.Exterior.jet_interval, ``Cue.Exterior.jet_step, ``Cue.Exterior.euler_exterior,
    ``Cue.Exterior.equation, ``Cue.Exterior.jet_contDiff, ``Cue.Exterior.moment_six,
    ``Cue.ExteriorAtlas.covers, ``Cue.ExteriorAtlas.mono, ``Cue.ExteriorAtlas.contains,
    ``Cue.ExteriorAtlas.minimal, ``Cue.ExteriorAtlas.good, ``Cue.ExteriorAtlas.finitely,
    ``Cue.ExteriorAverage.analytic, ``Cue.ExteriorAverage.original, ``Cue.ExteriorCancellation.simple,
    ``Cue.ExteriorCancellation.four, ``Cue.ExteriorCancellation.halves,
    ``Cue.ExteriorCancellation.cancel, ``Cue.ExteriorCircle.exists_disc, ``Cue.ExteriorCircle.room,
    ``Cue.ExteriorCircle.mean, ``Cue.ExteriorCircle.average, ``Cue.ExteriorClearing.in_window,
    ``Cue.ExteriorClearing.through, ``Cue.ExteriorClearing.vanished, ``Cue.ExteriorClearing.multiplier,
    ``Cue.ExteriorClearing.regularized, ``Cue.ExteriorContinuation.test_ne,
    ``Cue.ExteriorContinuation.nearby, ``Cue.ExteriorContinuation.germs,
    ``Cue.ExteriorContinuation.meromorphic, ``Cue.ExteriorContinuation.analytic,
    ``Cue.ExteriorDensity.base, ``Cue.ExteriorDensity.continuous_B, ``Cue.ExteriorDensity.continuous_D,
    ``Cue.ExteriorDensity.joint, ``Cue.ExteriorDensity.at_s, ``Cue.ExteriorDensity.good,
    ``Cue.ExteriorDensity.germ, ``Cue.ExteriorDensity.value, ``Cue.ExteriorDensity.leading,
    ``Cue.ExteriorEstimate.center, ``Cue.ExteriorEstimate.slope, ``Cue.ExteriorEstimate.joint,
    ``Cue.ExteriorEstimate.majorant, ``Cue.ExteriorEstimate.bounded, ``Cue.ExteriorEstimate.bound,
    ``Cue.ExteriorGerm.mode_local, ``Cue.ExteriorGerm.exact_tail, ``Cue.ExteriorLaurent.regular,
    ``Cue.ExteriorLaurent.Leading.congr, ``Cue.ExteriorLaurent.Leading.mul,
    ``Cue.ExteriorLaurent.Leading.sq, ``Cue.ExteriorLaurent.Leading.div,
    ``Cue.ExteriorLaurent.Leading.order, ``Cue.ExteriorLaurent.Leading.limit, ``Cue.ExteriorLimits.order,
    ``Cue.ExteriorLimits.limit, ``Cue.ExteriorLimits.removable, ``Cue.ExteriorLimits.finite,
    ``Cue.ExteriorLimits.pole, ``Cue.ExteriorMaximum.lower, ``Cue.ExteriorMeanZero.integral,
    ``Cue.ExteriorMeanZero.circle, ``Cue.ExteriorMeeting.radial, ``Cue.ExteriorMeeting.g34,
    ``Cue.ExteriorMeeting.g14, ``Cue.ExteriorMeeting.regular, ``Cue.ExteriorMeeting.analytic,
    ``Cue.ExteriorMeeting.scalars, ``Cue.ExteriorMeeting.nonzero, ``Cue.ExteriorMellin.high,
    ``Cue.ExteriorMellin.meromorphic, ``Cue.ExteriorMellin.add, ``Cue.ExteriorMellin.right,
    ``Cue.ExteriorMellin.residues, ``Cue.ExteriorMonic.diff, ``Cue.ExteriorMonic.nearby,
    ``Cue.ExteriorMonic.monic, ``Cue.ExteriorMonic.scale, ``Cue.ExteriorMonic.scale_tail,
    ``Cue.ExteriorMonic.factor, ``Cue.ExteriorMonic.product, ``Cue.ExteriorMonic.family,
    ``Cue.ExteriorMonic.entire, ``Cue.ExteriorMonic.moving, ``Cue.ExteriorMonic.fixed,
    ``Cue.ExteriorMonic.far, ``Cue.ExteriorMonic.high_ne, ``Cue.ExteriorMonic.punctured,
    ``Cue.ExteriorOrders.prefactor_ne, ``Cue.ExteriorOrders.front, ``Cue.ExteriorOrders.numerator,
    ``Cue.ExteriorOrders.denominator, ``Cue.ExteriorOrders.leading, ``Cue.ExteriorPoles.analytic,
    ``Cue.ExteriorPrincipal.analytic, ``Cue.ExteriorPrincipal.taylor, ``Cue.ExteriorPrincipal.expansion,
    ``Cue.ExteriorPrincipal.split, ``Cue.ExteriorPrincipal.divisible, ``Cue.ExteriorPrincipal.criterion,
    ``Cue.ExteriorRaw.absolute, ``Cue.ExteriorRaw.entire, ``Cue.ExteriorReciprocal.at_zero,
    ``Cue.ExteriorReciprocal.simple, ``Cue.ExteriorReciprocal.affine,
    ``Cue.ExteriorReciprocal.atom_order, ``Cue.ExteriorRemovable.ordinary,
    ``Cue.ExteriorRemovable.negative, ``Cue.ExteriorRemovable.radial, ``Cue.ExteriorRemovable.limit,
    ``Cue.ExteriorSeparate.generic, ``Cue.ExteriorSeparate.dominant, ``Cue.ExteriorSeparate.denominator,
    ``Cue.ExteriorSeparate.others, ``Cue.ExteriorSeparate.remaining, ``Cue.ExteriorSeparate.limit,
    ``Cue.ExteriorSeries.error, ``Cue.ExteriorSimple.vanishes, ``Cue.ExteriorSimple.separated,
    ``Cue.ExteriorSimple.bottom_le, ``Cue.ExteriorSimple.top_nonneg, ``Cue.ExteriorSimple.simple,
    ``Cue.ExteriorSimple.pole_iff, ``Cue.ExteriorSpectrum.split, ``Cue.ExteriorSpectrum.nonzero,
    ``Cue.ExteriorSpectrum.diff, ``Cue.ExteriorSpectrum.factor, ``Cue.ExteriorSpectrum.analytic,
    ``Cue.ExteriorSpectrum.nz, ``Cue.ExteriorSpectrum.hit, ``Cue.ExteriorSpectrum.progression_bound,
    ``Cue.ExteriorSpectrum.bound, ``Cue.ExteriorStatic.exists_ring, ``Cue.ExteriorStatic.avoid,
    ``Cue.ExteriorStatic.at_point, ``Cue.ExteriorStrip.contains, ``Cue.ExteriorStrip.connected,
    ``Cue.ExteriorStrip.room, ``Cue.ExteriorStrip.num_k, ``Cue.ExteriorStrip.original_k,
    ``Cue.ExteriorStrip.shifted, ``Cue.ExteriorTaylor.compare, ``Cue.ExteriorTaylor.positive,
    ``Cue.ExteriorTaylor.simple_mode, ``Cue.ExteriorTaylor.simple, ``Cue.ExteriorTaylor.analytic,
    ``Cue.ExteriorTests.Family.rad, ``Cue.ExteriorTests.Family.radial, ``Cue.ExteriorTests.Family.joint,
    ``Cue.ExteriorTests.Family.der, ``Cue.ExteriorTests.Family.scale, ``Cue.ExteriorTests.Family.sum,
    ``Cue.ExteriorTests.split, ``Cue.ExteriorTests.next_joint, ``Cue.ExteriorTests.shifted,
    ``Cue.ExteriorTransfer.Q_ne, ``Cue.Faces.regular, ``Cue.Faces.nonzero, ``Cue.FieldAlgebra.action_E,
    ``Cue.FieldAlgebra.action_H, ``Cue.FieldAlgebra.action_F, ``Cue.FieldAlgebra.degree_c,
    ``Cue.FieldAlgebra.degree_A, ``Cue.FieldAlgebra.degree_B, ``Cue.FieldAlgebra.action_F_c,
    ``Cue.FieldAlgebra.action_sum, ``Cue.FieldAlgebra.action_X, ``Cue.FieldAlgebra.action_X_A,
    ``Cue.FieldAlgebra.action_X_B, ``Cue.FieldBridge.trace_eq, ``Cue.FieldBridge.tangent_eq,
    ``Cue.FieldBridge.eval_k, ``Cue.FieldBridge.eval_u, ``Cue.FieldBridge.d_angles,
    ``Cue.FieldBridge.cert_eq, ``Cue.FiniteTest.Jet.smooth, ``Cue.FiniteTest.Jet.sub,
    ``Cue.FiniteTest.Jet.zero, ``Cue.FiniteTest.Jet.sum, ``Cue.FiniteTest.Jet.finset,
    ``Cue.FiniteTest.Jet.initial, ``Cue.FiniteTest.Jet.der, ``Cue.FiniteTest.Jet.iter,
    ``Cue.FiniteTest.Jet.bound, ``Cue.FiniteTest.Jet.additive, ``Cue.FiniteTest.Jet.scale,
    ``Cue.FiniteTest.in_interval, ``Cue.FiniteTest.Jet.integral_bound, ``Cue.FirstAbel.rescale,
    ``Cue.FirstAbel.bound, ``Cue.FirstAbel.mellin_limit, ``Cue.FirstAbel.exterior, ``Cue.FirstAbel.abel,
    ``Cue.FirstAsymptotic.homogeneous, ``Cue.FirstAsymptotic.dilation, ``Cue.FirstAsymptotic.positive,
    ``Cue.FirstAsymptotic.limit, ``Cue.FirstBound.lower, ``Cue.FirstBound.real_scaled,
    ``Cue.FirstBound.real_frozen, ``Cue.FirstBound.distances, ``Cue.FirstBound.vandermonde,
    ``Cue.FirstBound.chord, ``Cue.FirstBound.continuous_power, ``Cue.FirstBound.size,
    ``Cue.FirstBound.majorant, ``Cue.FirstCenter.iterated, ``Cue.FirstCenter.center,
    ``Cue.FirstCenter.unit_eq, ``Cue.FirstCenter.physical, ``Cue.FirstCenter.equality,
    ``Cue.FirstJoint.weighted, ``Cue.FirstJoint.joint, ``Cue.FirstJoint.analytic_w,
    ``Cue.FirstJoint.numerator_w, ``Cue.FirstLimit.haar, ``Cue.FirstLimit.dim,
    ``Cue.FirstLimit.integrable_bound, ``Cue.FirstLimit.measurable, ``Cue.FirstLimit.dominated,
    ``Cue.FirstLimit.point, ``Cue.FirstLimit.inside, ``Cue.FirstLimit.limit, ``Cue.FirstLimit.integrable,
    ``Cue.FirstLimit.tendsto, ``Cue.FirstLimit.positive, ``Cue.FirstMoment.exterior,
    ``Cue.FirstMoment.nz, ``Cue.FirstMoment.angular, ``Cue.FirstMoment.analytic,
    ``Cue.FirstMoment.measurable, ``Cue.FirstMoment.moment_bound, ``Cue.FirstNonzero.analytic,
    ``Cue.FirstTransfer.tail, ``Cue.FirstTransfer.denom_k, ``Cue.FirstTransfer.nonzero,
    ``Cue.FirstTransfer.connected, ``Cue.FirstTransfer.num_k, ``Cue.FirstTransfer.original_k,
    ``Cue.FirstWeight.continuous, ``Cue.FirstWeight.limit, ``Cue.FirstWeight.bounded,
    ``Cue.FirstWeight.integrable, ``Cue.Flux.product, ``Cue.Flux.jet_diff, ``Cue.Flux.jet_product,
    ``Cue.Flux.formula, ``Cue.Flux.factors, ``Cue.Flux.continuous, ``Cue.Flux.cancellation,
    ``Cue.Frobenius.mode_mellin, ``Cue.Frobenius.mode_meromorphic, ``Cue.Frobenius.mode_residue,
    ``Cue.Frobenius.mode_off, ``Cue.Frobenius.Expansion.original, ``Cue.Frobenius.Expansion.meromorphic,
    ``Cue.Frobenius.Expansion.residues, ``Cue.Gauge.coefficients, ``Cue.Gauge.factor32,
    ``Cue.Gauge.eq32_iff, ``Cue.Glue.agreement, ``Cue.Glue.step, ``Cue.Glue.shift,
    ``Cue.Glue.punctured_ne, ``Cue.Glue.on_overlap, ``Cue.Glue.meromorphic, ``Cue.Glue.extend,
    ``Cue.Haar.analytic_power, ``Cue.Haar.analytic_above, ``Cue.Haar.moment_eq_weight,
    ``Cue.Haar.moment_analytic, ``Cue.Haar.exterior_entire, ``Cue.Haar.moment_six,
    ``Cue.Haar.weak_analytic, ``Cue.HaarClassical.core, ``Cue.HaarClassical.regular,
    ``Cue.HaarClassical.exterior, ``Cue.HaarClassical.walls, ``Cue.HaarClassical.smooth,
    ``Cue.HaarClassical.interior, ``Cue.HaarClassical.almost, ``Cue.HaarClassical.germ,
    ``Cue.HaarZeros.angles, ``Cue.HaarZeros.nonzero, ``Cue.HaarZeros.derivative,
    ``Cue.HaarZeros.convention, ``Cue.HalfLine.enclose, ``Cue.HalfLine.test, ``Cue.HalfLine.agreement,
    ``Cue.HalfLine.unique, ``Cue.HalfLine.compatible, ``Cue.HalfLine.numerator_eq,
    ``Cue.HalfLine.continuation, ``Cue.IContActual.positive, ``Cue.IContActual.tube,
    ``Cue.IContActual.smooth, ``Cue.IContActual.raw_eq, ``Cue.IContActual.off, ``Cue.IContActual.near,
    ``Cue.IContActual.at_one, ``Cue.IContActual.actual, ``Cue.IContBase.dy_smooth,
    ``Cue.IContBase.integrable, ``Cue.IContBase.bound, ``Cue.IContBase.differentiates,
    ``Cue.IContBase.smooth_profile, ``Cue.IContBase.smooth_cut, ``Cue.IContBase.at_zero,
    ``Cue.IContBase.at_large, ``Cue.IContBase.smooth_truncated]

private def auditPureClaims4 : Array Lean.Name := #[
    ``Cue.IContClear.diff, ``Cue.IContClear.rise_succ, ``Cue.IContClear.gd, ``Cue.IContClear.near_eq,
    ``Cue.IContClear.agree, ``Cue.IContClear.uniform, ``Cue.IContCoeff.weight_eq,
    ``Cue.IContCoeff.localized, ``Cue.IContCoeff.integrable, ``Cue.IContCoeff.pos,
    ``Cue.IContCoeff.smooth_power, ``Cue.IContCoeff.near, ``Cue.IContCoeff.extension,
    ``Cue.IContCoeff.coefficient_ac, ``Cue.IContControl.analytic, ``Cue.IContControl.coeff_analytic,
    ``Cue.IContControl.measurable, ``Cue.IContControl.bound, ``Cue.IContCorner.piece_inv,
    ``Cue.IContCorner.punctured, ``Cue.IContCorner.nonzero, ``Cue.IContCorner.uncancel,
    ``Cue.IContDecomp.smooth_remove, ``Cue.IContDecomp.smooth_far, ``Cue.IContDecomp.support_far,
    ``Cue.IContDecomp.decompose, ``Cue.IContDecomp.original, ``Cue.IContDecomp.uniform,
    ``Cue.IContDomain.positive, ``Cue.IContDomain.isOpen_domain, ``Cue.IContDomain.off_axis,
    ``Cue.IContDomain.connected, ``Cue.IContExpansion.strip_measurable, ``Cue.IContExpansion.int_power,
    ``Cue.IContExpansion.int_weight, ``Cue.IContExpansion.eq, ``Cue.IContExpansion.smooth_jets,
    ``Cue.IContExpansion.uniform, ``Cue.IContExpansion.uniform_subtracted,
    ``Cue.IContGlobal.global_expansion, ``Cue.IContGlobal.moving, ``Cue.IContIdentify.unique,
    ``Cue.IContIdentify.analytic, ``Cue.IContIdentify.identify, ``Cue.IContIntegral.local_integral,
    ``Cue.IContIntegral.integrate, ``Cue.IContInterior.smooth_integrable, ``Cue.IContInterior.integrable,
    ``Cue.IContInterior.continuation, ``Cue.IContInterior.residue, ``Cue.IContJet.smooth_L,
    ``Cue.IContJet.Smooth.d, ``Cue.IContJet.Smooth.extra', ``Cue.IContJet.Smooth.twist,
    ``Cue.IContJet.iter_congr, ``Cue.IContJet.iter_lin, ``Cue.IContJet.first, ``Cue.IContJet.step,
    ``Cue.IContJet.lifted, ``Cue.IContMeas.mem, ``Cue.IContMeas.small, ``Cue.IContMeas.integral,
    ``Cue.IContMeas.value_meas, ``Cue.IContMeas.coeff_meas, ``Cue.IContMeas.both, ``Cue.IContNear.good,
    ``Cue.IContNear.Good.d, ``Cue.IContNear.Good.row_smooth, ``Cue.IContNear.Good.parts,
    ``Cue.IContResult.simple, ``Cue.IContResult.on_open, ``Cue.IContResult.compact,
    ``Cue.IContResult.Result.zero, ``Cue.IContResult.moving, ``Cue.IContSplit.Extends.add,
    ``Cue.IContSplit.Extends.mul, ``Cue.IContSplit.Extends.congr, ``Cue.IContSplit.interior_entire,
    ``Cue.IContSplit.away_eq, ``Cue.IContSplit.near_eq, ``Cue.IContSplit.agreement,
    ``Cue.IContSplit.extends_integral, ``Cue.Identity.q_eq, ``Cue.Identity.Y_eq,
    ``Cue.Identity.divergence, ``Cue.Identity.specialize, ``Cue.InnerAnalytic.extract,
    ``Cue.InnerAnalytic.analytic_coeff, ``Cue.InnerCenter.smooth_inverse, ``Cue.InnerCenter.smooth,
    ``Cue.InnerCorner.analytic_remainder, ``Cue.InnerCorner.measurable_coeff,
    ``Cue.InnerCorner.measurable_value, ``Cue.InnerCorner.measurable_weighted, ``Cue.InnerCorner.bound,
    ``Cue.InnerCorner.integrate, ``Cue.InnerCutoff.smooth, ``Cue.InnerCutoff.one, ``Cue.InnerCutoff.zero,
    ``Cue.InnerCutoff.smooth_localize, ``Cue.InnerCutoff.support, ``Cue.InnerCutoff.smooth_bare,
    ``Cue.InnerCutoff.identity, ``Cue.InnerCutoff.expansion, ``Cue.InnerCutoff.leading,
    ``Cue.InnerCutoff.coefficients, ``Cue.InnerCutoff.corner, ``Cue.InnerExpansion.measurable_raw,
    ``Cue.InnerExpansion.measurable_moved, ``Cue.InnerExpansion.fixed_integrable,
    ``Cue.InnerExpansion.measurable_pull, ``Cue.InnerExpansion.term_integrable,
    ``Cue.InnerExpansion.polynomial, ``Cue.InnerExpansion.outside, ``Cue.InnerExpansion.inside,
    ``Cue.InnerExpansion.pointwise, ``Cue.InnerExpansion.undo, ``Cue.InnerExpansion.expansion,
    ``Cue.InnerExpansion.face, ``Cue.InnerFactor.compact_region, ``Cue.InnerFactor.compact_box,
    ``Cue.InnerFactor.radius_sq, ``Cue.InnerFactor.on_circle, ``Cue.InnerFactor.center_zero,
    ``Cue.InnerFactor.q_zero, ``Cue.InnerFactor.q_pos, ``Cue.InnerFactor.smooth_U,
    ``Cue.InnerFactor.smooth_Q, ``Cue.InnerFactor.smooth_lift, ``Cue.InnerFactor.regular,
    ``Cue.InnerFactor.norm_sq, ``Cue.InnerFactor.factor, ``Cue.InnerHolomorphic.simultaneous,
    ``Cue.InnerHolomorphic.dominate, ``Cue.InnerHolomorphic.analytic, ``Cue.InnerMajorant.bound,
    ``Cue.InnerMajorant.localized, ``Cue.InnerParameters.slice_iter,
    ``Cue.InnerParameters.smooth_envelope, ``Cue.InnerParameters.smooth, ``Cue.InnerParameters.uniform,
    ``Cue.InnerPartition.small, ``Cue.InnerPartition.large, ``Cue.InnerPartition.smooth_outer,
    ``Cue.InnerPartition.partition, ``Cue.InnerPartition.complement, ``Cue.InnerPartition.matching,
    ``Cue.InnerPartition.valid, ``Cue.InnerSlope.fixed, ``Cue.InnerSlope.const, ``Cue.InnerSlope.x,
    ``Cue.InnerSlope.OK.add, ``Cue.InnerSlope.OK.mul, ``Cue.InnerSlope.OK.sub, ``Cue.InnerSlope.OK.sq,
    ``Cue.InnerSlope.OK.inv, ``Cue.InnerSlope.OK.div, ``Cue.InnerSlope.OK.sqrt, ``Cue.InnerSlope.ok_B,
    ``Cue.InnerSlope.slope, ``Cue.InnerTail.scale, ``Cue.InnerTail.density, ``Cue.InnerTail.continuation,
    ``Cue.InnerTail.arbitrary_target, ``Cue.InnerTaylor.tube, ``Cue.InnerTaylor.iterAt,
    ``Cue.InnerTaylor.uniform, ``Cue.InnerUniform.absolute, ``Cue.Integer.entireMoment_real,
    ``Cue.Integer.entireMoment_analytic, ``Cue.Integer.moment_analytic, ``Cue.Integer.moment_six,
    ``Cue.Integer.residual_analytic, ``Cue.Integer.equation, ``Cue.InteriorCertificate.continuation,
    ``Cue.InteriorCertificate.expansion, ``Cue.InteriorDistribution.analytical,
    ``Cue.InteriorDistribution.zero, ``Cue.InteriorDistribution.actual_eq,
    ``Cue.InteriorDistribution.restriction, ``Cue.InteriorDistribution.simple,
    ``Cue.InteriorEquation.poly, ``Cue.InteriorEquation.par, ``Cue.InteriorEquation.mul,
    ``Cue.InteriorEquation.local_eq, ``Cue.InteriorEquation.cleared, ``Cue.InteriorEquation.extended,
    ``Cue.InteriorEquation.physical, ``Cue.InteriorEquation.gauge, ``Cue.InteriorEquation.eq32,
    ``Cue.InteriorJets.openV, ``Cue.InteriorJets.regular, ``Cue.InteriorJets.product,
    ``Cue.InteriorJets.positive, ``Cue.InteriorJets.negative, ``Cue.InteriorJets.chart,
    ``Cue.InteriorLaurent.limit, ``Cue.InteriorLaurent.on_axis, ``Cue.InteriorLaurent.ode,
    ``Cue.InteriorLaurent.euler, ``Cue.InteriorLaurent.expansion, ``Cue.InteriorLaurent.smooth_part,
    ``Cue.InteriorLaurent.removable, ``Cue.InteriorPairing.restrict, ``Cue.InteriorPairing.at_point,
    ``Cue.InteriorPairing.integrable, ``Cue.InteriorPairing.analytic, ``Cue.InteriorPairing.germ,
    ``Cue.InteriorRestriction.residue, ``Cue.InteriorRestriction.finite,
    ``Cue.InteriorRestriction.comparison, ``Cue.InteriorSpecialize.vanish,
    ``Cue.InteriorSpecialize.physical, ``Cue.InteriorSpecialize.equation,
    ``Cue.InteriorSpecialize.extended, ``Cue.InteriorSpecialize.ordinary, ``Cue.InversionAnalytic.bound,
    ``Cue.InversionAnalytic.fixed, ``Cue.InversionAnalytic.diff, ``Cue.InversionAnalytic.disk,
    ``Cue.InversionDual.localU, ``Cue.InversionDual.transpose_log, ``Cue.InversionDual.pull,
    ``Cue.InversionDual.pull_dual, ``Cue.InversionDual.injective, ``Cue.InversionDual.conjugate,
    ``Cue.InversionDual.equivalence, ``Cue.InversionJets.sub, ``Cue.InversionJets.down,
    ``Cue.InversionJets.mono, ``Cue.InversionJets.iterate, ``Cue.InversionJets.uniform,
    ``Cue.InversionLaurent.transform_chart, ``Cue.InversionLaurent.transform_admits,
    ``Cue.InversionLaurent.involution, ``Cue.InversionLaurent.admits_iff, ``Cue.InversionLaurent.order,
    ``Cue.InversionLaurent.eval, ``Cue.InversionLaurent.nonzero, ``Cue.InversionMeasure.log_form,
    ``Cue.InversionMeasure.weight, ``Cue.InversionMeasure.formula, ``Cue.InversionMeasure.integral_s,
    ``Cue.InversionMeasure.integral_u, ``Cue.InversionTest.compact, ``Cue.InversionTest.positive,
    ``Cue.InversionTest.support, ``Cue.InversionTest.smoothAt, ``Cue.InversionTest.smooth,
    ``Cue.InversionTest.mapped, ``Cue.InversionTest.smoothD, ``Cue.InversionTest.smoothB,
    ``Cue.InversionTest.partialD, ``Cue.InversionTest.chain, ``Cue.InversionWeight.logSmooth,
    ``Cue.InversionWeight.slopeSmooth, ``Cue.InversionWeight.smooth, ``Cue.InversionWeight.eval,
    ``Cue.InversionWeight.inverse, ``Cue.InversionWeight.surj, ``Cue.InversionWeight.entire,
    ``Cue.InversionWeight.regular, ``Cue.InversionWeight.taylor, ``Cue.InversionWeight.first_smooth,
    ``Cue.InversionWeight.remainder_smooth, ``Cue.InversionWeight.expansion, ``Cue.JetBase.falling_zero,
    ``Cue.JetBase.falling_succ, ``Cue.JetDivision.uniform, ``Cue.JetDivision.derivative,
    ``Cue.JetDivision.Jets.basic, ``Cue.JetDivision.Jets.smooth, ``Cue.JetDivision.Jets.jet_slope,
    ``Cue.JetDivision.congr, ``Cue.JetDivision.Jets.lowered, ``Cue.JetFinal.term_bound,
    ``Cue.JetFinal.geometric_of_nonresonant, ``Cue.JetFinal.geometric,
    ``Cue.JetGrowth.den_nonzero_of_nonresonant, ``Cue.JetGrowth.den_nonzero, ``Cue.JetGrowth.den_eq,
    ``Cue.JetGrowth.num_eq, ``Cue.JetGrowth.bound_of_nonresonant, ``Cue.JetGrowth.bound,
    ``Cue.JetInnerAngular.sqrt_eq, ``Cue.JetInnerAngular.angular_integral,
    ``Cue.JetInnerAngular.power_diff, ``Cue.JetInnerAngular.angular_mer,
    ``Cue.JetInnerAngular.angular_at, ``Cue.JetInnerAngular.angular_res,
    ``Cue.JetInnerAngular.angular_value, ``Cue.JetInnerAngular.face_A, ``Cue.JetInnerAngular.face_B,
    ``Cue.JetInnerAngular.distinct, ``Cue.JetInnerAverage.add, ``Cue.JetInnerAverage.mul,
    ``Cue.JetInnerAverage.integrate, ``Cue.JetInnerAverage.congr, ``Cue.JetInnerAverageFar.estimate,
    ``Cue.JetInnerAverageNear.estimate, ``Cue.JetInnerControl.smooth, ``Cue.JetInnerControl.supported,
    ``Cue.JetInnerControl.estimate, ``Cue.JetInnerControl.clear_eq, ``Cue.JetInnerControl.frozen,
    ``Cue.JetInnerControl.first, ``Cue.JetInnerDifference.mv, ``Cue.JetInnerDifference.vertical,
    ``Cue.JetInnerDifference.estimate, ``Cue.JetInnerDyadic.half_mem, ``Cue.JetInnerDyadic.half_meas,
    ``Cue.JetInnerDyadic.angular, ``Cue.JetInnerDyadic.term_eq, ``Cue.JetInnerDyadic.block_eq,
    ``Cue.JetInnerDyadic.integrable, ``Cue.JetInnerDyadic.estimate, ``Cue.JetInnerDyadic.bound,
    ``Cue.JetInnerDyadic.shell_bound, ``Cue.JetInnerFactor.smooth, ``Cue.JetInnerFactor.radial_integral,
    ``Cue.JetInnerFactor.angular_int, ``Cue.JetInnerFactor.int_ra, ``Cue.JetInnerFactor.int_av,
    ``Cue.JetInnerFactor.split, ``Cue.JetInnerFactor.positive, ``Cue.JetInnerFactor.integral,
    ``Cue.JetInnerFar.estimate, ``Cue.JetInnerFinal.regular, ``Cue.JetInnerFinal.pair,
    ``Cue.JetInnerFrozen.origin, ``Cue.JetInnerFrozen.Ext.hol, ``Cue.JetInnerFrozen.Ext.frozen,
    ``Cue.JetInnerFrozen.Ext.face, ``Cue.JetInnerFrozen.model_analytic, ``Cue.JetInnerFrozen.tail_mer,
    ``Cue.JetInnerFrozen.tail_hol, ``Cue.JetInnerFrozen.tail_integral, ``Cue.JetInnerFrozen.match_eq,
    ``Cue.JetInnerFrozen.matched_residues, ``Cue.JetInnerFrozen.Ext.higher,
    ``Cue.JetInnerIntegral.measurable, ``Cue.JetInnerIntegral.integrate, ``Cue.JetInnerMatched.valid,
    ``Cue.JetInnerMatched.residue, ``Cue.JetInnerMatched.sign, ``Cue.JetInnerMatched.window,
    ``Cue.JetInnerMatched.unique, ``Cue.JetInnerNear.left_mem, ``Cue.JetInnerNear.lipschitz,
    ``Cue.JetInnerNear.estimate, ``Cue.JetInnerPair.agreement, ``Cue.JetInnerPair.result,
    ``Cue.JetInnerRadial.integrate, ``Cue.JetInnerRadial.window, ``Cue.JetInnerResidue.diffA,
    ``Cue.JetInnerResidue.diffB, ``Cue.JetInnerResidue.power, ``Cue.JetInnerResidue.mer,
    ``Cue.JetInnerResidue.analytic_A, ``Cue.JetInnerResidue.analytic_B, ``Cue.JetInnerResidue.analytic,
    ``Cue.JetInnerResidue.residue_A, ``Cue.JetInnerResidue.residue_B,
    ``Cue.JetInnerResidue.residue_B_integral, ``Cue.JetInnerSecond.estimate,
    ``Cue.JetInnerSecond.both_faces, ``Cue.JetInnerSecond.bound, ``Cue.JetInnerSolve.factor_diff,
    ``Cue.JetInnerSolve.low, ``Cue.JetInnerSolve.identity, ``Cue.JetInnerSolve.norm_factor,
    ``Cue.JetInnerSolve.factor_ne, ``Cue.JetInnerSolve.regular, ``Cue.JetInnerTriple.matching,
    ``Cue.JetInnerTriple.radial, ``Cue.JetInnerWall.smooth, ``Cue.JetInnerWall.cutoff,
    ``Cue.JetInnerWall.collapse, ``Cue.JetInnerWall.normalize, ``Cue.JetInnerWeight.integrable,
    ``Cue.JetInnerWeight.estimate, ``Cue.JetPoly.poly, ``Cue.JetPoly.raw, ``Cue.JetRec.zero,
    ``Cue.JetRec.step, ``Cue.JetRec.lower_zero_of_nonresonant, ``Cue.JetRec.lower_zero,
    ``Cue.JetRec.split_sum, ``Cue.JetRec.recurrence_of_nonresonant, ``Cue.JetRec.recurrence,
    ``Cue.JetRoots.neg_falling, ``Cue.JetRoots.diagonal, ``Cue.JetRoots.root_eq,
    ``Cue.JetRoots.root_class, ``Cue.JetRoots.no_taylor_of_nonresonant, ``Cue.JetRoots.no_taylor,
    ``Cue.JetRoots.disjoint_of_nonresonant, ``Cue.JetRoots.disjoint,
    ``Cue.JetRoots.resonance_of_nonresonant, ``Cue.JetRoots.resonance]

private def auditPureClaims5 : Array Lean.Name := #[
    ``Cue.JetRoots.forcing_zero_of_nonresonant, ``Cue.JetRoots.forcing_zero, ``Cue.JetSlope.off,
    ``Cue.JetSlope.analytic, ``Cue.JetSlope.joint_off, ``Cue.JetSlope.circle, ``Cue.JetSlope.center,
    ``Cue.JetSlope.Good.lowered, ``Cue.Landau.positive, ``Cue.Landau.mellin, ``Cue.LastCenter.off,
    ``Cue.LastCenter.circle, ``Cue.LastCenter.uniform, ``Cue.LastCross.close, ``Cue.LastDisk.maximum,
    ``Cue.LastDisk.off, ``Cue.LastQuarter.interp, ``Cue.LastQuarter.isolated, ``Cue.LastRows.exclude,
    ``Cue.LastRows.tail, ``Cue.LastRows.around, ``Cue.LastStrip.clean, ``Cue.LastZeroBound.boundary,
    ``Cue.LastZeroDisk.one, ``Cue.LastZeroDisk.near, ``Cue.LastZeroDisk.radius, ``Cue.LastZeroDisk.term,
    ``Cue.Laurent.continueFromHalfPlane, ``Cue.Laurent.regularValue, ``Cue.Laurent.coeff_eq,
    ``Cue.Laurent.meromorphicResidual, ``Cue.Laurent.continueEquation, ``Cue.Laurent.compareCoefficients,
    ``Cue.Laurent.poleAndFinitePart, ``Cue.Lebesgue.transpose_smooth, ``Cue.Lebesgue.pull_smooth,
    ``Cue.Lebesgue.pull_deriv, ``Cue.Lebesgue.pull_iterate, ``Cue.Lebesgue.pull_transpose,
    ``Cue.Lebesgue.original_continuous, ``Cue.Lebesgue.weak_ds, ``Cue.LimitFill.value,
    ``Cue.LimitFill.equal, ``Cue.LimitFill.local_eq, ``Cue.LimitFill.analytic,
    ``Cue.LimitFill.right_frequently, ``Cue.LimitFill.agree, ``Cue.LimitGrowth.PolyBound.mul,
    ``Cue.LimitGrowth.PolyBound.sub, ``Cue.LimitGrowth.cot_positive, ``Cue.LimitGrowth.cot_bound,
    ``Cue.LimitGrowth.cotangent, ``Cue.LimitJoint.center, ``Cue.LimitOther.cosine,
    ``Cue.LimitPeriodic.sign_rule, ``Cue.LimitPeriodic.step, ``Cue.LimitPeriodic.nz,
    ``Cue.LimitWall.lower, ``Cue.LimitWall.norm, ``Cue.LimitWall.nonneg, ``Cue.LimitWall.major,
    ``Cue.LogGauge.physical_contDiffAt, ``Cue.LogGauge.binomial, ``Cue.LogGauge.factor,
    ``Cue.LogGauge.eq32, ``Cue.LogPeriod.entire, ``Cue.LogPeriod.original, ``Cue.LogPeriod.evaluate,
    ``Cue.LogPeriod.meromorphic, ``Cue.LogPeriod.agreement, ``Cue.LogPeriod.transpose,
    ``Cue.LogPeriod.eq32, ``Cue.LogPeriod.leading, ``Cue.LogPeriod.weyl, ``Cue.LogPeriod.grid,
    ``Cue.LogPeriod.holomorphic, ``Cue.LogPeriod.weak_half_plane, ``Cue.LogPeriod.order_le_four,
    ``Cue.Lowering.univariate, ``Cue.Lowering.coeff_eq, ``Cue.Lowering.jet_U,
    ``Cue.Lowering.integrated_U, ``Cue.Lowering.factor, ``Cue.Lowering.pointwise, ``Cue.Lowering.shift,
    ``Cue.MatrixWeyl.matrix, ``Cue.MatrixWeyl.angles, ``Cue.MatrixWeyl.joint_table, ``Cue.MatrixWeyl.law,
    ``Cue.MatrixWeyl.cr, ``Cue.MatrixWeyl.cs, ``Cue.MatrixWeyl.integrable_iff,
    ``Cue.MatrixWeyl.integration, ``Cue.MatrixWeyl.norm_power, ``Cue.MatrixWeyl.convergence,
    ``Cue.MatrixWeyl.value, ``Cue.MatrixWeyl.identity, ``Cue.Mellin.sine_p_ne, ``Cue.Mellin.sine_p,
    ``Cue.Mellin.sineRatio₃, ``Cue.Mellin.sineRatio₂, ``Cue.Mellin.betaReduction,
    ``Cue.Mellin.scaledRatios, ``Cue.Mellin.tangent_ne, ``Cue.Mellin.firstExterior_ne,
    ``Cue.Mellin.frozen_normsq, ``Cue.Mellin.frozen_invariant, ``Cue.Mellin.firstRatio,
    ``Cue.Mellin.modelRatios, ``Cue.Mellin.connectionRatios, ``Cue.Mellin.beta_eq_integral,
    ``Cue.Mellin.radialFactor_ne, ``Cue.Mellin.pairFactor_ne, ``Cue.Mellin.gammaRatios,
    ``Cue.Mellin.pairExterior, ``Cue.Mellin.beta_meromorphic, ``Cue.Mellin.split_meromorphic,
    ``Cue.Mellin.split_original, ``Cue.Mellin.angular_meromorphic, ``Cue.Mellin.angular_original,
    ``Cue.MellinPositive.real_density, ``Cue.MellinPositive.c_pos,
    ``Cue.MellinPositive.positive_integral, ``Cue.MellinPositive.positive,
    ``Cue.MellinPositive.norm_bound, ``Cue.MellinPositive.moment_bound, ``Cue.MellinPositive.dominates,
    ``Cue.MellinPositive.recover, ``Cue.MellinPositive.transfer, ``Cue.MellinPositive.full,
    ``Cue.MellinPositive.analytic, ``Cue.MellinPositive.agrees, ``Cue.Mellin.plus_integral,
    ``Cue.Mellin.minus_integral, ``Cue.Mellin.mellin_models, ``Cue.MellinWall.measurable,
    ``Cue.MixedTaylor.smooth_D, ``Cue.MixedTaylor.smooth_iter, ``Cue.MixedTaylor.commute,
    ``Cue.MixedTaylor.commute_iter, ``Cue.MixedTaylor.T_deriv, ``Cue.MixedTaylor.R_deriv,
    ``Cue.MixedTaylor.R_bound, ``Cue.MixedTaylor.smooth_T, ``Cue.MixedTaylor.smooth_R,
    ``Cue.MixedTaylor.D_T, ``Cue.MixedTaylor.D_R, ``Cue.MixedTaylor.iter_R, ``Cue.MixedTaylor.expansion,
    ``Cue.MixedTaylor.mixed_bound, ``Cue.MixedTaylor.uniform, ``Cue.MixedTaylor.continuous_mixed,
    ``Cue.MixedTaylor.parameter_D, ``Cue.MixedTaylor.parameter_iter, ``Cue.MixedTaylor.parameter_R,
    ``Cue.MixedTaylor.parameter_mixed, ``Cue.MixedTaylor.integrated_bound,
    ``Cue.MixedTaylor.chart_expansion, ``Cue.MixedTaylor.analytic_rest, ``Cue.Models.original,
    ``Cue.Models.along_curve, ``Cue.Models.line_end, ``Cue.Models.continuation, ``Cue.Models.radial_eq,
    ``Cue.Models.pair_eq, ``Cue.Models.ratios, ``Cue.Models.pair_exterior, ``Cue.NoZeroClear.sine,
    ``Cue.NoZeroClear.divide, ``Cue.NoZeroOrd.affine, ``Cue.NoZeroOrd.cancel,
    ``Cue.NoZeroPole.analytic_P, ``Cue.NoZeroPole.analytic_R, ``Cue.NoZeroTrig.sign,
    ``Cue.NoZeroTrig.analytic, ``Cue.NoZeroTrig.sine, ``Cue.NoZeroTrig.radial_bound,
    ``Cue.NoZeroTrig.pair_bound, ``Cue.NoZeroTrig.bound, ``Cue.OrdBoundary.pow_jet,
    ``Cue.OrdBoundary.left, ``Cue.OrdBoundary.right, ``Cue.OrdBoundary.local_jet,
    ``Cue.OrdBoundary.regular, ``Cue.OrdBoundary.parts, ``Cue.OrdBoundary.one,
    ``Cue.OrdBoundary.reconstruct, ``Cue.OrdEuler.deriv_at, ``Cue.OrdEuler.term_deriv,
    ``Cue.OrdEuler.move, ``Cue.OrdEuler.euler, ``Cue.OrdEuler.standard, ``Cue.OrdFinal.original,
    ``Cue.OrdFinal.reflection, ``Cue.OrdFinal.ray, ``Cue.OrdFinal.physical,
    ``Cue.OrdGlueBounds.geometric, ``Cue.OrdGlueBounds.Estimates.tail, ``Cue.OrdGlueBounds.common,
    ``Cue.OrdGlueIntegrable.above, ``Cue.OrdGlueJet.inward, ``Cue.OrdGlueJet.outward,
    ``Cue.OrdGlueJet.component, ``Cue.OrdGlueJet.triangular, ``Cue.OrdGlueJet.identify,
    ``Cue.OrdGlueSeries.Good.converges, ``Cue.OrdGlueSeries.Fits.add, ``Cue.OrdGlueSeries.Fits.mul,
    ``Cue.OrdGlueSeries.Fits.raise, ``Cue.OrdGlueSeries.base, ``Cue.OrdGlueSeries.regular,
    ``Cue.OrdGlueSeries.Fits.eq, ``Cue.OrdGlueSeries.Good.mono, ``Cue.OrdGlueTail.bounded,
    ``Cue.OrdGlueTail.both, ``Cue.OrdGlueValue.error, ``Cue.OrdGrowth.constant_pos,
    ``Cue.OrdGrowth.normalize, ``Cue.OrdGrowth.explicit, ``Cue.OrdGrowth.lower,
    ``Cue.OrdGrowthBounds.term, ``Cue.OrdGrowthBounds.denom, ``Cue.OrdGrowthBounds.vand,
    ``Cue.OrdGrowthBounds.density, ``Cue.OrdGrowthGeom.middle, ``Cue.OrdGrowthGeom.cancel,
    ``Cue.OrdGrowthGeom.sides, ``Cue.OrdGrowthGeom.positive, ``Cue.OrdIdentity.start,
    ``Cue.OrdIdentity.analytic, ``Cue.OrdIdentity.scale_ne, ``Cue.OrdIdentity.recover,
    ``Cue.OrdIdentity.coef_jet, ``Cue.OrdIdentity.extend, ``Cue.OrdJet.Jet.cont, ``Cue.OrdJet.Jet.par,
    ``Cue.OrdJet.Jet.contDiff, ``Cue.OrdJet.Jet.analytic, ``Cue.OrdJet.Jet.down, ``Cue.OrdJet.Jet.congr,
    ``Cue.OrdJet.Jet.add, ``Cue.OrdJet.Jet.mul, ``Cue.OrdJet.sep, ``Cue.OrdJet.Jet.const,
    ``Cue.OrdJet.Jet.inv, ``Cue.OrdKernel.Rect.radial, ``Cue.OrdKernel.Rect.const,
    ``Cue.OrdKernel.Rect.par, ``Cue.OrdKernel.Rect.upper, ``Cue.OrdKernel.Rect.lower,
    ``Cue.OrdKernel.Rect.mul, ``Cue.OrdKernel.Rect.sub, ``Cue.OrdKernel.Rect.pow,
    ``Cue.OrdKernel.Rect.sum, ``Cue.OrdKernel.Rect.der, ``Cue.OrdKernel.Rect.iter, ``Cue.OrdKernel.eval,
    ``Cue.OrdKernel.coeff, ``Cue.OrdKernel.supported, ``Cue.OrdKernel.rect, ``Cue.OrdPoint.opened,
    ``Cue.OrdPoint.connected, ``Cue.OrdPrimitive.interval, ``Cue.OrdPrimitive.base_cont,
    ``Cue.OrdPrimitive.base_deriv, ``Cue.OrdPrimitive.base_jet, ``Cue.OrdPrimitive.term,
    ``Cue.OrdPrimitive.add, ``Cue.OrdPrimitive.boost, ``Cue.OrdPrimitive.diagonal, ``Cue.OrdRegular.full,
    ``Cue.OrdRegular.classical, ``Cue.OrdStir.stir_zero, ``Cue.OrdStir.stir_diag, ``Cue.OrdStir.top,
    ``Cue.OriginData.top, ``Cue.OriginDisk.maximum, ``Cue.OriginDisk.uniform, ``Cue.OriginEuler.regular,
    ``Cue.OriginEuler.derivative, ``Cue.OriginEuler.euler, ``Cue.OriginEuler.ordinary,
    ``Cue.OriginEuler.analytic, ``Cue.OriginEuler.unique, ``Cue.OriginEven.spin_apply,
    ``Cue.OriginEven.spin_dir, ``Cue.OriginEven.invariant, ``Cue.OriginEven.half,
    ``Cue.OriginEven.reflect, ``Cue.OriginEven.mass_eq, ``Cue.OriginEven.initial, ``Cue.OriginEven.even,
    ``Cue.OriginEven.safe, ``Cue.OriginEven.odd, ``Cue.OriginFlat.next_bound,
    ``Cue.OriginFlat.derivative, ``Cue.OriginFlat.improve, ``Cue.OriginFlat.vanishes,
    ``Cue.OriginGerm.regular, ``Cue.OriginGerm.on_real, ``Cue.OriginGerm.equation, ``Cue.OriginGerm.zero,
    ``Cue.OriginGerm.agrees, ``Cue.OriginGerm.unique_extension, ``Cue.OriginGerm.disk,
    ``Cue.OriginIdentity.smooth_ray, ``Cue.OriginIdentity.smooth_series, ``Cue.OriginIdentity.regularity,
    ``Cue.OriginIdentity.flat, ``Cue.OriginIdentity.system, ``Cue.OriginIdentity.compare,
    ``Cue.OriginIdentity.radial, ``Cue.OriginIdentity.normalized, ``Cue.OriginIdentity.original,
    ``Cue.OriginIdentity.holomorphic, ``Cue.OriginLead.top, ``Cue.OriginLead.invert,
    ``Cue.OriginLead.joint, ``Cue.OriginLead.leading, ``Cue.OriginLead.uniform, ``Cue.OriginLead.circle,
    ``Cue.OriginMajorant.geom, ``Cue.OriginMajorant.degree, ``Cue.OriginMajorant.term,
    ``Cue.OriginMajorant.row, ``Cue.OriginMajorant.record, ``Cue.OriginMajorant.apply_bound,
    ``Cue.OriginNormal.bound, ``Cue.OriginNormal.circle, ``Cue.OriginNormal.Bounds.hol,
    ``Cue.OriginNormal.Bounds.cauchy, ``Cue.OriginNormal.Bounds.equation, ``Cue.OriginPair.ev_bound,
    ``Cue.OriginPair.basis_bound, ``Cue.OriginPair.geom, ``Cue.OriginPair.entry_bound,
    ``Cue.OriginPair.functional_bound, ``Cue.OriginPair.coord, ``Cue.OriginPair.pair,
    ``Cue.OriginPair.joint_pair, ``Cue.OriginPair.joint, ``Cue.OriginPrimitive.primitive,
    ``Cue.OriginPrimitive.initial, ``Cue.OriginRadial.less, ``Cue.OriginRadial.safe,
    ``Cue.OriginRadial.regular, ``Cue.OriginRadial.smooth, ``Cue.OriginRadial.finite,
    ``Cue.OriginRadial.chain, ``Cue.OriginRadial.equation, ``Cue.OriginRecurrence.smooth_zero,
    ``Cue.OriginRecurrence.entire, ``Cue.OriginRecurrence.odd, ``Cue.OriginRecurrence.analytic,
    ``Cue.OriginRecurrence.smooth_rhs, ``Cue.OriginRecurrence.taylor, ``Cue.OriginRecurrence.recurrence,
    ``Cue.OriginResidual.zero, ``Cue.OriginResidual.determined, ``Cue.OriginResidual.analytic_powers,
    ``Cue.OriginResidual.real_axis, ``Cue.OriginResidual.real_analytic, ``Cue.OriginResidual.lhs,
    ``Cue.OriginResidual.rhs_hol, ``Cue.OriginResidual.equation, ``Cue.OriginSeries.joint,
    ``Cue.OriginSeries.square_joint, ``Cue.OriginSeries.radial, ``Cue.OriginSeries.parameter,
    ``Cue.OriginSeries.square, ``Cue.OriginSeries.summable, ``Cue.OriginSeries.even,
    ``Cue.OriginSeries.expansion, ``Cue.OriginSeries.coefficients, ``Cue.OriginTaylor.restrict,
    ``Cue.OriginTaylor.jet, ``Cue.OriginTaylor.trace, ``Cue.OriginTaylor.jets, ``Cue.OriginTaylor.right,
    ``Cue.OriginTaylor.product, ``Cue.OriginTaylor.sum, ``Cue.OriginTaylor.euler,
    ``Cue.OriginTaylor.powers, ``Cue.Outer.monomial, ``Cue.Outer.remainder,
    ``Cue.Outer.analytic_integral, ``Cue.Outer.corner_bound, ``Cue.Outer.corner_analytic,
    ``Cue.Outer.truncation_order, ``Cue.Outer.double_remainder, ``Cue.OuterAsymptotic.asymptotic,
    ``Cue.OuterAsymptotic.analytic_endpoint, ``Cue.OuterAsymptotic.analytic_faces,
    ``Cue.OuterAsymptotic.analytic_asymptotic, ``Cue.OuterFaces.reciprocal,
    ``Cue.OuterFaces.regular_power, ``Cue.OuterFaces.scaled_power, ``Cue.OuterFaces.cross_eq,
    ``Cue.OuterFaces.faces, ``Cue.OuterFaces.tail]

private def auditPureClaims6 : Array Lean.Name := #[
    ``Cue.OuterFaces.endpoint_tail, ``Cue.OuterFaces.endpoint_eq, ``Cue.OuterFaces.decomposition,
    ``Cue.OuterFaces.orders, ``Cue.OuterFaces.regular_tail, ``Cue.OuterFaces.scaled_tail,
    ``Cue.OuterRemainder.integrated, ``Cue.Packed.total_cons, ``Cue.Packed.total_append,
    ``Cue.Packed.total_pos, ``Cue.Packed.total_neg, ``Cue.Packed.total_row, ``Cue.Packed.total_mul,
    ``Cue.Packed.Fits.zero, ``Cue.Packed.Fits.single, ``Cue.Packed.Fits.neg, ``Cue.Packed.Box.left,
    ``Cue.Packed.Box.right, ``Cue.Packed.Fits.add, ``Cue.Packed.Box.mul_mem, ``Cue.Packed.Fits.mul,
    ``Cue.Packed.fits_bounds, ``Cue.Packed.Witness.sound, ``Cue.Packed.Witness.certify,
    ``Cue.Packed.Model.eq1, ``Cue.Packed.Model.eq2, ``Cue.Packed.Model.eq3, ``Cue.Packed.Model.eq4,
    ``Cue.Packed.Model.eq5, ``Cue.Packed.Model.eq6, ``Cue.Packed.encode_eq, ``Cue.Packed.encodeAll_eq,
    ``Cue.Packed.Form.fits, ``Cue.Packed.Form.exact_value, ``Cue.Packed.Form.den_sum,
    ``Cue.Packed.Form.den_prod, ``Cue.Packed.Form.den_minus, ``Cue.Packed.Form.den_term,
    ``Cue.Packed.Form.den_diffT, ``Cue.Packed.Form.cells_free, ``Cue.Packed.Form.den_deriv,
    ``Cue.Packed.Radix.injective, ``Cue.Packed.Radix.small, ``Cue.Packed.at_digit,
    ``Cue.Packed.amount_le, ``Cue.Packed.single_digit, ``Cue.Packed.above, ``Cue.Packed.unique,
    ``Cue.PairChart.unit_exp, ``Cue.PairChart.unit_norm, ``Cue.PairChart.split,
    ``Cue.PairChart.product_eq, ``Cue.PairChart.cubic_factor, ``Cue.PairChart.lambda_norm,
    ``Cue.PairChart.inv_re_eq, ``Cue.PairChart.linear_eq, ``Cue.PairChart.gap_bound,
    ``Cue.PairChart.unit_bounds, ``Cue.PairChart.taylor_bound, ``Cue.PairChart.chart,
    ``Cue.PairChart.radius, ``Cue.PairChart.outer, ``Cue.PairChart.inner, ``Cue.PairChart.model_sq,
    ``Cue.PairChart.model_zero, ``Cue.PairChart.model_isometry, ``Cue.PairNext.fiber,
    ``Cue.PairNext.lift_deriv, ``Cue.PairNext.inverse, ``Cue.PairNext.linearization,
    ``Cue.PairNext.recenter, ``Cue.PairNextAE.injective, ``Cue.PairNextAE.roots, ``Cue.PairNextAE.fixed,
    ``Cue.PairNextAE.nonzero, ``Cue.PairNextAE.weak, ``Cue.PairNextAnalytic.extract,
    ``Cue.PairNextAnalytic.analytic, ``Cue.PairNextAnalytic.entire, ``Cue.PairNextChart.unit_joint,
    ``Cue.PairNextChart.center_joint, ``Cue.PairNextChart.joint, ``Cue.PairNextChart.analytic,
    ``Cue.PairNextChart.start, ``Cue.PairNextChart.moving, ``Cue.PairNextDisk.interval,
    ``Cue.PairNextDisk.axes, ``Cue.PairNextDisk.product, ``Cue.PairNextDisk.integrable,
    ``Cue.PairNextExpansion.box, ``Cue.PairNextExpansion.expansion_all,
    ``Cue.PairNextExpansion.expansion, ``Cue.PairNextJac.det_formula, ``Cue.PairNextJac.jac_regular,
    ``Cue.PairNextJac.exists_chart, ``Cue.PairNextJac.envelope_smooth, ``Cue.PairNextJac.change,
    ``Cue.PairNextJac.image_contains, ``Cue.PairNextK.extend, ``Cue.PairNextK.analytic_disk,
    ``Cue.PairNextK.chord_continuous, ``Cue.PairNextK.split, ``Cue.PairNextK.tube,
    ``Cue.PairNextK.factor, ``Cue.PairNextK.smooth_coeff, ``Cue.PairNextK.analytic,
    ``Cue.PairNextMoment.regular_weight, ``Cue.PairNextMoment.at_zero, ``Cue.PairNextMoment.smooth_y,
    ``Cue.PairNextMoment.smooth_F, ``Cue.PairNextPhysical.scale, ``Cue.PairNextPhysical.physical,
    ``Cue.PairNextPhysical.leading, ``Cue.PairNextPhysical.first, ``Cue.PairNextTaylor.uniform,
    ``Cue.PairScaled.factor, ``Cue.PairScaled.boundary, ``Cue.PairScaled.inner_model,
    ``Cue.PairScaled.smooth, ``Cue.PairScaled.density_formula, ``Cue.PairScaled.wall,
    ``Cue.PairSmooth.analytic, ``Cue.PairSmooth.cosine, ``Cue.PairSmooth.sinc,
    ``Cue.PairSmooth.center_eq, ``Cue.PairSmooth.gap_eq, ``Cue.PairSmooth.exact_chart,
    ``Cue.PairSmooth.smooth_reduced, ``Cue.PairSmooth.smooth_weight, ``Cue.PairSmooth.dslope_zero,
    ``Cue.PairSmooth.smooth_slope, ``Cue.PairWeight.pair_gap, ``Cue.PairWeight.vandermonde,
    ``Cue.PairWeight.density_eq, ``Cue.PairWeight.density_even, ``Cue.PairWeight.q_deriv,
    ``Cue.PairWeight.coefficient, ``Cue.PairWeight.transformed, ``Cue.PairWeight.face,
    ``Cue.PairWeight.face_limit, ``Cue.Period.certify_sound, ``Cue.Physical.cubic_deriv,
    ``Cue.Physical.lambda_eq, ``Cue.Physical.lambda_deriv, ``Cue.Physical.deriv_norm,
    ``Cue.Physical.scaled_cubic, ``Cue.Physical.weak_base, ``Cue.Physical.moment_eq,
    ``Cue.Physical.moment_gauge, ``Cue.Physical.original_integrable, ``Cue.Physical.weak_eq,
    ``Cue.PositiveDiverge.diverge, ``Cue.PositiveGerm.analytic, ``Cue.PositiveMellin.pos,
    ``Cue.PositiveMellin.V_eq, ``Cue.PositiveMellin.finite, ``Cue.PositiveMellin.rewrite,
    ``Cue.PositiveMellin.recovery, ``Cue.PositiveStrip.bound, ``Cue.PositiveStrip.analytic_w,
    ``Cue.PositiveStrip.numerator_w, ``Cue.PowerDen.regularize, ``Cue.PrincipalCharts.model_part,
    ``Cue.PrincipalLocal.origin, ``Cue.PrincipalLocal.radial, ``Cue.PrincipalLocal.triple_frozen,
    ``Cue.PrincipalPair.original, ``Cue.PrincipalPair.residue, ``Cue.PrincipalPair.cancelled,
    ``Cue.PrincipalPart.sub, ``Cue.PrincipalPart.scale, ``Cue.PrincipalPart.split,
    ``Cue.PrincipalPart.test, ``Cue.PrincipalPart.zero, ``Cue.PrincipalPart.iff_zero,
    ``Cue.PrincipalRatios.opened, ``Cue.PrincipalRatios.regular, ``Cue.Torus.eval_d,
    ``Cue.Torus.eval_d_ne, ``Cue.Torus.remove_radius, ``Cue.Torus.jet_curve_continuous,
    ``Cue.Torus.remove_factor, ``Cue.ResidueAvoid.strip, ``Cue.ResidueAvoid.faces,
    ``Cue.ResidueAvoid.connected, ``Cue.ResidueContinuation.extend, ``Cue.ResidueContinuation.cosine,
    ``Cue.ResidueContinuation.cotangent, ``Cue.ResidueContinuation.pointwise,
    ``Cue.ResidueContinuation.scaled, ``Cue.ResidueContinuation.first, ``Cue.ResidueContinuation.direct,
    ``Cue.ResidueContinuation.direct_ratios, ``Cue.ResidueDirect.vertical,
    ``Cue.ResidueDirect.near_vertical, ``Cue.ResidueDirect.center, ``Cue.ResidueDirect.radial_nonzero,
    ``Cue.ResidueDirect.radial_residue, ``Cue.ResidueDirect.nonzero, ``Cue.ResidueDirect.converges,
    ``Cue.ResidueDirect.direct, ``Cue.ResidueDirect.direct_ratios, ``Cue.ResidueDirect.identify,
    ``Cue.ResidueDirect.realize, ``Cue.ResidueDirect.RatiosAt.values, ``Cue.ResidueDirect.global_ratios,
    ``Cue.ResidueNormalized.seven, ``Cue.ResidueNormalized.six, ``Cue.ResidueNormalized.values,
    ``Cue.ResidueNormalized.comparison, ``Cue.ResidueNormalized.pair_exterior,
    ``Cue.ResidueNormalized.ratios, ``Cue.ResidueOuter.choose, ``Cue.ResidueOuter.Local.expression,
    ``Cue.ResidueOuter.assemble, ``Cue.ResidueParameter.off_axis, ``Cue.ResidueParameter.connected,
    ``Cue.ResidueParameter.radial_analytic, ``Cue.ResidueParameter.pair_analytic,
    ``Cue.ResidueParameter.comparison, ``Cue.ResidueParameter.scaled_ratios,
    ``Cue.ResidueParameter.first_analytic, ``Cue.ResidueParameter.ratios,
    ``Cue.ResidueParameter.ratios_germ, ``Cue.ResiduePhysical.agreement,
    ``Cue.ResiduePhysical.meromorphic, ``Cue.ResiduePhysical.chart_residues,
    ``Cue.ResiduePhysical.physical_residues, ``Cue.ResiduePhysical.extract, ``Cue.ResiduePhysical.ratios,
    ``Cue.ResidueSampled.analytic_between, ``Cue.ResidueSampled.regular, ``Cue.ResidueSampled.radial,
    ``Cue.ResidueSampled.nonzero, ``Cue.ResidueSampled.charts, ``Cue.ResidueSampled.direct_ratios,
    ``Cue.ResidueSequence.real_samples, ``Cue.ResidueSequence.raw_eq,
    ``Cue.ResidueSequence.Samples.extend, ``Cue.ResidueSequence.Cluster.patch,
    ``Cue.ResidueSequence.comparison, ``Cue.ResidueSequence.scaled_ratios, ``Cue.ResidueSequence.ratios,
    ``Cue.ResidueSequence.ratios_germ, ``Cue.ResidueTerms.Den.entire, ``Cue.ResidueTerms.Den.nonzero,
    ``Cue.ResidueTerms.Den.shift, ``Cue.ResidueTerms.Piece.sum, ``Cue.ResidueTerms.Piece.div,
    ``Cue.ResidueTerms.Piece.mellin, ``Cue.ResidueTerms.Piece.meromorphic,
    ``Cue.ResidueTerms.Piece.regular, ``Cue.ResidueTerms.Subtractions.meromorphic,
    ``Cue.ResidueTerms.Subtractions.residue, ``Cue.ResidueWindow.open_region,
    ``Cue.ResidueWindow.connected_region, ``Cue.ResidueWindow.continue_on, ``Cue.ResidueWindow.Tail.top,
    ``Cue.ResidueWindow.Tail.converges, ``Cue.ResidueWindow.Tail.analytic, ``Cue.ResidueWindow.faces_mem,
    ``Cue.ResidueWindow.eight, ``Cue.ResidueWindow.original, ``Cue.ResidueWindow.meromorphic,
    ``Cue.ResidueWindow.residues, ``Cue.ResidueWindow.unique, ``Cue.ResidueWindow.local_unique,
    ``Cue.Resolved.negative_rational, ``Cue.Resolved.factor_residue, ``Cue.Resolved.factor_clears,
    ``Cue.Resolved.Chart.agreement, ``Cue.Resolved.Chart.factor_integrable,
    ``Cue.Resolved.Chart.iterated_integral, ``Cue.Resolved.Chart.meromorphic,
    ``Cue.Resolved.Chart.regular, ``Cue.Resolved.Chart.pole, ``Cue.Resolved.Chart.clears,
    ``Cue.Resolved.Chart.strip, ``Cue.Resolved.Expansion.agreement, ``Cue.Resolved.Expansion.meromorphic,
    ``Cue.Resolved.Expansion.regular, ``Cue.Resolved.Expansion.pole, ``Cue.Resolved.Expansion.clears,
    ``Cue.Resolved.Expansion.strip, ``Cue.Resolved.Expansion.pole_le, ``Cue.Resolved.Expansion.unique,
    ``Cue.Resolved.regularizes, ``Cue.Resolved.continue_equation, ``Cue.Results.converges,
    ``Cue.Results.smooth_F, ``Cue.Results.eq32, ``Cue.Results.exterior, ``Cue.Results.weak,
    ``Cue.Results.continue_pairing, ``Cue.Period.eval_reverse11, ``Cue.Period.eval_gaugeCoeff,
    ``Cue.SeriesBound.hol, ``Cue.SeriesBound.bound, ``Cue.SeriesEquation.add_finite,
    ``Cue.SeriesEquation.shifted, ``Cue.SeriesEquation.convolution, ``Cue.SeriesEquation.equation,
    ``Cue.SeriesFactor.Factor.mul, ``Cue.SeriesFactor.Factor.unit, ``Cue.SeriesFactor.analytic_row,
    ``Cue.SeriesFactor.row_factor, ``Cue.SeriesFactor.factor, ``Cue.SeriesFactor.clears,
    ``Cue.SeriesGrowth.initial, ``Cue.SeriesGrowth.Growth.next, ``Cue.SeriesGrowth.Growth.jet,
    ``Cue.SeriesGrowth.Growth.analytic, ``Cue.SeriesGrowth.zero, ``Cue.SeriesGrowth.smooth_x,
    ``Cue.SeriesGrowth.Growth.smooth, ``Cue.SeriesGrowth.Growth.limit, ``Cue.SeriesGrowth.Growth.extend,
    ``Cue.SeriesGrowth.Growth.bounded, ``Cue.SeriesGrowth.Growth.summable, ``Cue.SeriesJets.term_eq,
    ``Cue.SeriesJets.power, ``Cue.SeriesJets.term_deriv, ``Cue.SeriesJets.shift_deriv,
    ``Cue.SeriesJets.normalized, ``Cue.SeriesJets.scaled, ``Cue.SeriesJets.limit,
    ``Cue.SeriesJoint.Wide.mul, ``Cue.SeriesJoint.Wide.radial, ``Cue.SeriesJoint.Wide.cont,
    ``Cue.SeriesJoint.Wide.der, ``Cue.SeriesJoint.Wide.sum, ``Cue.SeriesJoint.split,
    ``Cue.SeriesJoint.next_ready, ``Cue.SeriesJoint.shifted, ``Cue.SeriesLower.pair,
    ``Cue.SeriesLowerBox.nonneg, ``Cue.SeriesLowerBox.real_power, ``Cue.SeriesLowerBox.d_pos,
    ``Cue.SeriesLowerBox.cont, ``Cue.SeriesLowerBox.c_pos, ``Cue.SeriesLowerBox.integral,
    ``Cue.SeriesLowerBox.part, ``Cue.SeriesLowerBox.box, ``Cue.SeriesLowerCore.shift_bound,
    ``Cue.SeriesLowerCore.chord, ``Cue.SeriesLowerCore.radius, ``Cue.SeriesLowerPair.small,
    ``Cue.SeriesLowerPair.upper, ``Cue.SeriesLowerPair.lower, ``Cue.SeriesMatch.one,
    ``Cue.SeriesMatch.positive, ``Cue.SeriesMatch.analytic, ``Cue.SeriesMatch.propagate,
    ``Cue.SeriesPhysical.original', ``Cue.SeriesSamples.OnStrip.iff_seq, ``Cue.SeriesSamples.shifted,
    ``Cue.SeriesSamples.integral, ``Cue.SeriesSamples.ne, ``Cue.SeriesSamples.accumulation,
    ``Cue.SeriesSamples.of_all, ``Cue.SeriesSamples.propagate, ``Cue.SeriesSeed.poly,
    ``Cue.SeriesSeed.ray, ``Cue.SeriesStrip.next, ``Cue.SeriesStrip.peel, ``Cue.SeriesStrip.forward,
    ``Cue.SeriesStrip.backward, ``Cue.SeriesTaylor.analytic, ``Cue.SeriesTranslate.mode_at,
    ``Cue.SeriesTranslate.avoid, ``Cue.SeriesTranslate.residues, ``Cue.SharpData.denominator,
    ``Cue.SharpData.identity, ``Cue.SharpData.factor_eq, ``Cue.SharpData.den_eq, ``Cue.SharpData.at_zero,
    ``Cue.SharpPoles.Clears.mul, ``Cue.SharpPoles.unit, ``Cue.SharpPoles.seq_analytic,
    ``Cue.SharpPoles.seq_zero, ``Cue.SharpPoles.distinct, ``Cue.SharpPoles.simple,
    ``Cue.SharpPoles.merge, ``Cue.SharpPoles.factorization, ``Cue.SharpPoles.four, ``Cue.SharpPoles.pole,
    ``Cue.SharpPoles.rational, ``Cue.SharpPoles.outside, ``Cue.SharpPoles.bound, ``Cue.SharpRec.ready,
    ``Cue.SharpRec.descent, ``Cue.SharpRec.recurrence, ``Cue.SharpRec.entire, ``Cue.SharpRec.nonzero,
    ``Cue.SharpShift.seven, ``Cue.SharpShift.dense, ``Cue.SharpShift.main, ``Cue.SharpShift.derived,
    ``Cue.SharpShift.eliminate, ``Cue.SharpShift.lower]

private def auditPureClaims7 : Array Lean.Name := #[
    ``Cue.SharpShift.sharp, ``Cue.ShiftIdentity.analytic, ``Cue.ShiftIdentity.beta_entire,
    ``Cue.ShiftIdentity.goodL, ``Cue.ShiftIdentity.goodD, ``Cue.ShiftIdentity.goodNext,
    ``Cue.ShiftTests.Good.radial, ``Cue.ShiftTests.Good.parameter, ``Cue.ShiftTests.Good.joint,
    ``Cue.ShiftTests.Good.down, ``Cue.ShiftTests.Good.der, ``Cue.ShiftTests.Good.coefficient,
    ``Cue.ShiftTests.Ready.down, ``Cue.ShiftTests.Ready.mul, ``Cue.ShiftTests.Ready.add,
    ``Cue.ShiftTests.Ready.sub, ``Cue.ShiftTests.Ready.der, ``Cue.ShiftTests.Ready.iter,
    ``Cue.ShiftTests.Ready.sum, ``Cue.SmoothTesting.detect, ``Cue.Exps.idx_apply, ``Cue.Exps.tab_get,
    ``Cue.Exps.idx_plus, ``Cue.Exps.idx_unit, ``Cue.Exps.idx_lower, ``Cue.Exps.idx_zero,
    ``Cue.Poly.denL_nil, ``Cue.Poly.denL_cons, ``Cue.Poly.denL_append, ``Cue.Poly.denL_push,
    ``Cue.Poly.denL_collect, ``Cue.Poly.denL_fold, ``Cue.Poly.denL_norm, ``Cue.Poly.denL_times,
    ``Cue.Poly.denL_prod, ``Cue.Poly.denL_neg, ``Cue.Poly.denL_diff, ``Cue.Poly.denote_cn,
    ``Cue.Poly.denote_var, ``Cue.Poly.denote_add, ``Cue.Poly.denote_neg, ``Cue.Poly.denote_sub,
    ``Cue.Poly.denote_mul, ``Cue.Poly.denote_diff, ``Cue.Poly.denote_reduce, ``Cue.Poly.denote_ofNat,
    ``Cue.Poly.denote_pow, ``Cue.Poly.sound, ``Cue.StepAlgebra.positive, ``Cue.StepAlgebra.A_ne,
    ``Cue.StepAlgebra.BC_ne, ``Cue.StepAlgebra.num_eval, ``Cue.StepAlgebra.den_eval,
    ``Cue.StepEuler.raise_smooth, ``Cue.StepEuler.good, ``Cue.StepEuler.basic,
    ``Cue.StepEuler.total_deriv, ``Cue.StepEuler.actual_deriv, ``Cue.StepEuler.iterate,
    ``Cue.StepExpansion.control, ``Cue.StepExpansion.real_value, ``Cue.StepFinal.plus,
    ``Cue.StepFinal.minus, ``Cue.StepJet.Has.convert, ``Cue.StepJet.Has.add, ``Cue.StepJet.Has.mul,
    ``Cue.StepJet.known, ``Cue.StepJet.C, ``Cue.StepJet.id, ``Cue.StepJet.Has.raise,
    ``Cue.StepJet.expand, ``Cue.StepJet.vanish_eq, ``Cue.StepPoly.ev_pure, ``Cue.StepRaw.D_ne,
    ``Cue.StepRaw.smooth, ``Cue.StepRaw.near, ``Cue.StepRaw.pos, ``Cue.StepRaw.good, ``Cue.StepRaw.norm,
    ``Cue.StepRows.regular, ``Cue.StepRows.q_jet, ``Cue.StepRows.smooth, ``Cue.StepRows.twice_val,
    ``Cue.StepRows.raised, ``Cue.StepRows.match_layers, ``Cue.StepSimple.continuous_force,
    ``Cue.StepSimple.step, ``Cue.StepSimple.first, ``Cue.StepSimple.collision, ``Cue.StepSimple.bound,
    ``Cue.StepSystem.left_smooth, ``Cue.StepSystem.expansion, ``Cue.StepTaylor.shift,
    ``Cue.StepTaylor.fourth, ``Cue.StepUniform.poly, ``Cue.StepUniform.raw, ``Cue.Stokes.field_A,
    ``Cue.Stokes.field_B, ``Cue.Stokes.field_delta, ``Cue.Stokes.field_e, ``Cue.Stokes.e_flux,
    ``Cue.Stokes.product_rule, ``Cue.Stokes.cancel_B, ``Cue.Stokes.pointwise, ``Cue.Stokes.integrated,
    ``Cue.Strip.reduction, ``Cue.Strip.connection, ``Cue.Period.nat_0, ``Cue.Period.nat_1,
    ``Cue.Period.nat_2, ``Cue.Period.nat_3, ``Cue.Period.nat_4, ``Cue.Period.nat_5, ``Cue.Period.nat_6,
    ``Cue.Period.nat_9, ``Cue.Period.nat_18, ``Cue.Period.nat_27, ``Cue.Period.EA_HA,
    ``Cue.Period.tangent, ``Cue.Period.tangent_axes, ``Cue.Period.logarithmic,
    ``Cue.Period.discriminant_weights, ``Cue.Period.q_succ, ``Cue.Period.weighted_sum,
    ``Cue.TestFamily.Family.test, ``Cue.TestFamily.Test.timesX, ``Cue.TestFamily.Family.timesX,
    ``Cue.TestFamily.Family.times, ``Cue.TestFamily.Family.d, ``Cue.TestFamily.Family.iter,
    ``Cue.TestFamily.coefficient_test, ``Cue.TestFamily.Family.zero, ``Cue.TestFamily.Family.sum,
    ``Cue.TestFamily.transpose_family, ``Cue.TestSpace.pair_eval, ``Cue.TestSpace.assemble,
    ``Cue.TestSpace.build, ``Cue.Theorem31.physical, ``Cue.Theorem31.complete, ``Cue.Torus.cube_compact,
    ``Cue.Torus.dt_contDiff, ``Cue.Torus.dt_deriv, ``Cue.Torus.angular_integrable,
    ``Cue.Torus.continuous_integral, ``Cue.Torus.hasDerivAt_integral, ``Cue.Torus.contDiff_integral,
    ``Cue.Torus.iteratedDeriv_integral, ``Cue.Torus.jet_integral_contDiff,
    ``Cue.Torus.jet_integral_derivative, ``Cue.Torus.weight_integral_contDiff,
    ``Cue.Torus.weight_integral_iteratedDeriv, ``Cue.Mellin.transverse_original,
    ``Cue.Mellin.transverse_integrable, ``Cue.Mellin.scaled_reduction, ``Cue.Mellin.halfPlane_models,
    ``Cue.Mellin.halfPlane_meromorphic, ``Cue.TripleCone.root_sq, ``Cue.TripleCone.root_three,
    ``Cue.TripleCone.E_eq, ``Cue.TripleCone.slope_diag, ``Cue.TripleCone.difference,
    ``Cue.TripleCone.tips, ``Cue.TripleCone.r2_deriv, ``Cue.TripleCone.chart,
    ``Cue.TripleCone.normal_form, ``Cue.TripleCone.smooth_slope, ``Cue.TripleCone.smooth_T,
    ``Cue.TripleCone.smooth_B, ``Cue.TripleCone.smooth_W, ``Cue.TripleCone.adjust_derivative,
    ``Cue.TripleCone.physical, ``Cue.TripleCone.scale, ``Cue.TripleCone.at_zero,
    ``Cue.TripleCone.smooth_inside, ``Cue.TripleCone.limiting_model, ``Cue.TripleCone.simple,
    ``Cue.TripleCone.frozen, ``Cue.UniformTest.UJet.jet, ``Cue.UniformTest.UJet.good,
    ``Cue.UniformTest.UJet.sub, ``Cue.UniformTest.UJet.sum, ``Cue.UniformTest.UJet.initial,
    ``Cue.UniformTest.UJet.param, ``Cue.UniformTest.UJet.down, ``Cue.UniformTest.UJet.up,
    ``Cue.UniformTest.UJet.der, ``Cue.UniformTest.UJet.iter, ``Cue.UniformTest.UJet.bound,
    ``Cue.UniformTest.UJet.integral_bound, ``Cue.UniformWeight.continuous, ``Cue.UnitaryBase.compact,
    ``Cue.UnitaryBase.ct, ``Cue.UnitaryBase.cd, ``Cue.UnitaryBase.ce, ``Cue.UnitaryBase.unit,
    ``Cue.UnitaryBase.mul, ``Cue.UnitaryBase.translate, ``Cue.UnitaryBase.mass,
    ``Cue.UnitaryContractions.squares, ``Cue.UnitaryContractions.row, ``Cue.UnitaryContractions.mixed,
    ``Cue.UnitaryContractions.diagonal, ``Cue.UnitaryContractions.combine,
    ``Cue.UnitaryIBP.under_integral, ``Cue.UnitaryIBP.word_deriv, ``Cue.UnitaryIBP.trace_deriv,
    ``Cue.UnitaryIBP.speed_deriv, ``Cue.UnitaryIBP.derivative, ``Cue.UnitaryIBP.invariant,
    ``Cue.UnitaryIBP.joint, ``Cue.UnitaryIBP.at_zero, ``Cue.UnitaryIBP.zero, ``Cue.UnitaryLaw.zero,
    ``Cue.UnitaryLaw.relations, ``Cue.UnitaryPhase.C₀, ``Cue.UnitaryPhase.S₀, ``Cue.UnitaryPhase.cont_C,
    ``Cue.UnitaryPhase.cont_S, ``Cue.UnitaryPhase.dC, ``Cue.UnitaryPhase.dS,
    ``Cue.UnitaryPhase.star_deriv, ``Cue.UnitaryPhase.unit, ``Cue.UnitaryPhase.determinant,
    ``Cue.UnitaryPhase.central, ``Cue.UnitaryPolynomial.adj, ``Cue.UnitaryPolynomial.pair,
    ``Cue.UnitaryPolynomial.expand, ``Cue.UnitaryPolynomial.derivative, ``Cue.UnitaryRotation.unit,
    ``Cue.UnitaryRotation.determinant, ``Cue.UnitaryRotation.starC, ``Cue.UnitaryRotation.starS,
    ``Cue.UnitaryRotation.circle, ``Cue.UnitaryRotation.det_turn, ``Cue.UnitaryRotation.cp,
    ``Cue.UnitaryRotation.cv, ``Cue.UnitaryRotation.product, ``Cue.UnitaryRotation.trace,
    ``Cue.UnitaryRotation.velocity, ``Cue.Velocity.add, ``Cue.Velocity.sub, ``Cue.Velocity.mul,
    ``Cue.Velocity.constant, ``Cue.Velocity.hold_u, ``Cue.Velocity.hold_x₁, ``Cue.Velocity.hold_x₂,
    ``Cue.Velocity.hold_x₃, ``Cue.Velocity.hold_e₁, ``Cue.Velocity.hold_e₂, ``Cue.Velocity.hold_e₃,
    ``Cue.Velocity.hold_var, ``Cue.Velocity.hold_eval, ``Cue.Velocity.hold_A, ``Cue.Velocity.hold_B,
    ``Cue.Velocity.hold_Δ, ``Cue.Velocity.hold_conj, ``Cue.Velocity.hold_kernel, ``Cue.Velocity.hold_jet,
    ``Cue.VerticalBeta.Moderate.mul, ``Cue.VerticalBeta.Moderate.linear,
    ``Cue.VerticalBeta.Moderate.base, ``Cue.VerticalBeta.beta_bound, ``Cue.VerticalBeta.major,
    ``Cue.VerticalBeta.moderate, ``Cue.VerticalDen.leading, ``Cue.VerticalDen.rest_lower,
    ``Cue.VerticalDen.other, ``Cue.VerticalDen.lower, ``Cue.VerticalExp.lower_pos,
    ``Cue.VerticalExp.lower, ``Cue.VerticalExp.control, ``Cue.VerticalExp.double,
    ``Cue.VerticalExp.constant, ``Cue.VerticalGamma.rate, ``Cue.VerticalGamma.normalizer,
    ``Cue.VerticalGrowth.depth, ``Cue.VerticalGrowth.restrict_norm, ``Cue.VerticalLiouville.high,
    ``Cue.VerticalLiouville.descent, ``Cue.VerticalLiouville.constant,
    ``Cue.VerticalNumerator.root_param, ``Cue.VerticalNumerator.finite, ``Cue.VerticalNumerator.shifted,
    ``Cue.VerticalNumerator.bound_num, ``Cue.VerticalPeriod.translate, ``Cue.VerticalPeriod.choice,
    ``Cue.VerticalPeriod.eventual, ``Cue.VerticalPeriod.extend, ``Cue.VerticalPeriod.strip,
    ``Cue.VerticalPeriod.bound, ``Cue.VerticalScale.analytic_gamma, ``Cue.VerticalScale.Good.mul,
    ``Cue.VerticalScale.base, ``Cue.VerticalScale.quotient, ``Cue.VerticalScale.step,
    ``Cue.VerticalScale.combine, ``Cue.VerticalShift.ev_good, ``Cue.VerticalShift.lead_good,
    ``Cue.VerticalShift.split, ``Cue.VerticalShift.next_ready, ``Cue.VerticalShift.shifted,
    ``Cue.VerticalSine.derivative, ``Cue.VerticalSine.differentiable, ``Cue.VerticalSine.simple,
    ``Cue.VerticalSine.value, ``Cue.VerticalSine.identity, ``Cue.VerticalSine.negative,
    ``Cue.VerticalSine.analytic, ``Cue.VerticalTest.Sep.radial, ``Cue.VerticalTest.Sep.der,
    ``Cue.VerticalTest.Sep.sum, ``Cue.VerticalTest.Sep.eval, ``Cue.VerticalTest.Parametric.const,
    ``Cue.VerticalTest.Parametric.add, ``Cue.VerticalTest.Parametric.mul,
    ``Cue.VerticalTest.Parametric.sub_const, ``Cue.VerticalTest.bound,
    ``Cue.VerticalTransportStart.start, ``Cue.VerticalTransportStrip.parameter,
    ``Cue.VerticalTransportStrip.analytic, ``Cue.VerticalTransportStrip.meromorphic,
    ``Cue.VerticalTransportStrip.den_diff, ``Cue.VerticalTransportStrip.num_diff,
    ``Cue.WallAbel.mass_pos, ``Cue.WallAbel.mass_mono, ``Cue.WallAbel.absolute,
    ``Cue.WallBoundary.continuous, ``Cue.WallCayley.j_pos, ``Cue.WallCayley.j_meas,
    ``Cue.WallCayley.J_meas, ``Cue.WallCayley.image, ``Cue.WallCayley.preserve, ``Cue.WallCayley.density,
    ``Cue.WallCayley.preserve_cube, ``Cue.WallCayley.substitution, ``Cue.WallCayley.triple_change,
    ``Cue.WallCenter.measurable, ``Cue.WallCenter.cut_deriv, ``Cue.WallCenter.wrap_inj,
    ``Cue.WallCenter.wrap_image, ``Cue.WallCenter.diff_point, ``Cue.WallCenter.preserve,
    ``Cue.WallCenter.prod, ``Cue.WallCenter.cube_eq, ``Cue.WallCenter.three, ``Cue.WallCenter.unit_wrap,
    ``Cue.WallCenter.triple_wrap, ``Cue.WallCenter.pair_wrap, ``Cue.WallCenter.weight_wrap,
    ``Cue.WallCenter.centered, ``Cue.WallCompare.reflected, ``Cue.WallCompare.compare,
    ``Cue.WallCompare.nonzero, ``Cue.WallCompare.moment, ``Cue.WallComplex.power,
    ``Cue.WallComplex.weight_bound, ``Cue.WallComplex.compare, ``Cue.WallCut.rotation,
    ``Cue.WallCut.triple_rot, ``Cue.WallCut.regular_rot, ``Cue.WallCut.partition,
    ``Cue.WallCut.smooth_unit, ``Cue.WallCut.smooth_chord, ``Cue.WallCut.smooth_bump,
    ``Cue.WallCut.smooth_ψ, ``Cue.WallCut.even, ``Cue.WallCut.smooth_rot, ``Cue.WallCut.smooth_triple,
    ``Cue.WallCut.smooth_pair, ``Cue.WallCut.smooth_regular, ``Cue.WallCut.one, ``Cue.WallCut.zero,
    ``Cue.WallCut.triple_support, ``Cue.WallCut.pair_support, ``Cue.WallCut.cover,
    ``Cue.WallCut.pair_face, ``Cue.WallCut.roots, ``Cue.WallCut.vanish, ``Cue.WallDensities.triple_eq,
    ``Cue.WallDensities.even_window, ``Cue.WallDensities.window_sep, ``Cue.WallDensities.branch_eq,
    ``Cue.WallDensities.pair_eq, ``Cue.WallDerivative.differentiable_base,
    ``Cue.WallDerivative.pointwise, ``Cue.WallDerivative.convergence, ``Cue.WallDerivative.measurable,
    ``Cue.WallDifference.shifted, ``Cue.WallDifference.edge_pos, ``Cue.WallInside.physical_nonneg,
    ``Cue.WallInside.inner, ``Cue.WallInside.outer, ``Cue.WallInside.positive, ``Cue.WallInside.near,
    ``Cue.WallJoined.constant, ``Cue.WallJoined.join, ``Cue.WallJoined.patch, ``Cue.WallJoined.residues,
    ``Cue.WallMaps.triple_integral, ``Cue.WallMaps.pair_integral]

private def auditPureClaims8 : Array Lean.Name := #[
    ``Cue.WallMaps.coordinates, ``Cue.WallMaps.physical_identity, ``Cue.WallMean.tail,
    ``Cue.WallMean.cancel, ``Cue.WallMean.norm_integrable, ``Cue.WallMean.integrable,
    ``Cue.WallMean.mean, ``Cue.WallMonotone.Q_nonneg, ``Cue.WallMonotone.increment,
    ``Cue.WallMonotone.cubic_eq, ``Cue.WallMonotone.lower, ``Cue.WallMonotone.mono,
    ``Cue.WallMonotone.strict, ``Cue.WallMonotone.pos, ``Cue.WallMonotone.regular,
    ``Cue.WallPair.measurable, ``Cue.WallPair.pair_change, ``Cue.WallPairFold.gap_q,
    ``Cue.WallPairFold.image, ``Cue.WallPairFold.fold, ``Cue.WallPairLine.affine,
    ``Cue.WallPairLine.line, ``Cue.WallPhysical.measure, ``Cue.WallPhysical.embedded,
    ``Cue.WallPhysical.preimage, ``Cue.WallPhysical.rotate_weight, ``Cue.WallPhysical.rotate_moment,
    ``Cue.WallPhysical.integrable, ``Cue.WallPhysical.assemble, ``Cue.WallPhysical.good,
    ``Cue.WallPhysical.right, ``Cue.WallPhysical.almost_good, ``Cue.WallPhysical.ae_assemble,
    ``Cue.WallPower.normalized, ``Cue.WallPower.estimate, ``Cue.WallRate.driver, ``Cue.WallRate.powered,
    ``Cue.WallResidual.smooth_cut, ``Cue.WallResidual.near, ``Cue.WallResidual.away,
    ``Cue.WallResidual.smooth_ordinary, ``Cue.WallResidual.outer, ``Cue.WallResidual.valid,
    ``Cue.WallResidual.split, ``Cue.WallResidual.local_error, ``Cue.WallResidual.integral_error,
    ``Cue.WallResidual.assemble, ``Cue.WallSharp.smooth_J, ``Cue.WallSharp.energy, ``Cue.WallSharp.power,
    ``Cue.WallSharp.driver, ``Cue.WallSharp.powered, ``Cue.WallSmooth.radius_sq_pos,
    ``Cue.WallSmooth.smooth_radius, ``Cue.WallSmooth.radius_eq, ``Cue.WallSmooth.base_eq,
    ``Cue.WallSmooth.smooth_base, ``Cue.WallSmooth.smooth_D, ``Cue.WallSmooth.gap,
    ``Cue.WallSmooth.positive, ``Cue.WallSmooth.smooth_clean, ``Cue.WallSmooth.smooth,
    ``Cue.WallSmooth.germ, ``Cue.WallSmooth.regular_smooth, ``Cue.WallTrace.continuous_B,
    ``Cue.WallTrace.continuous_slice, ``Cue.WallTrace.measurable, ``Cue.WallTrace.exterior,
    ``Cue.WallTrace.pointwise, ``Cue.WallTrace.negative, ``Cue.WallTrace.analytic,
    ``Cue.WallTrace.monotone_norm, ``Cue.WallTrace.dominated, ``Cue.WallTrace.integrable,
    ``Cue.WallTrace.limit, ``Cue.WallZero.factor, ``Cue.WallZero.unit, ``Cue.WallZero.analytic,
    ``Cue.WeakGauge.dual_smooth, ``Cue.WeakGauge.dual_vanish, ``Cue.WeakGauge.dual_factor,
    ``Cue.WeakGauge.integrand, ``Cue.WeakGauge.weak_s, ``Cue.WeakParts.vanish_deriv,
    ``Cue.WeakParts.vanish_product, ``Cue.WeakParts.vanish_all, ``Cue.WeakParts.parts,
    ``Cue.WeakParts.parts_product, ``Cue.WeakParts.weak_ode, ``Cue.WeakParts.p_smooth,
    ``Cue.WeakParts.adjoint_continuous, ``Cue.WeakParts.adjoint_diff, ``Cue.WeakParts.adjoint_vanish,
    ``Cue.WeakParts.weak_adjoint, ``Cue.WeakShift.transpose, ``Cue.WeakShift.weak, ``Cue.WeylAE.lower,
    ``Cue.WeylAE.log_ae, ``Cue.WeylAE.almost, ``Cue.WeylBox.continuous_base,
    ``Cue.WeylBox.continuous_density, ``Cue.WeylBox.compact, ``Cue.WeylBox.positive,
    ``Cue.WeylBox.nonzero, ``Cue.WeylBox.initial, ``Cue.WeylBox.pair, ``Cue.WeylBox.weighted,
    ``Cue.WeylBox.tested, ``Cue.WeylBox.absolute, ``Cue.WeylBox.slices, ``Cue.WeylBox.analytic,
    ``Cue.WeylBox.unique, ``Cue.WeylBox.agreement, ``Cue.WeylCoordinates.niceT,
    ``Cue.WeylCoordinates.niceD, ``Cue.WeylCoordinates.niceV, ``Cue.WeylCoordinates.normD,
    ``Cue.WeylCoordinates.second, ``Cue.WeylCoordinates.delta_conj, ``Cue.WeylCoordinates.discriminant,
    ``Cue.WeylCoordinates.density_eq, ``Cue.WeylCutoff.smooth, ``Cue.WeylCutoff.near,
    ``Cue.WeylCutoff.away, ``Cue.WeylCutoff.absolute, ``Cue.WeylCutoff.right, ``Cue.WeylCutoff.finite,
    ``Cue.WeylCutoff.values, ``Cue.WeylCutoff.chart, ``Cue.WeylCutoff.residues, ``Cue.WeylCutoff.ratios,
    ``Cue.WeylDirections.make, ``Cue.WeylDirections.Jet.replace, ``Cue.WeylDirections.constant,
    ``Cue.WeylDirections.Jet.mul, ``Cue.WeylDirections.Jet.add, ``Cue.WeylDirections.Jet.sub,
    ``Cue.WeylDirections.Jet.star, ``Cue.WeylDirections.Jet.pow, ``Cue.WeylDirections.Jet.scale,
    ``Cue.WeylDirections.Jet.eigen, ``Cue.WeylDirections.angular_cancel, ``Cue.WeylDirections.Cancel.add,
    ``Cue.WeylDirections.Cancel.sub, ``Cue.WeylDirections.Jet.cancel, ``Cue.WeylDrift.pairs,
    ``Cue.WeylDrift.squares, ``Cue.WeylDrift.mixed, ``Cue.WeylDrift.density_derivative,
    ``Cue.WeylDrift.flat, ``Cue.WeylDrift.weighted, ``Cue.WeylDrift.variation, ``Cue.WeylIBP.cancel,
    ``Cue.WeylIBP.phase, ``Cue.WeylIBP.ct, ``Cue.WeylIBP.cd, ``Cue.WeylIBP.carried, ``Cue.WeylIBP.finite,
    ``Cue.WeylIBP.loop, ``Cue.WeylJets.cancel, ``Cue.WeylJets.cancel_center, ``Cue.WeylJets.root,
    ``Cue.WeylJets.root_center, ``Cue.WeylJets.trace, ``Cue.WeylJets.det, ``Cue.WeylJets.speed,
    ``Cue.WeylJets.trace_center, ``Cue.WeylJets.det_center, ``Cue.WeylJets.central,
    ``Cue.WeylJets.monomial, ``Cue.WeylJets.weight, ``Cue.WeylJets.weight_center, ``Cue.WeylLaws.domain,
    ``Cue.WeylLaws.entire, ``Cue.WeylLaws.jets, ``Cue.WeylLaws.law, ``Cue.WeylLaws.continuous,
    ``Cue.WeylLaws.equal, ``Cue.WeylMeasure.norm_pos, ``Cue.WeylMeasure.cw, ``Cue.WeylMeasure.measurable,
    ``Cue.WeylMeasure.finite, ``Cue.WeylMeasure.carried, ``Cue.WeylMeasure.coe_w,
    ``Cue.WeylMeasure.integral, ``Cue.WeylMeasure.integrable, ``Cue.WeylMeasure.factor,
    ``Cue.WeylMeasure.one, ``Cue.WeylMeasure.phase, ``Cue.WeylMeasure.loop, ``Cue.WeylMeasure.relations,
    ``Cue.WeylModel.Model.integrable, ``Cue.WeylModel.integrable, ``Cue.WeylModel.star,
    ``Cue.WeylModel.cancel, ``Cue.WeylModel.centre, ``Cue.WeylModel.loop,
    ``Cue.WeylNormalization.volume_eq, ``Cue.WeylNormalization.one, ``Cue.WeylNormalization.three,
    ``Cue.WeylNormalization.three_star, ``Cue.WeylNormalization.two, ``Cue.WeylNormalization.weight,
    ``Cue.WeylNormalization.normalization, ``Cue.WeylPolynomial.Span.sub,
    ``Cue.WeylPolynomial.Span.times, ``Cue.WeylPolynomial.Span.mul, ``Cue.WeylPolynomial.Span.star,
    ``Cue.WeylPolynomial.Span.pow, ``Cue.WeylPolynomial.Span.continuous, ``Cue.WeylPolynomial.Span.agree,
    ``Cue.WeylPolynomial.polynomial, ``Cue.WeylPolynomial.powers, ``Cue.WeylStrip.absolute,
    ``Cue.WeylStrip.analytic, ``Cue.WeylStrip.angular, ``Cue.WeylStrip.physical,
    ``Cue.WeylStrip.analytic_ds, ``Cue.WeylStrip.agreement, ``Cue.WeylStrip.eq32, ``Cue.WeylSub.test,
    ``Cue.WeylSub.integrand, ``Cue.WeylSub.pairing, ``Cue.WeylWords.expand, ``Cue.WeylWords.forward,
    ``Cue.WeylWords.unique, ``Cue.WeylZero.ZeroMean.add, ``Cue.WeylZero.ZeroMean.sub,
    ``Cue.WeylZero.ZeroMean.times, ``Cue.WeylZero.ZeroMean.replace, ``Cue.ZeroLocus.kernel_zero,
    ``Cue.ZeroLocus.norm_kernel, ``Cue.ZeroLocus.kernel_hasFDerivAt_of_ne_zero,
    ``Cue.ZeroLocus.kernel_continuous, ``Cue.ZeroLocus.kernel_hasFDerivAt_zero,
    ``Cue.ZeroLocus.kernel_hasFDerivAt, ``Cue.ZeroLocus.kernel_contDiff, ``Cue.ZeroLocus.kernel_six,
    ``Cue.ZeroLocus.x_ne, ``Cue.ZeroLocus.e₃_ne, ``Cue.ZeroLocus.x_conj, ``Cue.ZeroLocus.B_conj,
    ``Cue.ZeroLocus.regular_form, ``Cue.ZeroLocus.smooth_x₁, ``Cue.ZeroLocus.smooth_x₂,
    ``Cue.ZeroLocus.smooth_x₃, ``Cue.ZeroLocus.smooth_e₁, ``Cue.ZeroLocus.smooth_e₂,
    ``Cue.ZeroLocus.smooth_e₃, ``Cue.ZeroLocus.smooth_Δ, ``Cue.ZeroLocus.smooth_A,
    ``Cue.ZeroLocus.smooth_u, ``Cue.ZeroLocus.smooth_variable, ``Cue.ZeroLocus.smooth_evalAt,
    ``Cue.ZeroLocus.jet_contDiff, ``Cue.ZeroLocus.eval_A, ``Cue.ZeroLocus.eval_B,
    ``Cue.ZeroLocus.weight_contDiff, ``Cue.ZeroLocus.smooth_circle, ``Cue.ZeroLocus.x_periodic,
    ``Cue.ZeroLocus.jet_periodic, ``Cue.ZeroLocus.flux_C1, ``Cue.ZeroLocus.angular_exact,
    ``Cue.ZeroLocus.A_ne, ``Cue.ZeroLocus.x_scale, ``Cue.ZeroLocus.delta_sign]

private def auditComputedClaims1 : Array Lean.Name := #[
    ``Cue.AbsoluteAnchor.numerator, ``Cue.AbsoluteBridge.proportional, ``Cue.AbsoluteBridge.cleared,
    ``Cue.AbsoluteCharts.all, ``Cue.AbsoluteCharts.regular, ``Cue.AbsoluteCharts.at_face,
    ``Cue.AbsoluteCollision.four₄, ``Cue.AbsoluteCollision.four₃, ``Cue.AbsoluteCollision.half₃,
    ``Cue.AbsoluteCollision.half₂, ``Cue.AbsoluteConnection.coefficients, ``Cue.AbsoluteConnection.both,
    ``Cue.AbsoluteDominant.generic, ``Cue.AbsoluteDouble.all_three, ``Cue.AbsoluteEdges.four,
    ``Cue.AbsoluteEdges.halves, ``Cue.AbsoluteEdges.quarter, ``Cue.AbsoluteEdges.increment,
    ``Cue.AbsoluteFinite.four, ``Cue.AbsoluteFinite.halves, ``Cue.AbsoluteFinite.bound,
    ``Cue.AbsoluteFinite.absolute, ``Cue.AbsoluteFinite.limit, ``Cue.AbsoluteFinite.estimate,
    ``Cue.AbsoluteFinite.quarter, ``Cue.AbsoluteFinite.error, ``Cue.AbsoluteFinite.all_three,
    ``Cue.AbsoluteFix.triple, ``Cue.AbsoluteFix.radial, ``Cue.AbsoluteFix.pair,
    ``Cue.AbsoluteFix.exterior, ``Cue.AbsoluteInterval.independent, ``Cue.AbsoluteInterval.characterize,
    ``Cue.AbsoluteInterval.all_three, ``Cue.AbsoluteJoined.summed, ``Cue.AbsoluteJoined.charts,
    ``Cue.AbsoluteLeading.uniform, ``Cue.AbsoluteLeading.limit, ``Cue.AbsoluteLeading.derivatives,
    ``Cue.AbsoluteLocal.all_windows, ``Cue.AbsoluteLocal.patches, ``Cue.AbsoluteLog.four,
    ``Cue.AbsoluteLog.halves, ``Cue.AbsoluteLog.quarter, ``Cue.AbsoluteLog.all_three,
    ``Cue.AbsoluteMeet.remove, ``Cue.AbsoluteNormal.bounded, ``Cue.AbsoluteNormal.equicontinuity,
    ``Cue.AbsolutePhysical.characterize, ``Cue.AbsolutePhysical.integral_formula,
    ``Cue.AbsolutePhysical.continuation, ``Cue.AbsoluteTransitions.four,
    ``Cue.AbsoluteTransitions.halves, ``Cue.AbsoluteTransitions.increments,
    ``Cue.AbsoluteTransitions.quarter, ``Cue.BasisLead.factor, ``Cue.BasisLead.both,
    ``Cue.BasisLead.uniform, ``Cue.BasisLead.point_of_c_ne, ``Cue.BasisLead.point, ``Cue.BasisLead.left,
    ``Cue.BasisLift.lift, ``Cue.BasisModes.fundamental_of_nonresonant, ``Cue.BasisModes.fundamental,
    ``Cue.BasisMoment.expansion, ``Cue.BasisMoment.identified, ``Cue.BasisMoment.both,
    ``Cue.BasisMoment.ratios, ``Cue.BasisPhysical.classical, ``Cue.CompleteAbsolute.outside,
    ``Cue.CompleteAbsolute.inside, ``Cue.CompleteAbsolute.all_three, ``Cue.CompleteAbsolute.physical,
    ``Cue.CompleteAbsolute.residues, ``Cue.CompleteAbsolute.integrals, ``Cue.CompleteAbsolute.five,
    ``Cue.CompleteAbsolute.samples, ``Cue.CompleteRatios.triple, ``Cue.CompleteRatios.coefficient,
    ``Cue.CompleteRatios.leading, ``Cue.CompleteRatios.three, ``Cue.CompleteRatios.narrow,
    ``Cue.CompleteRatios.integrals, ``Cue.CompleteRatios.cancellation, ``Cue.CompleteRatios.ordinary,
    ``Cue.CompleteRatios.quotients, ``Cue.CompleteRatios.expansions, ``Cue.CrossCenter.natural,
    ``Cue.CrossCenter.formula, ``Cue.CrossCenter.center, ``Cue.CrossCenter.off,
    ``Cue.CrossCompare.ordinary, ``Cue.CrossCompare.clears, ``Cue.CrossCot.remove,
    ``Cue.CrossDen.regular, ``Cue.CrossHalf.equation, ``Cue.CrossHalf.vanish, ``Cue.CrossHalf.N_zero,
    ``Cue.CrossHalf.regular, ``Cue.CrossMoving.remove, ``Cue.CrossNatPole.regular,
    ``Cue.CrossNatPole.nat, ``Cue.CrossNatural.no_pole, ``Cue.CrossPair.analytic_nat,
    ``Cue.CrossPair.vanish_nat, ``Cue.CrossPair.fill_at, ``Cue.CrossPair.regular, ``Cue.CrossPair.zero,
    ``Cue.CrossPair.defect_zero, ``Cue.CrossRadial.regular, ``Cue.CrossRadial.defect_zero,
    ``Cue.CrossRows.regular, ``Cue.CrossStrip.zero, ``Cue.CrossStrip.regular, ``Cue.CrossSum.zero,
    ``Cue.CrossSum.regular, ``Cue.CrossSum.estimate, ``Cue.CrossSum.extends_zero, ``Cue.CrossThird.third,
    ``Cue.CrossZero.no_pole, ``Cue.DescentData.valid, ``Cue.DescentData.denominator,
    ``Cue.DescentData.bezout, ``Cue.DescentData.cols, ``Cue.DescentData.at_five,
    ``Cue.EdgeCharts.identify, ``Cue.EdgeData.coeff, ``Cue.EdgeMellin.meromorphic,
    ``Cue.EdgeMellin.candidate, ``Cue.EdgeMellin.analytic, ``Cue.EdgeMellin.continuation,
    ``Cue.EdgeOrder.order, ``Cue.EdgeOrder.six, ``Cue.EdgeProjection.coefficients,
    ``Cue.EdgeProjection.ratios, ``Cue.EdgeRatios.comparison, ``Cue.EdgeRatios.scaled_ratios,
    ``Cue.EdgeRatios.ratios_germ, ``Cue.EdgeRec.recurrence, ``Cue.EdgeRec.meromorphic,
    ``Cue.EdgeRec.pole, ``Cue.EdgeResidue.actual, ``Cue.EdgeResidue.formula, ``Cue.EdgeResidue.amp_eq,
    ``Cue.EdgeResidue.residue, ``Cue.EdgeResidue.varies, ``Cue.EdgeResonance.meromorphic,
    ``Cue.EdgeResonance.ratio_meromorphic, ``Cue.EdgeResonance.first_ne, ``Cue.EdgeResonance.ratios,
    ``Cue.EdgeSeries.formula, ``Cue.EdgeSeries.amp_eq, ``Cue.EdgeSeries.residue, ``Cue.EdgeSeries.varies,
    ``Cue.EdgeSeries.leading, ``Cue.EdgeSimple.simple, ``Cue.EdgeSimple.ordinary,
    ``Cue.EdgeSimple.all_shifts, ``Cue.EdgeTranspose.op, ``Cue.EdgeWeak.cut_zero, ``Cue.EdgeWeak.weak,
    ``Cue.ExteriorAtlas.cross, ``Cue.ExteriorAtlas.initial, ``Cue.ExteriorAtlas.germ,
    ``Cue.ExteriorAtlas.meromorphic, ``Cue.ExteriorAtlas.cleared, ``Cue.ExteriorAverage.high,
    ``Cue.ExteriorAverage.value, ``Cue.ExteriorCertificate.separated, ``Cue.ExteriorCertificate.formulas,
    ``Cue.ExteriorCertificate.branch, ``Cue.ExteriorCertificate.transform,
    ``Cue.ExteriorCertificate.all_three, ``Cue.ExteriorCertificate.unit_interval,
    ``Cue.ExteriorClearing.special, ``Cue.ExteriorClearing.cleared, ``Cue.ExteriorContinuation.shifted,
    ``Cue.ExteriorFinal.unique, ``Cue.ExteriorFinal.mellin, ``Cue.ExteriorFinal.expansion,
    ``Cue.ExteriorFinal.absolute, ``Cue.ExteriorGerm.realize, ``Cue.ExteriorIdentification.comparison,
    ``Cue.ExteriorIdentification.identified, ``Cue.ExteriorIdentification.coefficient_eq,
    ``Cue.ExteriorLimits.at_depth, ``Cue.ExteriorMaximum.reduce, ``Cue.ExteriorMaximum.order,
    ``Cue.ExteriorMeeting.small, ``Cue.ExteriorMeeting.centered, ``Cue.ExteriorMeeting.estimate,
    ``Cue.ExteriorMeeting.actual, ``Cue.ExteriorMerged.error, ``Cue.ExteriorMerged.agreement,
    ``Cue.ExteriorMerged.germ, ``Cue.ExteriorMerged.residues, ``Cue.ExteriorPoles.local_form,
    ``Cue.ExteriorPoles.principal, ``Cue.ExteriorPoles.removable, ``Cue.ExteriorPoles.all,
    ``Cue.ExteriorPoles.first, ``Cue.ExteriorRaw.initial, ``Cue.ExteriorRaw.meromorphic,
    ``Cue.ExteriorRaw.agreement, ``Cue.ExteriorRaw.continuation, ``Cue.ExteriorSeparate.residue,
    ``Cue.ExteriorSeparate.interval, ``Cue.ExteriorSeparate.regular, ``Cue.ExteriorSeparate.physical,
    ``Cue.ExteriorSeries.coordinates, ``Cue.ExteriorSeries.formula, ``Cue.ExteriorStatic.high,
    ``Cue.ExteriorStatic.agree, ``Cue.ExteriorStatic.zeros, ``Cue.ExteriorTaylor.high,
    ``Cue.ExteriorTaylor.germ, ``Cue.ExteriorTaylor.cancel, ``Cue.ExteriorTransfer.finite,
    ``Cue.ExteriorTransfer.cleared, ``Cue.ExteriorTransfer.integrals, ``Cue.ExteriorTransfer.answer_eq,
    ``Cue.Certificates.inputs, ``Cue.Certificates.shift_up, ``Cue.Certificates.flat56,
    ``Cue.SharpData.valid, ``Cue.FirstNonzero.normalization, ``Cue.FirstNonzero.normalized,
    ``Cue.FirstNonzero.exists_ne, ``Cue.FirstNonzero.germ, ``Cue.FirstTransfer.finite,
    ``Cue.FirstTransfer.at_five, ``Cue.FirstTransfer.at_pole, ``Cue.JetFinal.modes_of_nonresonant,
    ``Cue.JetFinal.modes, ``Cue.JetPoly.adjusted, ``Cue.JetPoly.regular,
    ``Cue.JetPoly.normal_of_nonresonant, ``Cue.JetPoly.normal, ``Cue.LastCenter.center,
    ``Cue.LastCross.remove, ``Cue.LastDisk.disk, ``Cue.LastDisk.at_root, ``Cue.LastQuarter.secondary,
    ``Cue.LastQuarter.quarter, ``Cue.LastQuarter.first, ``Cue.LastQuarter.second,
    ``Cue.LastStrip.analytic, ``Cue.LastStrip.half, ``Cue.LastStrip.regular, ``Cue.LastZero.outside,
    ``Cue.LastZero.zero, ``Cue.LastZeroBound.compare, ``Cue.LastZeroLimit.estimate,
    ``Cue.LastZeroLimit.sum, ``Cue.LimitDouble.factor, ``Cue.LimitDouble.bound, ``Cue.LimitGrowth.bound,
    ``Cue.LimitJoint.joint, ``Cue.LimitJoint.num_w, ``Cue.LimitJoint.num_k,
    ``Cue.LimitOther.radial_growth, ``Cue.LimitOther.radial, ``Cue.LimitOther.triple_growth,
    ``Cue.LimitOther.triple, ``Cue.LimitPair.clears, ``Cue.LimitPair.bounded, ``Cue.LimitPair.initial,
    ``Cue.LimitPair.pair, ``Cue.LimitPeriodic.analytic_error, ``Cue.LimitPeriodic.normalize,
    ``Cue.LimitPeriodic.vanish, ``Cue.LimitPole.finite, ``Cue.LimitPole.zero, ``Cue.LimitPole.quotient,
    ``Cue.LimitPole.extends_left, ``Cue.LimitStrip.recurs, ``Cue.LimitStrip.propagate,
    ``Cue.LimitStrip.clear, ``Cue.LimitStrip.pair, ``Cue.LimitStrip.radial, ``Cue.LimitWall.exterior,
    ``Cue.MellinWall.extension, ``Cue.MellinWall.full, ``Cue.MellinWall.analytic,
    ``Cue.MellinWall.unique, ``Cue.MellinWall.joint_real, ``Cue.MellinWall.joint,
    ``Cue.MellinWall.sector_integral, ``Cue.MellinWall.decomposition, ``Cue.NoZeroClear.equation,
    ``Cue.NoZeroClear.propagate, ``Cue.NoZeroClear.clear, ``Cue.NoZeroFinal.at_domain,
    ``Cue.NoZeroFinal.step, ``Cue.NoZeroFinal.growth, ``Cue.NoZeroFinal.constant,
    ``Cue.NoZeroFinal.nonzero, ``Cue.NoZeroOrd.simple, ``Cue.NoZeroOrd.remove, ``Cue.NoZeroPole.pair,
    ``Cue.NoZeroPole.half, ``Cue.NoZeroPole.radial, ``Cue.NoZeroStart.pair, ``Cue.NoZeroStart.radial,
    ``Cue.NoZeroStrip.clears, ``Cue.NoZeroTriple.regular, ``Cue.OrdGlue.classical, ``Cue.OrdGlue.same,
    ``Cue.OrdGlueFull.both, ``Cue.OrdGlueFull.ordinary, ``Cue.OrdGlueIntegrable.lower,
    ``Cue.OrdGlueIntegrable.uniform, ``Cue.OrdGlueIntegrable.point, ``Cue.OrdGlueValue.regular,
    ``Cue.OrdGlueValue.formula, ``Cue.OrdPoint.jets, ``Cue.OrdPoint.inside, ``Cue.OrdPoint.physical,
    ``Cue.PositiveGerm.transfer, ``Cue.PositiveGerm.exists_ne, ``Cue.PositiveGerm.germ,
    ``Cue.PositivePole.nonzero, ``Cue.PositivePole.pair, ``Cue.PositivePole.radial,
    ``Cue.PositiveStrip.shift, ``Cue.PrincipalCharts.part, ``Cue.PrincipalCharts.regularized,
    ``Cue.PrincipalCharts.iff_cancel, ``Cue.PrincipalCharts.every, ``Cue.PrincipalCharts.independent,
    ``Cue.PrincipalFinal.evaluate, ``Cue.PrincipalFinal.cancel, ``Cue.PrincipalFinal.quotient,
    ``Cue.PrincipalFinal.connection, ``Cue.PrincipalRatios.cancel_iff,
    ``Cue.PrincipalRatios.integral_iff, ``Cue.PrincipalRatios.criterion, ``Cue.PrincipalRatios.from_five,
    ``Cue.PrincipalRatios.germs, ``Cue.SeriesFactor.formula, ``Cue.SeriesLadder.common,
    ``Cue.SeriesLadder.cancel, ``Cue.SeriesLadder.criterion, ``Cue.SeriesMatch.seed,
    ``Cue.SeriesMatch.vanishes, ``Cue.SeriesMatch.signed, ``Cue.SeriesMatch.matching,
    ``Cue.SeriesMatchAll.residue, ``Cue.SeriesMatchAll.jets, ``Cue.SeriesPhysical.ordinary,
    ``Cue.SeriesSamples.eq, ``Cue.SeriesSamples.every, ``Cue.SeriesSamples.iff_samples,
    ``Cue.SeriesSeed.seed, ``Cue.SeriesSolution.both_of_nonresonant, ``Cue.SeriesSolution.both,
    ``Cue.SeriesSolution.exists_mode, ``Cue.SeriesTranslate.value, ``Cue.ShiftIdentity.beta_ne,
    ``Cue.ShiftIdentity.den_eq, ``Cue.ShiftIdentity.eliminate, ``Cue.ShiftIdentity.combined,
    ``Cue.ShiftIdentity.descent, ``Cue.ShiftIdentity.recurrence, ``Cue.StepAlgebra.eliminate,
    ``Cue.StepAlgebra.transfer, ``Cue.StepExpansion.expansion, ``Cue.StepFinal.upward,
    ``Cue.StepFinal.recurrence, ``Cue.StepFourth.vanish, ``Cue.StepMode.realize, ``Cue.StepMode.residue,
    ``Cue.StepPoly.specialize, ``Cue.StepPoly.regular, ``Cue.StepPoly.denominator,
    ``Cue.StepPoly.at_zero, ``Cue.StepProjection.right, ``Cue.StepProjection.classical_shift,
    ``Cue.StepRaw.original, ``Cue.StepRows.eval_mul, ``Cue.StepRows.matching, ``Cue.StepSymbol.triple,
    ``Cue.StepSymbol.radial, ``Cue.StepSymbol.pair, ``Cue.StepSystem.scaled, ``Cue.StepSystem.main,
    ``Cue.StepSystem.lower, ``Cue.StepTable.vanish, ``Cue.StepUniform.exists_uniform,
    ``Cue.UnitConnection.nonzero, ``Cue.UnitConnection.quotient, ``Cue.UnitConnection.eq45,
    ``Cue.UnitConnection.integrals, ``Cue.UnitConnection.germs, ``Cue.UnitConnection.all_poles,
    ``Cue.VerticalGrowth.amplitude, ``Cue.VerticalTransport.radial_zero,
    ``Cue.VerticalTransport.triple_zero, ``Cue.VerticalTransport.triple_half,
    ``Cue.VerticalTransport.triple_quarter]

private def auditComputedClaims2 : Array Lean.Name := #[
    ``Cue.VerticalTransport.triple_three_quarters, ``Cue.VerticalTransportStep.step,
    ``Cue.VerticalTransportStep.plain, ``Cue.VerticalTransportStep.double,
    ``Cue.VerticalTransportStep.simple, ``Cue.VerticalTransportStep.pole,
    ``Cue.VerticalTransportStrip.agree, ``Cue.VerticalTransportStrip.recurrence, ``Cue.WallAbel.lower,
    ``Cue.WallAbel.bound, ``Cue.WallAverage.measurable_gap, ``Cue.WallAverage.gap_bound,
    ``Cue.WallAverage.mean_gap, ``Cue.WallAverage.outer_bound, ``Cue.WallAverage.weighted,
    ``Cue.WallAverage.interior, ``Cue.WallBoundary.integrable, ``Cue.WallBoundary.analytic,
    ``Cue.WallBoundary.exterior, ``Cue.WallBoundary.positive, ``Cue.WallBoundary.value,
    ``Cue.WallBoundary.residue, ``Cue.WallBoundary.abel, ``Cue.WallDerivative.domination,
    ``Cue.WallDerivative.integrable, ``Cue.WallDerivative.derivative, ``Cue.WallDerivative.expansion,
    ``Cue.WallDerivative.analytic, ``Cue.WallDifference.value, ``Cue.WallDifference.regular,
    ``Cue.WallDifference.extension, ``Cue.WallDifference.small, ``Cue.WallInside.absolute,
    ``Cue.WallMaps.chart_mellin, ``Cue.WallMaps.agreement, ``Cue.WallMaps.patch, ``Cue.WallMaps.residues,
    ``Cue.WallMaps.meromorphic, ``Cue.WallRate.majorant, ``Cue.WallRate.integrable,
    ``Cue.WallRate.holder, ``Cue.WallRate.rate, ``Cue.WallSharp.majorant, ``Cue.WallSharp.holder,
    ``Cue.WallSharp.rate, ``Cue.WallZero.division, ``Cue.WallZero.residue, ``Cue.WallZero.limit]

open Lean in
run_cmd do
  let pureClaims := auditPureClaims1 ++ auditPureClaims2 ++ auditPureClaims3 ++ auditPureClaims4 ++ auditPureClaims5 ++ auditPureClaims6 ++ auditPureClaims7 ++ auditPureClaims8
  let computedClaims := auditComputedClaims1 ++ auditComputedClaims2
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

#print Cue.Results.RegularCase
#check Cue.Results.eq32
#check Cue.Results.exterior
#check Cue.Lebesgue.weak_ds
#check Cue.Results.continue_pairing
#check Cue.Continuation.eq32
#check Cue.Continuation.leading
#check Cue.Frobenius.Expansion.residues
#check Cue.Connection.Profiles.ratios
#print Cue.Strip.LocalFormula
#check Cue.Strip.connection
#check Cue.Models.ratios
#check Cue.Models.continuation
#check Cue.Models.pair_exterior
#check Cue.Lowering.shift
#check Cue.ShiftIdentity.recurrence
#print Cue.Continuation.Extends
#check Cue.Bernstein.weyl
#check Cue.LogPeriod.weyl
#check Cue.LogPeriod.leading
#check Cue.Bernstein.product
#check Cue.Bernstein.pole
#check Cue.Bernstein.leading
#check Cue.Distribution.clearing
#check Cue.Distribution.uniform
#check Cue.Distribution.linear
#check Cue.HalfLine.continuation
#check Cue.HalfLine.numerator_eq
#check Cue.PairChart.chart
#check Cue.PairScaled.density_formula
#check Cue.TripleCone.physical
#check Cue.ConeInner.minus
#check Cue.ConeMajorant.inner_limit
#check Cue.ConeAmplitude.uniform_l1
#check Cue.ConeAmplitude.integrated
#check Cue.ConeAmplitude.weighted_limit
#check Cue.OuterAsymptotic.analytic_asymptotic
#check Cue.OuterRemainder.integrated
#check Cue.ConeOuter.valid_box
#check Cue.ConeOuter.raw_eq
#check Cue.ConeOuter.expansion
#check Cue.ConeOuter.integrated
#check Cue.SharpData.identity
#check Cue.SharpShift.sharp
#check Cue.SharpRec.recurrence
#check Cue.SharpPoles.four
#print Cue.SharpPoles.Candidate
#check Cue.Bernstein.grid
#check Cue.Bernstein.rational
#check Cue.Bernstein.order_le_four
#check Cue.LogPeriod.order_le_four
#check Cue.Landau.mellin
#check Cue.WeylBox.absolute
#check Cue.WeylBox.agreement
#print Cue.WeylAE.Good
#check Cue.WeylAE.almost
#check Cue.WeylStrip.physical
#check Cue.WeylStrip.analytic_ds
#check Cue.WeylStrip.agreement
#check Cue.WeylStrip.eq32
#check Cue.InnerExpansion.face
#check Cue.InnerUniform.absolute
#check Cue.InnerCutoff.expansion
#check Cue.InnerAnalytic.analytic_coeff
#check Cue.InnerCorner.integrate
#check Cue.InnerPartition.matching
#check Cue.InnerTail.arbitrary_target
#check Cue.PairNextPhysical.physical
#check Cue.PairNextAnalytic.entire
#check Cue.PairNextK.analytic
#print Cue.ResiduePhysical.Charts
#print Cue.ResidueTerms.Subtractions
#check Cue.ResidueOuter.choose
#check Cue.ResidueDirect.direct_ratios
#check Cue.ResidueDirect.global_ratios
#check Cue.ResidueSequence.ratios_germ
#check Cue.WeylCutoff.right
#check Cue.WeylCutoff.values
#print Cue.WeylCutoff.Patch
#check Cue.WeylCutoff.residues
#check Cue.WeylCutoff.ratios
#check Cue.WallCut.roots
#check Cue.WallResidual.valid
#check Cue.WallCayley.triple_change
#check Cue.WallPair.pair_change
#check Cue.WallMaps.physical_identity
#check Cue.MellinWall.full
#check Cue.MellinWall.joint
#check Cue.WallMaps.chart_mellin
#check Cue.WallMaps.agreement
#check Cue.WallMaps.meromorphic
#check Cue.IContGlobal.moving
#print Cue.IContResult.Result
#check Cue.IContResult.moving
#check Cue.IContResult.Result.zero
#check Cue.EdgeMellin.meromorphic
#check Cue.EdgeMellin.candidate
#check Cue.EdgeOrder.six
#check Cue.EdgeSimple.all_shifts
#check Cue.EdgeSimple.ordinary
#check Cue.EdgeSeries.residue
#check Cue.EdgeSeries.varies
#check Cue.EdgeResidue.residue
#check Cue.EdgeResidue.varies
#check Cue.FirstAsymptotic.limit
#check Cue.FirstAsymptotic.positive
#check Cue.FirstAbel.exterior
#check Cue.FirstNonzero.normalization
#check Cue.FirstNonzero.exists_ne
#check Cue.FirstNonzero.germ
#check Cue.WallBoundary.integrable
#check Cue.WallBoundary.analytic
#check Cue.WallBoundary.exterior
#check Cue.WallBoundary.residue
#check Cue.WallSharp.rate
#check Cue.WallDerivative.expansion
#check Cue.WallDerivative.analytic
#check Cue.WallAverage.weighted
#check Cue.WallAverage.mean_gap
#check Cue.WallAverage.interior
#print Cue.EdgeCharts.Test
#print Cue.EdgeCharts.AtFaces
#print Cue.EdgeRatios.Samples
#check Cue.EdgeRatios.scaled_ratios
#check Cue.EdgeRatios.ratios_germ
#check Cue.EdgeResonance.first_ne
#check Cue.EdgeResonance.ratios
#print Cue.EdgeProjection.Approx
#check Cue.EdgeProjection.coefficients
#check Cue.EdgeProjection.ratios
#check Cue.OrdGlueIntegrable.uniform
#check Cue.OrdPoint.jets
#check Cue.OrdPoint.physical
#check Cue.JetFinal.modes
#check Cue.SeriesSolution.both
#check Cue.BasisRoots.det_ne
#check Cue.BasisSpan.span
#check Cue.BasisMoment.expansion
#check Cue.BasisMoment.both
#print Cue.OrdGlueValue.combine
#print Cue.OrdGlueValue.factor
#check Cue.OrdGlueFull.both
#check Cue.OrdGlueFull.ordinary
#check Cue.SeriesLadder.common
#check Cue.SeriesLadder.cancel
#check Cue.SeriesLower.pair
#check Cue.OrdGrowth.lower
#check Cue.PositiveGerm.germ
#print Cue.PrincipalPart.Regular
#print Cue.PrincipalCharts.defect
#check Cue.PrincipalCharts.regularized
#check Cue.PrincipalCharts.independent
#check Cue.PrincipalPair.cancelled
#check Cue.JetInnerSecond.bound
#check Cue.JetInnerTriple.radial
#check Cue.PrincipalLocal.radial
#check Cue.PrincipalLocal.triple_frozen
#check Cue.SeriesSamples.OnStrip.iff_seq
#print Cue.SeriesSamples.Five
#check Cue.SeriesSamples.iff_samples
#print Cue.SeriesSamples.N
#check Cue.SeriesSamples.integral
#print Cue.PrincipalRatios.Three
#print Cue.PrincipalRatios.ratio
#check Cue.PrincipalRatios.criterion
#check Cue.PrincipalRatios.germs
#print Cue.PrincipalFinal.density
#check Cue.PrincipalFinal.evaluate
#check Cue.PrincipalFinal.cancel
#check Cue.PrincipalFinal.quotient
#check Cue.PrincipalFinal.connection
#check Cue.StepFinal.recurrence
#check Cue.StepFourth.vanish
#check Cue.VerticalGamma.normalizer
#check Cue.VerticalExp.constant
#check Cue.LimitStrip.radial
#check Cue.LastZero.zero
#check Cue.CompleteRatios.three
#check Cue.CompleteRatios.narrow
#check Cue.CompleteRatios.integrals
#check Cue.CompleteRatios.cancellation
#print Cue.StepExpansion.Statement
#print Cue.StepExpansion.inside
#print Cue.StepExpansion.outside
#check Cue.CompleteRatios.expansions
#check Cue.UnitConnection.nonzero
#check Cue.UnitConnection.eq45
#check Cue.UnitConnection.integrals
#check Cue.UnitConnection.germs
#check Cue.UnitConnection.all_poles
#check Cue.NoZeroFinal.constant
#check Cue.AbsoluteMix.value
#check Cue.AbsoluteAnchor.value
#check Cue.AbsoluteAnchor.numerator
#print Cue.AbsoluteForm.P
#print Cue.AbsoluteForm.Q
#print Cue.AbsoluteForm.B
#check Cue.AbsoluteBridge.cleared
#check Cue.AbsoluteCollision.four₄
#check Cue.AbsoluteCollision.four₃
#check Cue.AbsoluteCollision.half₃
#check Cue.AbsoluteCollision.half₂
#check Cue.AbsoluteFix.exterior
#print Cue.Mellin.firstExterior
#print Cue.AbsoluteSecond.secondExterior
#print Cue.CompleteAbsolute.thirdExterior
#print Cue.CompleteAbsolute.exterior
#check Cue.CompleteAbsolute.all_three
#check Cue.CompleteAbsolute.physical
#check Cue.CompleteAbsolute.integrals
#check Cue.CompleteAbsolute.five
#check Cue.CompleteAbsolute.samples
#check Cue.AbsoluteCharts.regular
#check Cue.AbsoluteLocal.all_windows
#check Cue.AbsoluteJoined.summed
#check Cue.AbsoluteJoined.charts
#check Cue.BasisModes.fundamental_of_nonresonant
#check Cue.FirstJoint.weighted
#check Cue.ExteriorTransfer.finite
#check Cue.ExteriorTransfer.cleared
#print Cue.ExteriorStrip.lower
#print Cue.ExteriorStrip.upper
#print Cue.ExteriorStrip.bound
#check Cue.ExteriorTransfer.integrals
#check Cue.ExteriorFinal.mellin
#check Cue.ExteriorFinal.unique
#print Cue.ExteriorSeries.combine
#print Cue.ExteriorSeries.weight
#print Cue.ExteriorFinal.Statement
#check Cue.ExteriorFinal.absolute
#print Cue.AbsolutePhysical.IsCoefficient
#check Cue.AbsolutePhysical.unique
#check Cue.AbsolutePhysical.characterize
#check Cue.AbsolutePhysical.integral_formula
#check Cue.ExteriorContinuation.meromorphic
#print Cue.ExteriorReciprocal.atom
#print Cue.ExteriorReciprocal.zeroTerm
#print Cue.ExteriorOrders.top
#print Cue.ExteriorOrders.bottom
#print Cue.ExteriorOrders.term
#check Cue.ExteriorLimits.order
#check Cue.ExteriorLimits.limit
#check Cue.ExteriorLimits.removable
#check Cue.ExteriorLimits.at_depth
#check Cue.ExteriorSimple.pole_iff
#check Cue.ExteriorRemovable.limit
#check Cue.ExteriorCancellation.four
#check Cue.ExteriorCancellation.halves
#check Cue.ExteriorCancellation.cancel
#check Cue.AbsolutePhysical.continuation
#print Cue.AbsoluteConnection.coefficient
#print Cue.AbsoluteConnection.combine
#check Cue.AbsoluteConnection.coefficients
#check Cue.AbsoluteConnection.both
#print Cue.AbsoluteDominant.region
#print Cue.AbsoluteDominant.scaled
#print Cue.AbsoluteLeading.domain
#check Cue.AbsoluteLeading.limit
#check Cue.AbsoluteLeading.uniform
#check Cue.AbsoluteLeading.derivatives
#check Cue.AbsoluteJensen.transfer
#check Cue.AbsoluteQuarter.residue
#print Cue.AbsoluteLog.AtConstant
#print Cue.AbsoluteLog.Expansion
#check Cue.AbsoluteLog.all_three
#check Cue.AbsoluteLog.leading
#print Cue.AbsoluteDouble.transform
#print Cue.AbsoluteDouble.AtConstant
#print Cue.AbsoluteDouble.Statement
#check Cue.AbsoluteDouble.all_three
#check Cue.AbsoluteLaurent.four
#check Cue.AbsoluteLaurent.halves
#print Cue.AbsoluteFinite.L₄
#print Cue.AbsoluteFinite.L₃
#print Cue.AbsoluteFinite.sample
#print Cue.AbsoluteFinite.increment
#print Cue.AbsoluteFinite.L₂
#check Cue.AbsoluteFinite.absolute
#check Cue.AbsoluteFinite.error
#check Cue.AbsoluteFinite.all_three
#print Cue.AbsoluteInterval.Raw
#check Cue.AbsoluteInterval.independent
#check Cue.AbsoluteInterval.characterize
#check Cue.AbsoluteInterval.all_three
#print Cue.ExteriorMonic.D
#print Cue.ExteriorCircle.threshold
#print Cue.ExteriorCircle.window
#check Cue.ExteriorEstimate.bounded
#check Cue.ExteriorAverage.analytic
#check Cue.ExteriorAverage.high
#check Cue.ExteriorRaw.continuation
#print Cue.ExteriorSeparate.Isolated
#check Cue.ExteriorSeparate.regular
#check Cue.ExteriorSeparate.dominant
#check Cue.ExteriorSeparate.physical
#print Cue.ExteriorClearing.sufficient
#print Cue.ExteriorClearing.value
#check Cue.ExteriorClearing.cleared
#print Cue.ExteriorSpectrum.mult
#print Cue.ExteriorPoles.U
#check Cue.ExteriorPoles.first
#check Cue.ExteriorPoles.principal
#check Cue.ExteriorPoles.removable
#check Cue.ExteriorStatic.zeros
#check Cue.ExteriorMaximum.order
#check Cue.ExteriorMeeting.actual
#check Cue.ExteriorMerged.residues
#print Cue.ExteriorCertificate.Branch
#print Cue.ExteriorCertificate.Transform
#check Cue.ExteriorCertificate.formulas
#check Cue.ExteriorCertificate.all_three
#check Cue.ExteriorCertificate.unit_interval
#print axioms Cue.ExteriorCertificate.unit_interval
#print axioms Cue.ExteriorCertificate.formulas
#print axioms Cue.CompleteAbsolute.five
#print axioms Cue.AbsoluteFinite.all_three

-- Theorem 3.1. The definitions display the precise hypotheses and conclusions.
#print Cue.UnitaryPolynomial.Λ
#print Cue.UnitaryBase.μ
#print Cue.MatrixWeyl.moment
#print Cue.MatrixWeyl.Converges
#check Cue.MatrixWeyl.norm_power
#check Cue.MatrixWeyl.law
#check Cue.MatrixWeyl.integration
#check Cue.MatrixWeyl.convergence
#check Cue.MatrixWeyl.identity
#check Cue.AngleZero.angular
#check Cue.HaarZeros.convention
#print Cue.DistributionAxis.axis
#print Cue.DistributionTests.realTests
#print Cue.DistributionDisk.Disk
#print Cue.DistributionOrder.Chart
#print Cue.DistributionOrder.Minimal
#print Cue.DistributionUnique.HolomorphicAt
#print Cue.DistributionUnique.Weak
#print Cue.DistributionGerm.Laurent
#print Cue.DistributionEquation.Solves
#print Cue.Lebesgue.transpose
#print Cue.InversionDual.SolvesU
#print Cue.InversionDual.transpose
#print Cue.InversionMeasure.F
#check Cue.DistributionStrong.strong
#check Cue.DistributionPoles.exactOrder
#check Cue.DistributionUnique.unique
#check Cue.InversionDual.equivalence
#check Cue.DistributionBoth.global
#print Cue.EulerReal.theta
#print Cue.EulerReal.L
#print Cue.HaarClassical.Equations
#print Cue.AnglePhysical.inside
#print Cue.AnglePoles.Nonpole
#check Cue.HaarClassical.interior
#check Cue.HaarClassical.walls
#check Cue.HaarClassical.exterior
#check Cue.AngleRegional.analytic
#check Cue.AnglePoles.scale_factor
#check Cue.AnglePoles.remove_one
#check Cue.AngleRegional.Local.simple
#print Cue.JetDivision.Jets
#print Cue.InteriorCertificate.Expansion
#check Cue.InteriorRestriction.comparison
#check Cue.InteriorSpecialize.equation
#check Cue.ExteriorDensity.leading
#print Cue.OriginEuler.theta
#print Cue.OriginEuler.L
#check Cue.OriginGerm.zero
#check Cue.HaarClassical.germ
#print Cue.Theorem31.PhysicalAt
#print Cue.Theorem31.Unique
#print Cue.Theorem31.PrincipalAt
#print Cue.Theorem31.Interior
#print Cue.Theorem31.Origin
#print Cue.Theorem31.Statement
#check Cue.Theorem31.complete
#print axioms Cue.MatrixWeyl.law
#print axioms Cue.HaarZeros.derivative
#print axioms Cue.AngleRegional.smooth
#print axioms Cue.HaarClassical.interior
#print axioms Cue.HaarClassical.germ
#print axioms Cue.DistributionBoth.global
#print axioms Cue.Theorem31.complete

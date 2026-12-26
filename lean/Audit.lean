import Hessian
import Lean.Util.CollectAxioms

/-!
Audit the compiled declarations in every local module, including dependencies
of the proofs. Explicit hypotheses remain part of the theorem types.
-/
open Lean
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut count : Nat := 0
  for (modName, contents) in env.header.moduleNames.zip env.header.moduleData do
    if !(`Hessian).isPrefixOf modName || modName == `Hessian then continue
    count := count + 1
    let mut thms : Nat := 0
    for c in contents.constants do
      if c.isUnsafe then throwError "unsafe declaration {c.name}"
      if let .axiomInfo _ := c then throwError "local axiom {c.name}"
      if !c.isTheorem then continue
      for a in ← collectAxioms c.name do
        if !allowed.contains a then throwError "unexpected axiom {a} in {c.name}"
      thms := thms + 1
    checked := checked + thms
    logInfo m!"{modName}   {thms} checked theorem declarations"
  if checked == 0 then throwError "No local proofs found"
  logInfo m!"Audited {checked} theorem declarations including auxiliaries across {count} modules."
  logInfo "Only propext, Classical.choice and Quot.sound are allowed."

#print axioms Hessian.Sigma.cubic
#print axioms Hessian.RigidityInputs.proportional
#print axioms Hessian.maximum
#print axioms Hessian.dirichlet_uniqueness
#print axioms Hessian.existence_unique
#print axioms Hessian.stability_of_majorants
#print axioms Hessian.truncation_iff
#print axioms Hessian.unique_truncated
#check Hessian.Sigma.cubic
#check Hessian.dirichlet_uniqueness
#check Hessian.unique_truncated
#print axioms Hessian.Sigma.positive
#print axioms Hessian.Sigma.trace
#print axioms Hessian.Sigma.first
#print axioms Hessian.Error.spectral_compact
#print axioms Hessian.Chain.hessian_G
#print axioms Hessian.scaledCap_limit
#print axioms Hessian.boundary_of_scaledCap

-- Added for the revised Sections 3 and 5.
#print axioms Hessian.Oscillation.pole_means
#print axioms Hessian.Oscillation.scales
#print axioms Hessian.Oscillation.limit_normalization
#print axioms Hessian.Tangent.ae_good
#print axioms Hessian.Tangent.ae_transfer_family
#print axioms Hessian.Tangent.nonzero_pair
#print axioms Hessian.Tangent.identifies_max
#print axioms Hessian.MultiplierTangents.sharp
#print axioms Hessian.Phi.positive_multiple
#print axioms Hessian.maximum_multipliers
#print axioms Hessian.poleConstruction_of_multipliers
#print axioms Hessian.Growth.Cut.parts
#print axioms Hessian.Growth.matrix_growth_local
#print axioms Hessian.Divergence.polarized_of_fields
#print axioms Hessian.Divergence.divergence_compact
#print axioms Hessian.Step.normalized
#print axioms Hessian.Step.Data.products
#print axioms Hessian.Step.Data.lower_decay
#print axioms Hessian.Step.Data.proportional
#print axioms Hessian.Step.representatives
#check Hessian.MultiplierTangents.sharp
#check Hessian.maximum_multipliers
#check Hessian.Growth.matrix_growth_local
#check Hessian.Step.Data.lower_decay
#check Hessian.Step.Data.proportional

-- Connected conditional proofs on the original domain.
#print axioms Hessian.Locality.branch
#print axioms Hessian.Locality.calculus
#print axioms Hessian.Locality.branch_entire
#print axioms Hessian.Locality.EntireInputs.toEntire
#print axioms Hessian.Locality.EntireInputs.pointwise
#print axioms Hessian.Rescaling.LocalL1.mixed
#print axioms Hessian.Compose.exists_graph
#print axioms Hessian.Liouville.Theory.replacement
#print axioms Hessian.Liouville.Theory.on_unit
#print axioms Hessian.Liouville.Euclidean.BallInputs.liouville
#print axioms Hessian.ClassicalBounds.Pair.bounds
#print axioms Hessian.ClassicalBounds.MeasureLaw.upper
#print axioms Hessian.ClassicalBounds.Pair.proportional
#print axioms Hessian.Zoom.extract
#print axioms Hessian.Zoom.Profile.tangent
#print axioms Hessian.Zoom.Profile.mix_limit
#print axioms Hessian.Zoom.pole_data
#print axioms Hessian.Zoom.sharp
#print axioms Hessian.Zoom.on_poles
#print axioms Hessian.Zoom.local_maximum
#print axioms Hessian.Conditional.rigidity
#print axioms Hessian.Conditional.maximum
#print axioms Hessian.Domain.Inputs.proportional
#print axioms Hessian.Extension.pole
#print axioms Hessian.Restriction.admissible
#print axioms Hessian.Transport.density_map
#print axioms Hessian.Domain.mix_graph
#print axioms Hessian.Domain.patch
#print axioms Hessian.Domain.alternatives
#print axioms Hessian.Domain.sharp
#print axioms Hessian.Domain.construct
#print axioms Hessian.Homogeneity.laws
#print axioms Hessian.Quadratic.tests
#print axioms Hessian.BoundaryApprox.pair
#print axioms Hessian.BoundaryMass.of_exhaustion
#print axioms Hessian.Boundary.order
#print axioms Hessian.Boundary.sign
#print axioms Hessian.Manuscript.maximum
#print axioms Hessian.Manuscript.comparison
#print axioms Hessian.Manuscript.dirichlet
#print axioms Hessian.Manuscript.laws
#print axioms Hessian.Manuscript.quantitative
#print axioms Hessian.Manuscript.weak_order
#print axioms Hessian.Manuscript.unique
#print axioms Hessian.Manuscript.existence
#print axioms Hessian.Manuscript.stability
#print axioms Hessian.Manuscript.truncations
#print axioms Hessian.Manuscript.unique_truncated
#print axioms Hessian.Manuscript.capacity_limit
#print axioms Hessian.Manuscript.capacity_converse
#check Hessian.Conditional.rigidity
#check Hessian.Domain.Inputs.proportional
#check Hessian.Domain.sharp
#check Hessian.Domain.construct
#check Hessian.Manuscript.maximum
#check Hessian.Manuscript.comparison
#check Hessian.Manuscript.dirichlet
#check Hessian.Manuscript.unique
#check Hessian.Manuscript.existence
#check Hessian.Manuscript.stability
#check Hessian.Manuscript.truncations
#check Hessian.Manuscript.unique_truncated
#print Hessian.Domain.Inputs
#print Hessian.Domain.Chart
#print Hessian.Domain.Compatible
#print Hessian.Manuscript.LocalLaws
#print Hessian.Boundary.WeightedOrder


-- Current numbering in the paper. Include the stronger individual graph statements.
#print axioms Hessian.Growth.matrix_growth_open
#print axioms Hessian.Growth.matrix_growth_open_real
#print axioms Hessian.Newton.normalization
#print axioms Hessian.Newton.property_i
#print axioms Hessian.Newton.property_ii
#print axioms Hessian.Newton.property_iii
#print axioms Hessian.Newton.property_iv
#print axioms Hessian.Newton.property_iv_at
#print axioms Hessian.Newton.full_S
#print axioms Hessian.Newton.full_symm
#print axioms Hessian.Newton.full_add
#print axioms Hessian.Newton.full_smul
#print axioms Hessian.Newton.full_positive
#print axioms Hessian.Newton.tensor_positive
#print axioms Hessian.Newton.tensor_trace_bound
#print axioms Hessian.Newton.provedLaws
#print axioms Hessian.ConeAddition.mixed
#print axioms Hessian.Stable.nonnegative
#print axioms Hessian.Stable.tube
#print axioms Hessian.RootPath.upper
#print axioms Hessian.SmoothIBP.green
#print axioms Hessian.SmoothIBP.linearization
#print axioms Hessian.SmoothIBP.avg_column
#print axioms Hessian.SmoothIBP.Pair.mass
#print axioms Hessian.SmoothIBP.Pair.weighted
#print axioms Hessian.ConeIntegral.weighted
#print axioms Hessian.KernelIBP.hess_input
#print axioms Hessian.Mollification.cone_reg
#print axioms Hessian.Integration.graphCompactBalance
#print axioms Hessian.Integration.graphCompactWeighted
#print axioms Hessian.Integration.graphBalance
#print axioms Hessian.Integration.graphWeighted
#print axioms Hessian.Integration.balance
#print axioms Hessian.Integration.weighted
#print axioms Hessian.Integration.patchBalance
#print axioms Hessian.Integration.patchWeighted
#print axioms Hessian.Integration.weightedOrder
#print axioms Hessian.Integration.laws
#print axioms Hessian.Verified.inputs
#print axioms Hessian.Verified.maximum
#print axioms Hessian.Verified.comparison
#print axioms Hessian.Verified.dirichlet
#print axioms Hessian.Verified.laws
#print axioms Hessian.Verified.weak_order
#print axioms Hessian.Verified.quantitative
#print axioms Hessian.Verified.unique
#print axioms Hessian.Verified.existence
#print axioms Hessian.Verified.stability
#print axioms Hessian.Verified.truncations
#print axioms Hessian.Verified.unique_truncated
#print axioms Hessian.Verified.capacity_limit
#print axioms Hessian.Verified.capacity_converse
#check Hessian.Growth.matrix_growth_open
#check Hessian.Growth.matrix_growth_open_real
#check Hessian.Newton.normalization
#check Hessian.Newton.property_i
#check Hessian.Newton.property_ii
#check Hessian.Newton.property_iii
#check Hessian.Newton.property_iv_at
#check Hessian.Newton.provedLaws
#check Hessian.Integration.graphBalance
#check Hessian.Integration.graphWeighted
#check Hessian.Integration.patchBalance
#check Hessian.Integration.patchWeighted
#check Hessian.Verified.maximum
#check Hessian.Verified.comparison
#check Hessian.Verified.unique
#check Hessian.Verified.unique_truncated
#print Hessian.ClassicalBounds.Estimates
#print Hessian.HasHessian
#print Hessian.Verified.Background

-- Hessian measures II, the smooth coordinate change and the local graph.
#check TW2.main_reduction
#check TW2.theorem5_1_linear
#check TW2.well_defined
#check TW2.KConvex.le_of_ae
#check Hessian.TW2Bridge.smoothK_iff
#check Hessian.TW2Bridge.representatives
#check Hessian.approximates_diagonal
#check Hessian.HasHessian.localWeak
#check Hessian.TW2.smoothLimit_to_graph
#check Hessian.TW2.graph_iff_goal
#check Hessian.TW2.goal_iff
#check Hessian.Verified.Background.continuity
#check Hessian.Verified.unique_of_submean
#print Hessian.TW2.Approximation
#print Hessian.TW2.SmoothLimit
#print Hessian.TW2Bridge.SubmeanOn
#print axioms TW2.main_reduction
#print axioms TW2.KConvex.le_of_ae
#print axioms Hessian.TW2Bridge.smoothK_iff
#print axioms Hessian.TW2Bridge.representatives
#print axioms Hessian.HasHessian.localWeak
#print axioms Hessian.TW2.goal_iff
#print axioms Hessian.Verified.unique_of_submean

-- Admissible approximation and its applications on interior patches.
#print Hessian.Phi
#print Hessian.Approximates
#print Hessian.Locality.Decreases
#print Hessian.Locality.PatchMeasures
#check Hessian.Approx.test_smooth
#check Hessian.Approx.compare_heat
#check Hessian.Approx.minorant_bound
#check Hessian.Approx.local_integrability
#check Hessian.Approx.heat_gap_bound
#check Hessian.Approx.trace_nonpos
#check Hessian.Approx.cone_of_elliptic
#check Hessian.Approx.gap_cone
#check Hessian.TW2.approximation
#check Hessian.TW2.decreasing_approximation
#check Hessian.TW2.admissible_approximation
#check Hessian.Approx.representatives
#check Hessian.Approx.graph_open_local
#check Hessian.HasHessian.patch_eq
#check Hessian.Locality.background_of_patches
#check Hessian.TW2.goal_iff_smoothLimit
#check Hessian.TW2.graph_of_smoothLimit
#check Hessian.Verified.unique_of_patches
#print axioms Hessian.Approx.test_smooth
#print axioms Hessian.Approx.compare_heat
#print axioms Hessian.Approx.minorant_bound
#print axioms Hessian.Approx.local_integrability
#print axioms Hessian.Approx.heat_gap_bound
#print axioms Hessian.Approx.trace_nonpos
#print axioms Hessian.Approx.cone_of_elliptic
#print axioms Hessian.Approx.gap_cone
#print axioms Hessian.TW2.approximation
#print axioms Hessian.TW2.decreasing_approximation
#print axioms Hessian.TW2.admissible_approximation
#print axioms Hessian.Approx.representatives
#print axioms Hessian.Approx.graph_open_local
#print axioms Hessian.HasHessian.patch_eq
#print axioms Hessian.Locality.background_of_patches
#print axioms Hessian.TW2.goal_iff_smoothLimit
#print axioms Hessian.TW2.graph_of_smoothLimit
#print axioms Hessian.Verified.unique_of_patches

-- Check that the demonstrated inputs occur in the assembled proofs.
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let core := [`Hessian.Domain.construct, `Hessian.Domain.alternatives,
     `Hessian.Transport.density_map, `Hessian.Reg.composite_graph,
     `Hessian.Zoom.extract, `Hessian.Zoom.Profile.tangent, `Hessian.Zoom.Profile.mix_limit,
     `Hessian.Zoom.pole_data, `Hessian.Reg.rigidity, `Hessian.Verified.lemma_3_1,
     `Hessian.ClassicalBounds.Pair.bounds,
     `Hessian.Reg.on_space, `Hessian.Step.Data.proportional,
     `Hessian.Descent.descent, `Hessian.MatrixPart.dTensor_cubic, `Hessian.Growth.matrix_growth,
     `Hessian.Zoom.OnUnit.on_unit, `Hessian.Locality.branch, `Hessian.Locality.branch_entire,
     `Hessian.maximum_of_inputs, `Hessian.PoleData.recover, `Hessian.recover_on_poles,
     `Hessian.Newton.provedLaws, `Hessian.Newton.positive, `Hessian.Newton.mixed_div,
     `Hessian.ConeAddition.mixed, `Hessian.HasHessian.localWeak, `Hessian.approximates_diagonal]
  let boundary := [`Hessian.Boundary.order, `Hessian.Homogeneity.laws, `Hessian.Quadratic.tests,
     `Hessian.BoundaryApprox.pair, `Hessian.BoundaryMass.of_exhaustion,
     `Hessian.Integration.weightedOrder, `Hessian.IntegrationLimit.weighted,
     `Hessian.IntegrationLimit.balance, `Hessian.SmoothIBP.green,
     `Hessian.Mollification.cone_reg, `Hessian.SmoothIBP.linearization]
  let heat := [`Hessian.Approx.test_smooth, `Hessian.Approx.compare_heat,
     `Hessian.Approx.ker_pde, `Hessian.Approx.heat_pde, `Hessian.Approx.heat_gap_bound,
     `Hessian.Approx.local_integrability, `Hessian.Approx.minorant_bound]
  let cone := [`Hessian.Approx.trace_nonpos, `Hessian.Approx.cone_of_elliptic,
     `Hessian.Approx.gap_cone, `Hessian.Approx.heat_smooth_bound]
  let order := `Hessian.Approx.representatives :: heat
  let patches := [`Hessian.Locality.background_of_patches, `Hessian.HasHessian.patch_eq,
     `Hessian.Approx.graph_open_local, `Hessian.TW2.admissible_approximation,
     `Hessian.TW2.decreasing_approximation, `Hessian.Approx.select_decreasing,
     `Hessian.Approx.smooth_phi, `Hessian.Approx.cutoff_above]
  let grad := [`TW2.gradient_inputs, `TW2.powered_sobolev, `TW2.grad_one,
      `TW2.weak_newton_div, `TW2.newton_direction_upper, `TW2.weighted_lower]
  let limit := [`Hessian.euclidean_tests, `TW2.gap_step, `TW2.mixGap_tendsto,
      `TW2.budget_bound, `TW2.smooth_comparison, `TW2.energy_bound, `TW2.gradient_bound]
  let moving := [`Hessian.Locality.weighted_limit, `Hessian.Locality.ordered_diagonal,
      `Hessian.Locality.TW3_upper, `Hessian.Locality.TW3_lower_of_order,
      `TW2.weighted_comparison, `TW2.weighted_lower_pair, `TW2.gap_converges]
  let radial := [`Hessian.Reg.radial_approximation, `Hessian.Reg.mean_mono,
     `Hessian.Reg.mean_lower, `Hessian.Reg.mean_upper, `Hessian.Reg.mean_neg,
     `Hessian.radial_smooth_cone, `Hessian.Approx.global_convolution, `Hessian.Approx.gap_cone,
     `Hessian.TW2.decreasing_approximation]
  let windows := [`Hessian.Reg.zoom_theory, `Hessian.Reg.onBall_scale,
     `Hessian.Reg.window_compact, `Hessian.Reg.window_transfer,
     `Hessian.Reg.window_closure, `Hessian.Reg.window_vague]
  let bernstein := [`Hessian.Gradient.gradient, `Hessian.Gradient.mean_bound,
     `Hessian.Gradient.lower, `Hessian.Gradient.strict, `Hessian.Gradient.differentiate,
     `Hessian.Gradient.tap_max, `Hessian.Gradient.center_bound, `Hessian.Gradient.shifted_estimate]
  let classical := bernstein ++ [`Hessian.Reg.ball_inputs, `Hessian.Reg.ClassicalBall.dirichlet,
     `Hessian.Reg.ball_mollify, `Hessian.Reg.ball_weak, `Hessian.Reg.ball_mass,
     `Hessian.Reg.pair_tail, `Hessian.Reg.pair_mass, `Hessian.Liouville.Theory.replacement]
  let balls := [`Hessian.Reg.Perron.direct, `Hessian.Reg.Perron.cover_control,
     `Hessian.Reg.Perron.projected_contact, `Hessian.Reg.Perron.localize,
     `Hessian.Reg.Perron.projection_scaled, `Hessian.Reg.Perron.majorant,
     `Hessian.Reg.Perron.negative_direction, `Hessian.Reg.Perron.touch_mass,
     `Hessian.Reg.Perron.cover_diff, `Hessian.Reg.Perron.limit_on_ball,
     `Hessian.Reg.Perron.limit_constant, `Hessian.Reg.Perron.vanishing_mass,
     `Hessian.Reg.ball_mollify, `Hessian.Reg.ball_weak]
  let middle := windows ++ balls ++ [`Hessian.Domain.canonical_chart, `Hessian.Reg.window_chart,
     `Hessian.Reg.entire, `Hessian.Reg.strong_zero, `Hessian.Verified.maximum_middle]
  let endpoints := [`Hessian.Verified.maximum_one, `Hessian.LinearMax.join_laplace,
     `Hessian.Verified.maximum_large, `Hessian.Verified.no_poles_large]
  for (top,main,more) in [
      (`Hessian.Reg.Perron.dirichlet, [`Hessian.Reg.Perron.barriers, `Hessian.Reg.Perron.stable,
        `Hessian.Reg.Perron.Bounds.lipschitz, `Hessian.Reg.Perron.paste, `Hessian.Reg.Perron.maximal_super], []),
      (`Hessian.Reg.Perron.classical_iff, [`Hessian.Reg.Perron.dirichlet,
        `Hessian.Reg.Perron.Solution.regular_iff], []),
      (`Hessian.Reg.lemma_4_2_classical, classical, [`Hessian.Reg.constant_of_real]),
      (`Hessian.Verified.lemma_4_1, windows, [`Hessian.Oscillation.scales, `Hessian.Zoom.extract]),
      (`Hessian.Verified.lemma_4_2, balls, [`Hessian.Reg.constant_of_real, `Hessian.paperPhi_iff]),
      (`Hessian.Verified.lemma_4_3_limits, windows, [`Hessian.Tangent.Good.one_le,
        `Hessian.Tangent.Good.of_dominating, `Hessian.Tangent.Good.transfer]),
      (`Hessian.Verified.lemma_4_3, windows, balls ++ [`Hessian.Tangent.nonzero_pair]),
      (`Hessian.Verified.sharp_middle, windows, balls ++ [`Hessian.Domain.sharp]),
      (`Hessian.Verified.theorem_1_1, core, middle ++ endpoints ++ [`Hessian.paperPhi_iff]),
      (`Hessian.Verified.corollary_1_2, core, middle ++ endpoints ++ [`Hessian.Verified.compare_from_max]),
      (`Hessian.Verified.unique_trace, core, middle ++ endpoints ++ [`Hessian.Verified.collar_of_trace,
        `Hessian.Verified.corollary_1_2, `Hessian.Verified.compare_from_max]),
      (`Hessian.Verified.unique_all, core, middle ++ endpoints ++ [`Hessian.Verified.unique_from_max,
        `Hessian.Boundary.order]),
      (`Hessian.Reg.whole_approximation, radial, [`Hessian.paperPhi_iff]),
      (`Hessian.Verified.lemma_3_1, radial, limit ++ [
        `Hessian.hessian_graph, `Hessian.Reg.composite_phi, `Hessian.Reg.smooth_upper,
        `Hessian.Reg.on_space, `Hessian.Conditional.at_pole, `Hessian.ClassicalBounds.good_submean,
        `Hessian.ClassicalBounds.estimates, `Hessian.Approx.representatives,
        `Hessian.ClassicalBounds.Pair.proportional_one, `Hessian.ClassicalBounds.Pair.gradient_one,
        `Hessian.ClassicalBounds.Pair.bounds, `Hessian.Step.Data.proportional,
        `Hessian.Newton.provedLaws, `Hessian.Descent.descent, `Hessian.Growth.matrix_growth,
        `Hessian.Reg.constant_large, `Hessian.Reg.radial_power, `Hessian.Reg.power_not_cone]),
      (`TW2.local_estimates, grad, [`TW2.input_ball, `TW2.local_mass, `TW2.local_weighted]),
      (`Hessian.PaperPhi.off_poles, moving, limit ++ [`Hessian.paperPhi_iff,
        `Hessian.Locality.off_poles, `Hessian.Locality.branch]),
      (`Hessian.PaperPhi.weighted, limit, [`Hessian.paperPhi_iff, `Hessian.Integration.patchWeighted]),
      (`Hessian.Verified.zero_energy, [`Hessian.Step.Data.zero_energy], [`Hessian.quotientEnergy_eq]),
      (`TW2.mass_two, grad, [`TW2.mass_bound, `TW2.cutoff_weighted]),
      (`Hessian.ClassicalBounds.estimates, grad, [`TW2.local_mass, `TW2.local_weighted]),
      (`TW2.patch_smooth_limit, grad, limit),
      (`Hessian.TW2.target, limit, heat ++ cone ++ [`Hessian.TW2.measure_theory,
        `Hessian.TW2.smooth_limit, `Hessian.weak_of_tests, `Hessian.HasHessian.localWeak]),
      (`Hessian.Verified.local_laws, moving, limit ++ [`Hessian.Addition.addition,
        `Hessian.TW2.graph_exists, `Hessian.Integration.laws]),
      (`Hessian.Verified.unique_on_domain, core, moving ++ patches ++ boundary ++ limit),
      (`Hessian.TW2.approximation, heat, cone ++ [`Hessian.Approx.approx_of_gap_cone]),
      (`Hessian.TW2.admissible_approximation, heat, cone ++ [`Hessian.Approx.smooth_phi,
        `Hessian.Approx.select_decreasing, `Hessian.Approx.cutoff_above, `Hessian.Approx.upper_limit]),
      (`Hessian.TW2.goal_iff_smoothLimit, heat, cone ++ [`Hessian.TW2.approximation,
        `Hessian.TW2.smoothLimit_to_graph, `Hessian.HasHessian.localWeak]),
      (`Hessian.Verified.maximum, core, order),
      (`Hessian.Verified.unique, core, order ++ boundary),
      (`Hessian.Verified.unique_of_patches, core, order ++ cone ++ patches ++ boundary),
      (`Hessian.Verified.unique_of_submean, core, `Hessian.TW2Bridge.representatives ::
        `TW2.KConvex.le_of_ae :: `TW2.small_ellipsoids :: boundary),
      (`Hessian.Verified.unique_truncated, core, `Hessian.Manuscript.truncations :: (order ++ boundary))] do
    let mut reached : NameSet := {}
    let mut queue := [top]
    while !queue.isEmpty do
      let x := queue.head!
      queue := queue.tail!
      if reached.contains x then continue
      reached := reached.insert x
      let some info := env.find? x | continue
      for c in info.getUsedConstantsAsSet do
        if (c.toString.contains "Hessian." || c.toString.contains "TW2.") &&
            !reached.contains c then queue := c :: queue
    if [`Hessian.Verified.lemma_4_2, `Hessian.Verified.lemma_4_3, `Hessian.Verified.theorem_1_1,
        `Hessian.Verified.corollary_1_2, `Hessian.Verified.unique_trace, `Hessian.Verified.unique_all].contains top then
      for banned in [`Hessian.Reg.ClassicalBall, `Hessian.Reg.ClassicalBall.unit, `Hessian.Reg.ball_inputs,
          `Hessian.Reg.Perron.Regular, `Hessian.Liouville.Theory.replacement] do
        if reached.contains banned then throwError "{top} still depends on {banned}"
      logInfo m!"{top} is independent of classical smooth Dirichlet existence."
    for goal in main ++ more do
      unless reached.contains goal do throwError "{top} does not reach {goal}"
    logInfo m!"{top} references all {(main ++ more).length} selected declarations through its dependencies."

-- Verified estimates and the two sequence-limit formulations.
#check TW2.mass_two
#check TW2.mass_bound
#check TW2.gradient_bound
#check TW2.energy_bound
#check TW2.local_mass
#check TW2.local_weighted
#check TW2.patch_smooth_limit
#check Hessian.TW2.smooth_limit
#check Hessian.TW2.measure_theory
#check Hessian.Verified.diagonal_weighted
#check Hessian.Verified.local_background
#check Hessian.Verified.local_laws
#check Hessian.Verified.patch_balance
#check Hessian.Verified.patch_weighted
#check Hessian.ClassicalBounds.estimates
#check Hessian.Verified.maximum_on_domain
#check Hessian.Verified.comparison_on_domain
#check Hessian.Verified.unique_on_domain
#print axioms TW2.mass_two
#print axioms TW2.mass_bound
#print axioms TW2.gradient_bound
#print axioms TW2.energy_top
#print axioms TW2.patch_smooth_limit
#print axioms TW2.gap_step
#print axioms Hessian.TW2.target
#print axioms Hessian.TW2.measure_theory
#print axioms Hessian.Addition.addition
#print axioms Hessian.Locality.weighted_limit
#print axioms Hessian.Verified.diagonal_weighted
#print axioms Hessian.Verified.branch_locality
#print axioms Hessian.Verified.patch_balance
#print axioms Hessian.Verified.patch_weighted
#print axioms Hessian.ClassicalBounds.estimates
#print axioms Hessian.Verified.local_laws
#print axioms Hessian.Verified.unique_on_domain

-- The manuscript conventions and order zero in Lemma 3.1.
#check TW2.local_estimates
#print axioms TW2.local_estimates
#check Hessian.paperPhi_iff
#print axioms Hessian.paperPhi_iff
#check Hessian.PaperPhi.graph
#print axioms Hessian.PaperPhi.graph
#check Hessian.PaperPhi.weak
#print axioms Hessian.PaperPhi.weak
#check Hessian.PaperPhi.addition
#print axioms Hessian.PaperPhi.addition
#check Hessian.PaperPhi.branch
#print axioms Hessian.PaperPhi.branch
#check Hessian.PaperPhi.off_poles
#print axioms Hessian.PaperPhi.off_poles
#check Hessian.PaperPhi.balance
#print axioms Hessian.PaperPhi.balance
#check Hessian.PaperPhi.weighted
#print axioms Hessian.PaperPhi.weighted
#check Hessian.Verified.moving_integrals
#print axioms Hessian.Verified.moving_integrals
#check Hessian.Verified.zero_energy
#print axioms Hessian.Verified.zero_energy


-- Section 3, including the precise support assumption (3.3).
#check Hessian.Reg.whole_approximation
#print axioms Hessian.Reg.whole_approximation
#check Hessian.Conditional.at_pole
#print axioms Hessian.Conditional.at_pole
#print Hessian.Reg.composite
#check Hessian.Reg.composite_phi
#check Hessian.Reg.smooth_upper
#check Hessian.Reg.constant_large
#check Hessian.Verified.lemma_3_1
#print axioms Hessian.Verified.lemma_3_1
#check Hessian.Reg.rigidity
#print axioms Hessian.Reg.rigidity


-- Hessian measures II [46] on the ball and the direct proof in Section 4.
#print Hessian.Reg.ClassicalBall
#print Hessian.Reg.Perron.Solution
#check Hessian.Reg.Perron.dirichlet
#print axioms Hessian.Reg.Perron.dirichlet
#check Hessian.Reg.Perron.classical_iff
#print axioms Hessian.Reg.Perron.classical_iff
#check Hessian.Reg.bilinear_dirichlet
#print axioms Hessian.Reg.bilinear_dirichlet
#check Hessian.Reg.Perron.direct
#print axioms Hessian.Reg.Perron.direct
#check Hessian.Reg.lemma_4_2_classical
#print axioms Hessian.Reg.lemma_4_2_classical
#print Hessian.Zoom.Profile
#check Hessian.Reg.pair_mass
#print axioms Hessian.Reg.pair_mass
#check Hessian.Gradient.gradient
#print axioms Hessian.Gradient.gradient
#check Hessian.Reg.zoom_theory
#print axioms Hessian.Reg.zoom_theory
#check Hessian.Reg.entire
#print axioms Hessian.Reg.entire
#check Hessian.Reg.ClassicalBall.dirichlet
#print axioms Hessian.Reg.ClassicalBall.dirichlet
#check Hessian.Domain.canonical
#print axioms Hessian.Domain.canonical
#check Hessian.Verified.lemma_4_1
#print axioms Hessian.Verified.lemma_4_1
#check Hessian.Verified.lemma_4_2
#print axioms Hessian.Verified.lemma_4_2
#check Hessian.Verified.lemma_4_3_limits
#print axioms Hessian.Verified.lemma_4_3_limits
#check Hessian.Verified.lemma_4_3
#print axioms Hessian.Verified.lemma_4_3
#check Hessian.Verified.sharp_middle
#print axioms Hessian.Verified.sharp_middle
#check Hessian.Verified.maximum_middle
#print axioms Hessian.Verified.maximum_middle
#check Hessian.Verified.maximum_one
#print axioms Hessian.Verified.maximum_one
#check Hessian.Verified.maximum_large
#print axioms Hessian.Verified.maximum_large
#check Hessian.Verified.maximum_endpoints
#print axioms Hessian.Verified.maximum_endpoints
-- Current paper numbering, followed by the original declarations.
#check Hessian.Verified.Paper.theorem_1_1
#print axioms Hessian.Verified.Paper.theorem_1_1
#check Hessian.Verified.Paper.unique_trace
#print axioms Hessian.Verified.Paper.unique_trace
#check Hessian.Verified.Paper.theorem_1_2
#print axioms Hessian.Verified.Paper.theorem_1_2
#check Hessian.Verified.theorem_1_1
#print axioms Hessian.Verified.theorem_1_1
#check Hessian.Verified.corollary_1_2
#print axioms Hessian.Verified.corollary_1_2
#check Hessian.Verified.unique_trace
#print axioms Hessian.Verified.unique_trace
#check Hessian.Verified.unique_all
#print axioms Hessian.Verified.unique_all
#check Hessian.Verified.unique_endpoints
#print axioms Hessian.Verified.unique_endpoints
#check Hessian.TW10.ordered_data
#print axioms Hessian.TW10.ordered_data
#check Hessian.TW10.uniqueness
#print axioms Hessian.TW10.uniqueness

section
open Matrix Hessian.MatrixPart Hessian.Error

/-- Both assertions of (3.14) at a point, with j = i + 1 and z = Wₘ. -/
theorem fieldtrace_3_13 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (p : Unit ⊕ ι → ℝ) (z : ℝ)
    (i : ℕ) (h : A ∈ closure {B | cone (i+2) B}) :
    (scaled A p z (i+1)).PosSemidef ∧
    (scaled A p z (i+1)).trace = gap (Unit ⊕ ι) (i+1) * energy A p z i := by
  refine ⟨?_, scaled_trace (closure_symmetric h) p z i⟩
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (scaled_hermitian _ _ _ _)
  intro w
  rw [scaled, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (abs_nonneg z)) ((dTensor_posSemidef p i h).dotProduct_mulVec_nonneg w)

#check fieldtrace_3_13
#print axioms fieldtrace_3_13
end

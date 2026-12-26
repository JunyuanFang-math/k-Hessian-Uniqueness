import ExistenceResults
import Lean.Util.CollectAxioms

/-! Audit the new modules and separate the direct proof from the classical reductions. -/
open Lean
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if !name.toString.startsWith "Exist" then continue
    mods := mods + 1
    for c in data.constants do
      if c.isUnsafe then throwError "unsafe declaration {c.name}"
      if let .axiomInfo _ := c then throwError "local axiom {c.name}"
      if !c.isTheorem then continue
      for a in ← collectAxioms c.name do
        if !allowed.contains a then throwError "unexpected axiom {a} in {c.name}"
      count := count + 1
  if mods != 49 then throwError "expected the existence modules, found {mods}"
  logInfo m!"Audited {count} theorem declarations including auxiliaries in {mods} existence modules."
  let checkDeps (start : Name) (needed banned : List Name) : Lean.Elab.Command.CommandElabM Unit := do
    let mut reached : NameSet := {}
    let mut todo := [start]
    while !todo.isEmpty do
      let x := todo.head!
      todo := todo.tail!
      if reached.contains x then continue
      reached := reached.insert x
      let some info := env.find? x | continue
      for c in info.getUsedConstantsAsSet do
        if (c.toString.contains "Hessian." || c.toString.contains "TW2.") &&
            !reached.contains c then todo := c :: todo
    for target in needed do
      unless reached.contains target do throwError "missing proof step {target} in {start}"
    for target in banned do
      if reached.contains target then throwError "unexpected dependency {target} in {start}"
    logInfo m!"Checked the dependency path for {start}"
  let common := [`Hessian.Verified.stability_1_3,`Hessian.Verified.density_approx,
    `Hessian.Verified.existence_of_smooth,`Hessian.Verified.smooth_of_local,
    `Hessian.Verified.existence_barrier,`Hessian.Verified.local_replace,
    `Hessian.Verified.minimal_solution,`Hessian.Verified.FixedDomain.improved_limit,
    `Hessian.Verified.FixedDomain.identify,
    `Hessian.Verified.local_compactness,`Hessian.Verified.unique_via_capacity]
  let old := [`Hessian.HasMajorants,`Hessian.ExhaustionData,`Hessian.stability_of_majorants,
    `Hessian.Verified.existence,`Hessian.Reg.ClassicalBall,`Hessian.Reg.lemma_4_2_classical]
  checkDeps `Hessian.Verified.existence_of_smooth_unit
    ([`Hessian.Verified.continuous_trace,`Hessian.Verified.SmoothUnit,`Hessian.Verified.smooth_balls_of_unit] ++ common) old
  checkDeps `Hessian.Verified.existence_of_polynomial_unit
    ([`Hessian.Verified.PolynomialUnit,`Hessian.Verified.polynomial_balls_of_unit,
      `Hessian.Verified.local_of_approx,`Hessian.Verified.Poisson.approx] ++ common) old
  checkDeps `Hessian.Verified.theorem_1_3_linear
    ([`Hessian.Verified.Poisson.solve,`Hessian.Verified.Poisson.solve_poly,
      `Hessian.Verified.local_of_approx,`Hessian.Verified.poisson_polynomial_balls] ++ common)
    ([`Hessian.Verified.continuous_trace,`Hessian.Verified.SmoothUnit,`Hessian.Verified.SmoothBalls,`Hessian.Verified.PolynomialUnit] ++ old)
  let direct := [`Hessian.Verified.stability_1_3,`Hessian.Verified.density_approx,
    `Hessian.Verified.existence_of_smooth,`Hessian.Verified.smooth_dirichlet,
    `Hessian.Verified.smooth_of_one_balls,`Hessian.Verified.existence_barrier,
    `Hessian.Verified.FixedDomain.improved_limit,`Hessian.Verified.local_compactness,
    `Hessian.Verified.unique_via_capacity,`Hessian.Verified.gain_on_ball,
    `Hessian.Verified.constant_gain,`Hessian.Verified.common_trace_mass,
    `Hessian.Verified.raise_patch,`Hessian.Verified.density_of_ball_bound,
    `Hessian.Verified.constant_trace,`Hessian.Verified.one_balls_of_unit,
    `Hessian.Verified.one_unit,`Hessian.Verified.Barrier.normalized,
    `Hessian.Verified.Barrier.approximate,`Hessian.Verified.obstacle_solution,
    `Hessian.Verified.cone_mean,`Hessian.Verified.differentiable_ae_grad,
    `Hessian.Verified.peano_at,`Hessian.Verified.taylor_measure,
    `Hessian.Verified.Taylor.absolute,`Hessian.Verified.Taylor.density]
  let classicalInputs := [`Hessian.Verified.PolynomialUnit,`Hessian.Verified.ClassicalBallData,
    `Hessian.Verified.PolynomialBalls,`Hessian.Verified.PerronMeasure,
    `Hessian.Verified.WeakPolynomialUnit,`Hessian.Verified.SmoothUnit,
    `Hessian.Verified.SmoothBalls,`Hessian.Verified.PositiveDirichlet,
    `Hessian.Verified.PatchDirichlet,`Hessian.Verified.local_replace] ++ old
  checkDeps `Hessian.Verified.theorem_1_3_ii direct classicalInputs
  checkDeps `Hessian.Verified.theorem_1_3
    (`Hessian.Verified.theorem_1_3_ii :: direct) classicalInputs
  checkDeps `Hessian.Verified.stability_1_3 [`Hessian.Verified.stability_subsequence]
    ([`Hessian.Verified.SmoothDirichlet,`Hessian.Verified.SmoothUnit,
      `Hessian.Verified.PolynomialUnit,`Hessian.Verified.PositiveDirichlet] ++ old)

open Hessian.Verified
#print SmoothDirichlet
#print SmoothUnit
#print PolynomialUnit
#print ClassicalBallData
#check density_approx
#print axioms density_approx
#check existence_barrier
#print axioms existence_barrier
#check minimal_solution
#print axioms minimal_solution
#check local_replace
#print axioms local_replace
#check continuous_trace
#print axioms continuous_trace
#check smooth_data
#print axioms smooth_data
#check existence_of_smooth
#print axioms existence_of_smooth
#check existence_of_smooth_unit
#print axioms existence_of_smooth_unit
#check existence_of_polynomial_unit
#print axioms existence_of_polynomial_unit
#check polynomial_unit_linear
#print axioms polynomial_unit_linear
#check existence_1_3_linear
#print axioms existence_1_3_linear
#check theorem_1_3_linear
#print axioms theorem_1_3_linear
#check estimate_5_4
#print axioms estimate_5_4
#print OneUnit
#check obstacle_solution
#print axioms obstacle_solution
#check differentiable_ae_grad
#print axioms differentiable_ae_grad
#check peano_at
#print axioms peano_at
#check taylor_measure
#print axioms taylor_measure
#check one_unit
#print axioms one_unit
#check smooth_dirichlet
#print axioms smooth_dirichlet
#check Paper.theorem_1_4_ii
#print axioms Paper.theorem_1_4_ii
#check Paper.theorem_1_4
#print axioms Paper.theorem_1_4
#check theorem_1_3_ii
#print axioms theorem_1_3_ii
#check theorem_1_3
#print axioms theorem_1_3

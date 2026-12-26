import Stability
import Lean.Util.CollectAxioms

/-! Check all new theorem declarations and the dependencies of the
stability conclusion, including the local compactness argument. -/
open Lean
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if !name.toString.startsWith "Stability" then continue
    mods := mods + 1
    for c in data.constants do
      if c.isUnsafe then throwError "unsafe declaration {c.name}"
      if let .axiomInfo _ := c then throwError "local axiom {c.name}"
      if !c.isTheorem then continue
      for a in ← collectAxioms c.name do
        if !allowed.contains a then throwError "unexpected axiom {a} in {c.name}"
      count := count + 1
  if mods != 14 then throwError "expected 14 stability modules, found {mods}"
  logInfo m!"Audited {count} theorem declarations including auxiliaries in {mods} stability modules."
  let mut reached : NameSet := {}
  let mut todo := [`Hessian.Verified.stability_1_3]
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail!
    if reached.contains x then continue
    reached := reached.insert x
    let some info := env.find? x | continue
    for c in info.getUsedConstantsAsSet do
      if (c.toString.contains "Hessian." || c.toString.contains "TW2.") &&
          !reached.contains c then todo := c :: todo
  for target in [`Hessian.Verified.boundary_compactness, `Hessian.Verified.local_compactness,
      `Hessian.Verified.smooth_compact, `Hessian.Verified.smooth_closure,
      `Hessian.Verified.InteriorLimit.local_limit, `Hessian.Verified.stability_uniform_integrability,
      `Hessian.Verified.stability_distribution, `Hessian.Verified.dyadic_tail_integral,
      `Hessian.Verified.linear_uniform_integrability, `Hessian.Verified.linear_pair,
      `Hessian.Verified.radial_bound, `Hessian.Verified.linear_smooth_bound,
      `Hessian.Verified.lemma_5_1, `Hessian.Verified.proposition_5_2, `Hessian.Quadratic.tests,
      `Hessian.Verified.unique_via_capacity, `Hessian.boundary_closed, `Hessian.local_to_global,
      `Hessian.Verified.continuous_tests, `Hessian.Reg.Perron.direct] do
    unless reached.contains target do throwError "missing proof step {target}"
  for banned in [`Hessian.HasMajorants, `Hessian.ExhaustionData, `Hessian.stability_of_majorants,
      `Hessian.Verified.existence, `Hessian.Verified.stability, `Hessian.Reg.ClassicalBall,
      `Hessian.Reg.Perron.Regular, `Hessian.Reg.lemma_4_2_classical] do
    if reached.contains banned then throwError "unexpected dependency {banned}"
  logInfo "Stability uses local compactness, both small-set estimates, the fixed barriers and uniqueness."
  logInfo "It is independent of the enclosing-ball majorants, exhaustion data and classical smooth solvability."

#check Hessian.Verified.stability_integral
#check Hessian.Verified.stability_uniform_integrability
#check Hessian.Verified.linear_integral
#check Hessian.Verified.smooth_local_compactness
#check Hessian.Verified.local_compactness
#check Hessian.Verified.boundary_compactness
#check Hessian.Verified.Paper.stability_1_4
#print axioms Hessian.Verified.Paper.stability_1_4
#check Hessian.Verified.stability_1_3
#print axioms Hessian.Verified.stability_1_3
#check Hessian.Verified.stability_all
#print axioms Hessian.Verified.stability_all
#check Hessian.Verified.lemma_4_2
#print axioms Hessian.Verified.lemma_4_2

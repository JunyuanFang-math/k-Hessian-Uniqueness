import SectionFiveTruncations
import SectionFiveCriterion
import Lean.Util.CollectAxioms

/-! Audit the full statements of Proposition 5.4 and Corollary 5.5. -/
open Lean
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if !name.toString.startsWith "SectionFive" || name == `SectionFive then continue
    mods := mods + 1
    for c in data.constants do
      if c.isUnsafe then throwError "unsafe declaration {c.name}"
      if let .axiomInfo _ := c then throwError "local axiom {c.name}"
      if !c.isTheorem then continue
      for a in ← collectAxioms c.name do
        if !allowed.contains a then throwError "unexpected axiom {a} in {c.name}"
      count := count + 1
  if mods != 6 then throwError "expected the Section 5 modules, found {mods}"
  logInfo m!"Audited {count} theorem declarations including auxiliaries in {mods} Section 5 modules."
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

  let old := [`Hessian.Verified.truncations, `Hessian.Verified.capacity_converse,
    `Hessian.Verified.capacity_limit, `Hessian.ExhaustionData]
  checkDeps `Hessian.Verified.proposition_5_3
    [`Hessian.Verified.parts_exists, `Hessian.Verified.parts_unique, `Hessian.truncated_iff_tests,
     `Hessian.narrowTests_iff, `Hessian.Verified.truncation_mass, `Hessian.Verified.pole_capacity_zero] old
  checkDeps `Hessian.Verified.corollary_5_4
    [`Hessian.Verified.negative_or_zero, `Hessian.Verified.negative_solution_dx,
     `Hessian.Verified.theorem_1_3_ii, `Hessian.Verified.boundary_scale,
     `Hessian.Verified.capacity_bounds, `Hessian.boundary_closed] old

open Hessian Hessian.Verified
#print BorelDecomposes
#print TruncatedTests
#print NarrowTests
#check mass_recovery_5_3
#print axioms mass_recovery_5_3
#check proposition_5_3
#print axioms proposition_5_3
#check corollary_5_4
#print axioms corollary_5_4

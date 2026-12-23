import SectionFive
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if name != `SectionFive then continue
    for c in data.constants do
      if c.isUnsafe then throwError "unsafe declaration {c.name}"
      if let .axiomInfo _ := c then throwError "local axiom {c.name}"
      if !c.isTheorem then continue
      for a in ← collectAxioms c.name do
        if !allowed.contains a then throwError "unexpected axiom {a} in {c.name}"
      count := count + 1
  if count < 5 then throwError "missing Section 5 proofs"
  logInfo m!"Audited {count} theorem declarations including auxiliaries in SectionFive."
  let mut reached : NameSet := {}
  let mut queue := [`Hessian.Verified.unique_via_capacity]
  while !queue.isEmpty do
    let x := queue.head!
    queue := queue.tail!
    if reached.contains x then continue
    reached := reached.insert x
    let some info := env.find? x | continue
    for c in info.getUsedConstantsAsSet do
      if (c.toString.contains "Hessian." || c.toString.contains "TW2.") &&
          !reached.contains c then queue := c :: queue
  for target in [`Hessian.Verified.lemma_5_1, `Hessian.Verified.boundary_nonpositive,
      `Hessian.Verified.theorem_1_1, `Hessian.Verified.corollary_1_2,
      `Hessian.Verified.proposition_5_2, `Hessian.Verified.comparison_5_2,
      `Hessian.Quadratic.tests, `Hessian.Reg.Perron.direct, `Hessian.Boundary.order] do
    unless reached.contains target do throwError "missing proof step {target}"
  for banned in [`Hessian.Reg.ClassicalBall, `Hessian.Reg.Perron.Regular,
      `Hessian.Verified.unique_all, `Hessian.Verified.weak_order_from_max] do
    if reached.contains banned then throwError "unexpected dependency {banned}"
  logInfo "The second uniqueness proof uses (5.5), including the quadratic capacity test."

#check Hessian.Verified.lemma_5_1
#print axioms Hessian.Verified.lemma_5_1
#check Hessian.Verified.boundary_nonpositive
#print axioms Hessian.Verified.boundary_nonpositive
#check Hessian.Verified.proposition_5_2
#print axioms Hessian.Verified.proposition_5_2
#check Hessian.Verified.comparison_5_2
#print axioms Hessian.Verified.comparison_5_2
#check Hessian.Verified.unique_via_capacity
#print axioms Hessian.Verified.unique_via_capacity

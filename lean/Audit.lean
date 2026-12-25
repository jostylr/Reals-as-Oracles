import DedekindRelations
import Oracles
import MetricBalls
import MedianConvex
import LinearStructures
import ProbOracles

/-!
Run after `lake build` with `lake env lean Audit.lean`.

The command below collects the axioms used by each declaration of the six libraries
and fails if anything beyond the three standard axioms of Lean appears.  A `sorry`
would show up as `sorryAx`.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let libs : List Name := [`DedekindRelations, `Oracles, `MetricBalls, `MedianConvex,
    `LinearStructures, `ProbOracles]
  let ok : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut n : Nat := 0
  for h : k in [0:env.header.moduleNames.size] do
    if libs.contains env.header.moduleNames[k].getRoot then
      for c in env.header.moduleData[k]!.constNames do
        let bad := (← collectAxioms c).toList.filter (!ok.contains ·)
        unless bad.isEmpty do throwError "{c} uses {bad}"
        if (env.find? c).any (· matches .thmInfo _) then n := n + 1
  logInfo m!"{n} theorems checked: only {ok} are used"

/- A proof via Real would pass the axiom check too. Inspect the actual proof
dependencies of the direct root construction, excluding the comparison theorem. -/
open Lean Elab Command DedekindRelations in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut pending := [``DirectRoots.isBetRel, ``directNthRoot, ``directNthRoot_rel,
    ``directNthRoot_pow, ``directNthRoot_unique, ``directNthRoot_of_pow]
  let mut seen : NameSet := {}
  repeat
    let c :: rest := pending | break
    pending := rest
    if seen.contains c then continue
    if c == ``Real || c == ``Relation.realIso || c == ``nthRoot then
      throwError "Direct root proof depends on {c}"
    seen := seen.insert c
    let some info := env.find? c | throwError "Unknown dependency {c}"
    pending := info.getUsedConstantsAsSet.toList ++ pending
  logInfo "Direct root construction and power identity checked independently of ℝ"

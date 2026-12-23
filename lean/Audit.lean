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

import MetricBalls.Coarse
import MetricBalls.Identification
import MetricBalls.PositiveLists
import MetricBalls.TreeGraphs
import MetricBalls.RulerContractions
import MetricBalls.SweepUniqueness
import MetricBalls.CompactComparison
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! # Guard the ruler proofs against accidental axiom dependencies

This checks the full proof dependencies of the declarations listed below.
Hypotheses remain hypotheses. In particular the listed-cover argument takes
propositional excluded middle explicitly. -/
open Lean MetricBalls.Rulers

run_cmd Lean.Elab.Command.liftCoreM do
  let checked := #[
    ``tiny_iff, ``Point.test, ``zero_iff, ``Fine.generate, ``generation,
    ``Coarse.coarse_generation, ``Coarse.unique_iff, ``Coarse.sharp, ``Coarse.closed_forced_iff,
    ``Coarse.generation_from_coarse, ``Coarse.graded, ``Coarse.record_iff, ``Coarse.common_answers,
    ``completion_unique_sweeps, ``generate_eq_iff, ``maximal_point_iff, ``ClusterAt.overlap,
    ``clusterAt_of_compactOn, ``uniformHomeo_iff,
    ``completion, ``sweep_root, ``dense, ``rooted_iff, ``complete, ``read_extension,
    ``Base.restrict, ``Base.injective, ``Base.preserves, ``Base.image, ``Base.onto,
    ``Scale.bracket, ``comparison, ``extends_iff, ``extension_criterion, ``mutual_inverse,
    ``RulerMaps.sequence_limit, ``RulerMaps.cauchy_converges, ``RulerMaps.rooted_of_approximation,
    ``RulerMaps.extend_root, ``RulerMaps.extend_uniform, ``RulerMaps.unique_continuous,
    ``Tree.generated, ``Tree.readGraph, ``Tree.graphGenerates, ``Tree.graphNew,
    ``Positive.via_centers, ``Positive.via_enlargement, ``Positive.compact_of_lists, ``Positive.unique_overlap,
    ``Fixed.decay_of_rule, ``Fixed.eliminate_excess, ``Fixed.decay, ``Fixed.bound, ``Fixed.fine,
    ``Fixed.lift_root, ``Fixed.lift_maps, ``Fixed.lift_eq_extend,
    ``Fixed.generated_fixed, ``Fixed.fixed_unique,
    ``Fixed.invariant_unique, ``Fixed.fixed, ``Fixed.estimate, ``Fixed.fixed_old]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{name} depends on {ax}"

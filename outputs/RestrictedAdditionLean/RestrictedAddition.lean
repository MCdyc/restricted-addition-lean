import RestrictedAddition.Layers
import RestrictedAddition.Examples
import RestrictedAddition.Obstruction
import RestrictedAddition.UniformExamples
import RestrictedAddition.RemainingFour
import RestrictedAddition.MissingExamples
import RestrictedAddition.CutExamples
import RestrictedAddition.QuadZero
import RestrictedAddition.QuadSaturated
import RestrictedAddition.InsertExample
import RestrictedAddition.NumberedFour
import RestrictedAddition.RigidDebit
import RestrictedAddition.StrictCap
import RestrictedAddition.FiveToFour

/-!
# Restricted addition

* RA.five_to_four_local gives a conditional reduction to four distinguished
  rows. Its second conclusion is a local failure, not a global witness.
* RA.four_refined and RA.uniform_one_active constrain original histories.
* RA.uniform_reduction_iff_tight isolates the remaining implication using
  stronger witnesses. The general reduction is still open.

* RA.Realize.actual_rows normalizes overflow without changing the actual
  exception list, its internal hidden pairs, or decreasing the excess.
* RA.Realize.uniform_iff_local and RA.Realize.uniform_iff_minimum give
  exact local formulations. The reverse construction may add exceptions.
* RA.compress_to_four_or_joint and RA.reduction_iff_joint isolate the open
  reduction. Neither RA.ReduceToFour nor RA.Quad.ZeroStatement is assumed.

* RA.uniform_quad_dense_exceptions proves the bound with at least four
  internal transfers, four exceptional rows and zero hidden exceptional pairs.
* RA.uniform_quad_endpoint includes three transfers if an endpoint insertion works.
* RA.Quad.zero_iff_saturated reduces ZeroStatement to sparse saturated cores.
* RA.uniform_iff_saturated separates that question from all other general cores.
* RA.uniform_quad_five_exceptions covers four exceptional rows with zero
  hidden exceptional pairs and at least five internal transfers.
* RA.uniform_quad_transitive covers all missing-pair counts with ordered links.
* RA.Quad.zero_iff_remaining restricts the four-row problem to induced cores.
* RA.Quad.fixed_gap bounds the size of a witness at a fixed threshold gap.
* RA.uniform_iff_quad_core narrows the remaining unrestricted conjecture.

* RA.uniform_iff_reduced gives the sharpened necessary conditions.
* RA.forward_sparse locates a loss in a one-way component.
* RA.uniform_forward_test and RA.uniform_cuts are sufficient conditions.
* RA.weighted_forward_test and RA.weighted_cuts apply to expanded histories.
* RA.FourExamples.cut_witness realizes all seven counts at equality.

* RA.Solved is greedy optimality in the original input order.
* RA.PositiveGreedy is the unbounded positive-integer conjecture.
* RA.positive_of_uniform is conditional on RA.UniformSet.
* RA.solved_equal, RA.solved_small, RA.solved_near_full, RA.solved_five,
  RA.solved_scaled and RA.certified do not assume this conjecture.
* RA.uniform_attained gives the matching lower bound for sets.
* RA.uniform_components handles two internal exceptions per strong component.
* RA.uniform_interactions and RA.uniform_ordered allow further exceptions.
* RA.uniform_four_bounds includes the unconditional paired estimate.
* RA.uniform_complete_components covers complete triples in a component.
* RA.uniform_component_gap bounds the loss by one internal exception count.
* RA.uniform_iff_strong_overflow reduces the question to one component.
* RA.uniform_iff_remaining_three isolates the remaining threshold cases.
* RA.positive_of_remaining_three is conditional on RA.RemainingThree.
* RA.uniform_clear_three allows all three exceptional pairs to be missing.
* RA.uniform_three_star covers either two-edge star with no time restrictions.
* RA.Gate.early_of_violation provides the remaining chronological configuration.
* RA.Five.other_orders proves the complementary branch.
* RA.Early.early_missing closes the last chronological case.
* RA.three_bound is the unrestricted three-row bound.
* RA.uniform_three_per_component allows up to three exceptions per whole SCC.
* RA.uniform_three_components checks only components at the capacity threshold.
* RA.weighted_three_components applies to the expanded history of a legal plan.
* RA.uniform_iff_remaining_four reduces the conjecture to at least four rows
  in one component. RA.positive_of_remaining_four remains conditional.
* RA.uniform_iff_remaining_chain reduces the general conjecture to RA.RemainingChain.
* RA.input_counterexample gives necessary conditions for a counterexample.
-/

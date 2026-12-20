import Collatz.Escape.Capture
import Collatz.Escape.Certificate
import Collatz.Escape.Charges
import Collatz.Escape.Turnover
import Collatz.Escape.Components
import Collatz.Escape.Calibration
import Collatz.Escape.MassBridge
import Collatz.Escape.Example
import Collatz.Escape.FullMass
import Collatz.Escape.Least

/-!
# Escape tests for the shortcut Collatz map

This entry point is built separately from the default project imports.
See `experiments/escape/Verification.md` for the mathematical statements,
the conventions for integer iterates and the remaining open problems.
-/

#print axioms Collatz.Escape.wide_card
#print axioms Collatz.Escape.score_eq
#print axioms Collatz.Escape.score_zero_of_bounded
#print axioms Collatz.Escape.reciprocal_tail
#print axioms Collatz.Escape.score_floor
#print axioms Collatz.Escape.orbit_summable
#print axioms Collatz.Escape.low_fraction
#print axioms Collatz.Escape.late_high
#print axioms Collatz.Escape.V_spec
#print axioms Collatz.Escape.row_zero_iff
#print axioms Collatz.Escape.Q_zero_iff
#print axioms Collatz.Escape.cut_controls
#print axioms Collatz.Escape.cut_power
#print axioms Collatz.Escape.Q_variation
#print axioms Collatz.Escape.Q_converges
#print axioms Collatz.Escape.subsequence_iff
#print axioms Collatz.Escape.capture_iff
#print axioms Collatz.Escape.aligned_limit
#print axioms Collatz.Escape.record_alignment
#print axioms Collatz.Escape.upper_limit
#print axioms Collatz.Escape.exclude_through
#print axioms Collatz.Escape.certificates_iff
#print axioms Collatz.Escape.canon_anti
#print axioms Collatz.Escape.canon_exists
#print axioms Collatz.Escape.lifetime_tail
#print axioms Collatz.Escape.envelope_summable
#print axioms Collatz.Escape.persistent_exists
#print axioms Collatz.Escape.atom_pos
#print axioms Collatz.Escape.class_unique
#print axioms Collatz.Escape.class_max
#print axioms Collatz.Escape.class_formula
#print axioms Collatz.Escape.drift_zero
#print axioms Collatz.Escape.row_approx
#print axioms Collatz.Escape.turnover_hasSum
#print axioms Collatz.Escape.turnover_bound
#print axioms Collatz.Escape.score_shift_iterate
#print axioms Collatz.Escape.shift_limit
#print axioms Collatz.Escape.trajectory_tsum_le
#print axioms Collatz.Escape.height_gain
#print axioms Collatz.Escape.forward_mass
#print axioms Collatz.Escape.offset_mass
#print axioms Collatz.Escape.escape_lower
#print axioms Collatz.Escape.exclude_by_offsets
#print axioms Collatz.Escape.offset_certificates_iff
#print axioms Collatz.Escape.components_offset
#print axioms Collatz.Escape.components_lower
#print axioms Collatz.Escape.selector_offset
#print axioms Collatz.Escape.selector_lower
#print axioms Collatz.Escape.strongest_canon_exists
#print axioms Collatz.Escape.strongest_strict
#print axioms Collatz.Escape.fast_iff_escape
#print axioms Collatz.Escape.competes_anti
#print axioms Collatz.Escape.competes_iff_bounded
#print axioms Collatz.Escape.best_exists
#print axioms Collatz.Escape.best_unique
#print axioms Collatz.Escape.retained_stable
#print axioms Collatz.Escape.retainedMass_limit
#print axioms Collatz.Escape.retained_all_iff
#print axioms Collatz.Escape.retained_eq_checked
#print axioms Collatz.Escape.diagonal_limit
#print axioms Collatz.Escape.diagonal_zero_iff
#print axioms Collatz.Escape.binary_limit
#print axioms Collatz.Escape.linear_limit
#print axioms Collatz.Escape.root_exists
#print axioms Collatz.Escape.remaining_stable
#print axioms Collatz.Escape.trace_iff
#print axioms Collatz.Escape.trace_all_iff
#print axioms Collatz.Escape.root_iff_firstOrigin
#print axioms Collatz.Escape.firstOrigin_clear
#print axioms Collatz.Escape.fresh_score_three
#print axioms Collatz.Escape.competes_iff_firstOrigin
#print axioms Collatz.Escape.trace_sandwich
#print axioms Collatz.Escape.separated_of_neighbors
#print axioms Collatz.Escape.separated_71_iff
#print axioms Collatz.Escape.competes_iff_firstOrigin_71
#print axioms Collatz.Escape.bestScore_root
#print axioms Collatz.Escape.rootMass_bound
#print axioms Collatz.Escape.four_best_le
#print axioms Collatz.Escape.meeting_381727
#print axioms Collatz.Escape.not_clear_381727
#print axioms Collatz.Escape.first_descent_381727
#print axioms Collatz.Escape.empty_4105
#print axioms Collatz.Escape.bounded_4105
#print axioms Collatz.Escape.unjoined_anti
#print axioms Collatz.Escape.reach_of_meet
#print axioms Collatz.Escape.short_cycle_witness
#print axioms Collatz.Escape.cycle_witness
#print axioms Collatz.Escape.clear_before_period
#print axioms Collatz.Escape.permanent_obstruction
#print axioms Collatz.Escape.verified_of_empty
#print axioms Collatz.Escape.full_fixed_iff
#print axioms Collatz.Escape.full_trace_iff
#print axioms Collatz.Escape.cycles_iff_repeats
#print axioms Collatz.Escape.full_split
#print axioms Collatz.Escape.obstruction_summable
#print axioms Collatz.Escape.failed_lower
#print axioms Collatz.Escape.full_cert
#print axioms Collatz.Escape.full_limit
#print axioms Collatz.Escape.obstruction_zero_iff
#print axioms Collatz.Escape.full_zero_iff
#print axioms Collatz.Escape.verified_4105
#print axioms Collatz.Escape.block_compare
#print axioms Collatz.Escape.aligned_height
#print axioms Collatz.Escape.height_boundary
#print axioms Collatz.Escape.all_height_iff
#print axioms Collatz.Escape.binary_membership
#print axioms Collatz.Escape.binary_first_of_separated
#print axioms Collatz.Escape.block_translate
#print axioms Collatz.Escape.competes_period
#print axioms Collatz.Escape.least_unjoined
#print axioms Collatz.Escape.least_first
#print axioms Collatz.Escape.least_competes
#print axioms Collatz.Escape.extend_verified
#print axioms Collatz.Escape.extend_by_competition

import Relaunch.Alternating
import Relaunch.Aligned
import Relaunch.GapBits
import Relaunch.Window
import Relaunch.Beyond
import Relaunch.Terminal
import Relaunch.AllDigits
import Relaunch.BeyondSuffix
import Relaunch.Irregular
import Relaunch.ForcedMatches
import Relaunch.Swap
import Relaunch.Tree
import Relaunch.Records
import Relaunch.Bands
import Relaunch.Shadow
import Relaunch.Rigidity
import Relaunch.RealLimit
import Relaunch.LocalRanks
import Relaunch.Anchor
import Relaunch.Phases
import Relaunch.ChainCap
import Relaunch.Grid
import Relaunch.Past
import Relaunch.Cutoff
import Relaunch.Lifts
import Relaunch.Arrival
import Relaunch.Landings
import Relaunch.Neighbors
import Relaunch.Lead
import Relaunch.Tripling
import Relaunch.Endpoint
import Relaunch.Interval
import Relaunch.ShortReversal
import Relaunch.MinimumRecord
import Relaunch.VisitCharge
import Relaunch.FirstCancellation
import Relaunch.StrictLabel
import Relaunch.FirstLoss
import Relaunch.PhaseCode
import Relaunch.LossThreshold
import Relaunch.LateEntries
import Relaunch.PhaseChanges
import Relaunch.SignedEnergy
import Relaunch.IncomingWindow
import Relaunch.ReturnSlots
import Relaunch.PositiveSample
import Relaunch.MovingBoundary

open Collatz.RestartStudy

#print axioms jump_iff
#print axioms Restart.link
#print axioms Link.compose
#print axioms Link.backward
#print axioms Path.transfer
#print axioms Restart.pull_recurrence
#print axioms Link.two_dates
#print axioms Path.mask
#print axioms all_odd_hidden
#print axioms alternating_hidden
#print axioms single_date
#print axioms quadratic_jumps
#print axioms gap_bits

#print axioms Path.quiet_model
#print axioms Path.repeat_forces
#print axioms Link.repeat_excludes
#print axioms Link.repeat_transfer
#print axioms WideRepeats.recurrent
#print axioms Link.calibrated
#print axioms Link.phase_jump
#print axioms Terminal.ordered
#print axioms Terminal.four
#print axioms Terminal.triple
#print axioms Restart.beyond
#print axioms Restart.copy
#print axioms Path.match_deadline
#print axioms Path.past_pair
#print axioms Reads.no_long_match

#print axioms Packet.exponential_fiber
#print axioms Packet.Dense.coordinate
#print axioms Packet.Dense.recover
#print axioms Packet.survivor_iff_packets
#print axioms Weighted.finite_forced
#print axioms Weighted.forced
#print axioms Weighted.SwapAt.exact
#print axioms Weighted.SwapAt.power_order

#print axioms Packet.exact_iff
#print axioms Packet.passes_iff_seeds
#print axioms Packet.fractional_center
#print axioms Packet.center_suffices
#print axioms Packet.pass_earlier
#print axioms Packet.one_depth
#print axioms Packet.scalar_criterion
#print axioms Packet.coverage_excludes
#print axioms Packet.tree_checked
#print axioms Packet.small_cap_fails
#print axioms Packet.thirds_length
#print axioms Packet.thirds_cost
#print axioms Packet.ordinary_length
#print axioms Packet.ordinary_cost
#print axioms Packet.scaled_length
#print axioms Packet.scaled_cost

#print axioms Packet.next_band
#print axioms Packet.in_band
#print axioms Packet.universal_iff_bands
#print axioms Half.local_step
#print axioms Half.pullback
#print axioms Half.Walk.interior
#print axioms Half.Walk.survivor
#print axioms Half.nested
#print axioms Half.universal_iff_half
#print axioms Rigidity.Scales.prefix
#print axioms RealLimit.counterexample
#print axioms RealLimit.prefix_return
#print axioms RealLimit.exit_odd_denominator
#print axioms RealLimit.prefix_limit
#print axioms Packet.singleton_copy
#print axioms Packet.pair_cells
#print axioms Packet.pair_lines
#print axioms Packet.local_obstruction

#print axioms Packet.count_split
#print axioms Packet.dyadic_upper
#print axioms Packet.dyadic_lower
#print axioms Packet.return_upper
#print axioms Packet.return_lower
#print axioms Packet.early_obstruction
#print axioms Packet.anchor
#print axioms Packet.phase_record
#print axioms Packet.phase_quiet
#print axioms Packet.PhaseRecord.telescope
#print axioms Packet.PhaseRecord.reconstruct

#print axioms Packet.play_block
#print axioms Packet.play_repeated
#print axioms Packet.grid_round
#print axioms Packet.grid_entry
#print axioms Packet.grid_reaches
#print axioms Packet.return_gap
#print axioms Packet.chain_cap
#print axioms Packet.step_injective
#print axioms Packet.Plays.unique
#print axioms Packet.past_class
#print axioms Packet.exact_stop
#print axioms Packet.prescribe
#print axioms Packet.forest_mass
#print axioms Packet.forest_count
#print axioms Packet.cut_count
#print axioms Packet.window_exponents
#print axioms Packet.first_three
#print axioms Packet.lift_steps
#print axioms Packet.align_clock
#print axioms Packet.oddInputs_add
#print axioms Packet.oddInputs_twos
#print axioms Packet.oddInputs_edge
#print axioms Packet.oddInputs_three
#print axioms Packet.arrival_lift
#print axioms Packet.exact_arrival
#print axioms Packet.landing_charge
#print axioms Packet.landing_parents
#print axioms Packet.no_bad_landing
#print axioms Packet.landing_constants
#print axioms Packet.landing_descent
#print axioms Packet.landing_stable
#print axioms Packet.neighbor_round
#print axioms Packet.neighbor_chain
#print axioms Packet.neighbor_contract
#print axioms Packet.neighbor_decay
#print axioms Packet.neighbor_signed
#print axioms Packet.lead_invariant
#print axioms Packet.lead_read
#print axioms Packet.lead_budget
#print axioms Packet.lead_round
#print axioms Packet.lead_loss
#print axioms Packet.lead_select
#print axioms Packet.back_step
#print axioms Packet.back_read
#print axioms Packet.back_five
#print axioms Packet.back_one
#print axioms Packet.back_fifteen
#print axioms Packet.tripling_counts
#print axioms Packet.tripling_even
#print axioms Packet.tripling_odd
#print axioms Packet.tripling_run
#print axioms Packet.tripling_join
#print axioms Packet.tripling_fork
#print axioms Packet.tripling_witness
#print axioms Packet.tripling_floor
#print axioms Packet.reachesUnit_step
#print axioms Packet.tripling_actual
#print axioms Packet.tripling_criterion
#print axioms Packet.endpoint_run
#print axioms Packet.endpoint_lift
#print axioms Packet.endpoint_base
#print axioms Packet.endpoint_pair
#print axioms Packet.endpoint_reach
#print axioms Packet.endpoint_transfer
#print axioms Packet.endpoint_lift_status
#print axioms Packet.endpoint_one
#print axioms Packet.endpoint_two_halves
#print axioms Packet.endpoint_odd
#print axioms Packet.firstFailed_exists
#print axioms Packet.firstFailed_residue
#print axioms Packet.firstFailed_next
#print axioms Packet.firstFailed_endpoints
#print axioms Packet.firstFailed_octave
#print axioms Packet.endpoint_first_iff
#print axioms Packet.endpoint_cutoff
#print axioms Packet.endpoint_universal
#print axioms Packet.interval_back_four
#print axioms Packet.interval_back
#print axioms Packet.interval_inverse
#print axioms Packet.interval_contact
#print axioms Packet.interval_shift
#print axioms Packet.interval_meet
#print axioms Packet.interval_partner
#print axioms Packet.interval_length
#print axioms Packet.interval_corner
#print axioms Packet.interval_box
#print axioms ShortReversal.spacing_one_alignment
#print axioms ShortReversal.spacing_two_certificate
#print axioms ShortReversal.shortest_run_iff
#print axioms ShortReversal.no_alternating_failures
#print axioms ShortReversal.alternating_failures_iff
#print axioms RankFloor.run_add
#print axioms RankFloor.odd_add
#print axioms RankFloor.odd_lower
#print axioms RankFloor.entry_count
#print axioms RankFloor.count_forces_delay
#print axioms RankFloor.floor_attained
#print axioms RankFloor.floor_lower
#print axioms RankFloor.delay_at_min
#print axioms RankFloor.block_bound
#print axioms RankFloor.frequency_bound
#print axioms MinimumRecord.last_exists
#print axioms MinimumRecord.LastCut.suffix
#print axioms MinimumRecord.LastCut.following
#print axioms MinimumRecord.path_bound
#print axioms MinimumRecord.above_cut
#print axioms MinimumRecord.Record.tail
#print axioms MinimumRecord.retain_record
#print axioms MinimumRecord.site_gap
#print axioms MinimumRecord.inner_gap

#print axioms VisitCost.compose
#print axioms VisitCost.weak_error
#print axioms VisitCost.price_gap
#print axioms VisitCost.suffix_error
#print axioms VisitCost.small_room
#print axioms VisitCost.Fits.trans
#print axioms VisitCost.fresh_fits
#print axioms VisitSites.no_short_entry
#print axioms VisitSites.at_end
#print axioms VisitSites.first_suffix
#print axioms VisitSites.entry_error
#print axioms VisitTransfer.first
#print axioms VisitTransfer.Past.extend
#print axioms VisitTransfer.Past.distinct
#print axioms VisitTransfer.record_cut
#print axioms VisitTransfer.floor_drop
#print axioms VisitTransfer.move
#print axioms VisitTransfer.Past.correction
#print axioms VisitTransfer.inner
#print axioms VisitTransfer.outer
#print axioms VisitTransfer.adjusted
#print axioms VisitTransfer.transfer
#print axioms VisitTransfer.same_window
#print axioms VisitTransfer.adjusted_count
#print axioms VisitCharge.charge
#print axioms VisitCharge.absorb
#print axioms VisitCharge.compressed

#print axioms FirstCancellation.parents
#print axioms FirstCancellation.evolve
#print axioms FirstCancellation.divide
#print axioms FirstCancellation.opposite
#print axioms FirstCancellation.outside
#print axioms FirstCancellation.at_four
#print axioms FirstCancellation.accumulated
#print axioms FirstCancellation.symmetric
#print axioms FirstCancellation.largest
#print axioms FirstCancellation.all_dates
#print axioms StrictLabel.small_hits
#print axioms StrictLabel.floor
#print axioms StrictLabel.high_clock
#print axioms StrictLabel.deadline
#print axioms StrictLabel.cut_strict
#print axioms StrictLabel.reached
#print axioms StrictLabel.every_start_iff
#print axioms StrictLabel.before_iff
#print axioms StrictLabel.strict_finite
#print axioms StrictLabel.first_word
#print axioms StrictLabel.candidates_iff
#print axioms FirstLoss.clear_above
#print axioms FirstLoss.clear_mono
#print axioms FirstLoss.success_transfer
#print axioms FirstLoss.all_iff
#print axioms FirstLoss.two_parents
#print axioms FirstLoss.loss_iff
#print axioms FirstLoss.affine_bound
#print axioms FirstLoss.new_bound
#print axioms FirstLoss.new_prefix
#print axioms FirstLoss.drop_iff
#print axioms FirstLoss.above_iff
#print axioms FirstLoss.first_loss
#print axioms FirstLoss.octave
#print axioms FirstLoss.octave_count
#print axioms PhaseCode.defect
#print axioms PhaseCode.unmarked
#print axioms PhaseCode.telescope
#print axioms PhaseCode.injective
#print axioms LossThreshold.last_crossing
#print axioms LossThreshold.at_peak
#print axioms LateEntries.monotone
#print axioms LateEntries.all_clocks
#print axioms LateEntries.convergence_iff
#print axioms LateEntries.scaled
#print axioms LateEntries.out_of_range
#print axioms LateEntries.height_only
#print axioms LateEntries.expand
#print axioms LateEntries.shifted
#print axioms PhaseChanges.extend
#print axioms PhaseChanges.unique
#print axioms PhaseChanges.move
#print axioms PhaseChanges.positions
#print axioms PhaseChanges.distance
#print axioms SignedEnergy.variance
#print axioms SignedEnergy.hidden
#print axioms SignedEnergy.flip
#print axioms SignedEnergy.noChange
#print axioms SignedEnergy.eliminate
#print axioms SignedEnergy.spacing
#print axioms IncomingWindow.budget
#print axioms IncomingWindow.earlier
#print axioms IncomingWindow.multiplier
#print axioms IncomingWindow.FirstLow.last
#print axioms IncomingWindow.FirstLow.noSkip
#print axioms IncomingWindow.combine
#print axioms IncomingWindow.remaining
#print axioms IncomingWindow.skip_impossible
#print axioms IncomingWindow.constants
#print axioms IncomingWindow.unique
#print axioms IncomingWindow.replace_last
#print axioms ReturnSlots.floor_lt
#print axioms ReturnSlots.through
#print axioms ReturnSlots.Slots.account
#print axioms ReturnSlots.select
#print axioms ReturnSlots.forty_seven
#print axioms PositiveSample.one_step
#print axioms PositiveSample.contracts
#print axioms PositiveSample.after
#print axioms PositiveSample.eventually_large
#print axioms PositiveSample.eventually_test
#print axioms PositiveSample.test_iff
#print axioms MovingBoundary.early
#print axioms MovingBoundary.order
#print axioms MovingBoundary.exact_date
#print axioms MovingBoundary.critical_date
#print axioms MovingBoundary.delay
#print axioms MovingBoundary.boundary

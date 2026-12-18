/-
# Audit: which axioms does each headline theorem rest on?

Run with `lake env lean Audit.lean`.

Every line should list only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — or none at all.
If `sorryAx` ever appears, a proof is incomplete.
-/
import YesAndBut

open YesAndBut

-- The diagonal engine
#print axioms lawvere
#print axioms cantor_prop
#print axioms no_inverter
#print axioms prop_not_fixed_point_free
#print axioms Three.neg_fixed_iff
#print axioms Three.notDefinitelyYes_fixed_point_free
#print axioms Four.neg_fixed_iff
#print axioms graded_neg_fixed_iff
#print axioms part_not_fixed_iff
#print axioms part_monotone_has_fixed_point
#print axioms monotone_test_cannot_see_bottom
#print axioms fixed_point_free_ne_const
#print axioms boolean_algebra_collapses

-- Turing, classic
#print axioms halting_undecidable
#print axioms no_two_valued_decider
#print axioms turing_diagonal
#print axioms every_clone_fools
#print axioms self_halting_undecidable
#print axioms halting_semidecidable
#print axioms looping_not_semidecidable
#print axioms wrong_set_undecidable
#print axioms clones_undecidable
#print axioms behavioural_property_undecidable
#print axioms exists_program_with_undecidable_halting_set

-- Turing, many-valued
#print axioms fuel_sound
#print axioms fuel_complete_in_limit
#print axioms guess_converges
#print axioms no_computable_runtime_bound
#print axioms must_stop_a_halter
#print axioms must_stop_a_looper
#print axioms no_best_decider
#print axioms forceStop_sound
#print axioms must_stop_innocent
#print axioms forceStop_kills_both
#print axioms many_valued_must_stop
#print axioms four_valued

-- Turing, total languages
#print axioms loopFree_total
#print axioms loopFree_primrec
#print axioms total_language_misses_a_function
#print axioms loopFree_misses_a_function
#print axioms supervised_computable
#print axioms watchdog_kills_a_total_function
#print axioms watchdog_kills_every_implementation

-- Turing, probabilistic
#print axioms randomized_no_better_than_coin
#print axioms score_cannot_separate
#print axioms score_band_contains_both
#print axioms pathology_score_imperfect
#print axioms finite_set_decidable
#print axioms average_case_decider
#print axioms no_uniform_family

-- Gödel I
#print axioms FormalSystem.decidable_of_complete
#print axioms FormalSystem.godel_first_true_but_unprovable
#print axioms recursively_inseparable
#print axioms FormalSystem.godel_rosser
#print axioms FormalSystem.incomplete
#print axioms FormalSystem.provability_undecidable
#print axioms Holes.everythingProvable_spec
#print axioms Holes.truth_consistent
#print axioms Holes.truth_complete
#print axioms Holes.truth_not_effective
#print axioms Holes.tiny_spec
#print axioms Holes.tiny_not_expressive

-- Gödel II
#print axioms ProvabilityLogic.lob
#print axioms ProvabilityLogic.godel_second
#print axioms ProvabilityLogic.godel_sentence_unprovable
#print axioms ProvabilityLogic.godel_sentence_unrefutable
#print axioms truthModel_no_diagonal

-- Zero and not
#print axioms ZeroAndNot.Formula.print_injective
#print axioms ZeroAndNot.godelNumber_injective
#print axioms ZeroAndNot.badPrint_not_injective
#print axioms ZeroAndNot.Untyped.every_operator_has_fixed_point
#print axioms ZeroAndNot.Untyped.no_bivalence

-- Escapes
#print axioms dense_linear_orders_complete
#print axioms algebraically_closed_fields_complete

-- Zero is the mirror
#print axioms neg_is_zero_minus
#print axioms int_neg_fixed_iff
#print axioms sign_neg_fixed_iff
#print axioms sign_neg_fixed_point_free_off_zero
#print axioms Three.toSign_neg
#print axioms Three.toSign_bijective
#print axioms Bool.toSign_ne_zero
#print axioms zero_pow_is_bool_not
#print axioms zero_pow_thrice
#print axioms zero_pow_primrec
#print axioms lean_not_is_arrow_into_false
#print axioms card_arrow_into_empty
#print axioms zero_pow_fixed_point_free
#print axioms not_ne_const_false
#print axioms everything_follows_if_not_is_const_false
#print axioms negation_named_zero_fixed_point_free

-- Growing systems
#print axioms stage_obstacle_caught_later
#print axioms no_absolutely_undecided_program
#print axioms growing_deciders_miss_a_looper
#print axioms re_exists_nat
#print axioms FormalSystem.growing_system_still_incomplete

-- Estimates of halting, and Chaitin
#print axioms re_exists_steps
#print axioms haltCountBy_computable
#print axioms haltCountBy_le_haltCount
#print axioms haltCountBy_mono
#print axioms haltCountBy_converges
#print axioms count_pins_down_halting
#print axioms exact_count_known_finitely_often
#print axioms haltCount_not_computable
#print axioms estimate_always_lags
#print axioms ceiling_touches_finitely_often
#print axioms error_bar_never_closes
#print axioms complexity_le
#print axioms complexity_injective
#print axioms finitely_many_simple
#print axioms exists_complex
#print axioms chaitin_incompleteness
#print axioms complexity_not_computable

-- Busy beavers and computers beyond Turing
#print axioms busyBeaver_decides
#print axioms busyBeaver_mono
#print axioms busyBeaver_outgrows
#print axioms busyBeaver_not_computable
#print axioms limitComputable_of_computable
#print axioms halting_limitComputable
#print axioms trial_and_error_beyond_turing
#print axioms haltCount_limitComputable
#print axioms limitDiagonal_not_limitComputable
#print axioms haltingOracle_not_partrec
#print axioms oracle_machines_extend_turing
#print axioms oracle_machines_beyond_turing

-- Zeta and the mirror
#print axioms zeta_at_zero
#print axioms zeta_mirror_fixed_iff
#print axioms zeta_zero_mirror
#print axioms riemannHypothesis_iff_zeros_on_mirror

-- Why ZFC cannot prove a busy beaver value; buildable machines
#print axioms ProvabilityLogic.unprovable_of_implies_con
#print axioms busyBeaver_proved_finitely_often
#print axioms FiniteMachine.halts_within_card
#print axioms FiniteMachine.decideHalts_correct
#print axioms FiniteMachine.card_memory
#print axioms FiniteMachine.counter_halts
#print axioms FiniteMachine.spinner_loops

-- What if the rules are wrong?
#print axioms ProvabilityLogic.contraction
#print axioms ContractionFreeLogic.lob_of_contraction
#print axioms ContractionFreeLogic.godel_second_of_contraction
#print axioms lukasiewicz_consistent
#print axioms lukasiewicz_proves_con
#print axioms lukasiewicz_has_godel_sentence
#print axioms lukasiewicz_no_contraction
#print axioms godel_second_needs_contraction
#print axioms Holes.glut_spec

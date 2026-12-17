module

import Ternary

/-! Kernel dependency audit of all public theorem declarations. -/

-- AffineCode.lean
#print axioms Ternary.ModBlock.iid_append
#print axioms Ternary.ModBlock.AffineCode.dist_law
#print axioms Ternary.ModBlock.AffineCode.compatible
#print axioms Ternary.ModBlock.AffineCode.split_distribution
#print axioms Ternary.ModBlock.AffineCode.tower
#print axioms Ternary.ModBlock.AffineCode.grouped_model
#print axioms Ternary.ModBlock.AffineCode.limits

-- Chain.lean
#print axioms Ternary.mi_step
#print axioms Ternary.cond_shear
#print axioms Ternary.SameInfo.translate
#print axioms Ternary.sum_steps

-- Conditioning.lean
#print axioms Ternary.push_sum
#print axioms Ternary.push_pos
#print axioms Ternary.H_eq
#print axioms Ternary.SameInfo.mass
#print axioms Ternary.SameInfo.H_eq
#print axioms Ternary.left_push
#print axioms Ternary.right_push
#print axioms Ternary.mi_push
#print axioms Ternary.Law.cond
#print axioms Ternary.cond_pos
#print axioms Ternary.cond_mul
#print axioms Ternary.cond_sum
#print axioms Ternary.condH_eq
#print axioms Ternary.left_cond
#print axioms Ternary.right_cond
#print axioms Ternary.cond_mi_eq
#print axioms Ternary.cond_subadditive
#print axioms Ternary.cond_mono

-- Estimates.lean
#print axioms Ternary.ent_nonneg
#print axioms Ternary.ent_le_card
#print axioms Ternary.cross_ent_lower
#print axioms Ternary.gibbs_estimates
#print axioms Ternary.many_full_blocks
#print axioms Ternary.averaged_score_bound

-- FiniteWords.lean
#print axioms Ternary.ModBlock.iid_law
#print axioms Ternary.ModBlock.iid_moment
#print axioms Ternary.ModBlock.AffineStep.joint_law
#print axioms Ternary.ModBlock.AffineStep.mass_law
#print axioms Ternary.ModBlock.AffineStep.mass_sum
#print axioms Ternary.ModBlock.AffineStep.joint_sum
#print axioms Ternary.ModBlock.AffineStep.local_bound
#print axioms Ternary.ModBlock.AffineStep.noise_law
#print axioms Ternary.ModBlock.AffineStep.mass_noise
#print axioms Ternary.ModBlock.AffineStep.joint_moment
#print axioms Ternary.ModBlock.AffineStep.grouped

-- Flattening.lean
#print axioms Ternary.push_pair
#print axioms Ternary.push_shear
#print axioms Ternary.push_fst
#print axioms Ternary.push_snd
#print axioms Ternary.gibbs_support_and_loss
#print axioms Ternary.ModBlock.gibbs_terminal
#print axioms Ternary.ModBlock.Control.finite
#print axioms Ternary.ModBlock.prime_real_pos
#print axioms Ternary.ModBlock.Control.uniform
#print axioms Ternary.ModBlock.affine_moment

-- Gibbs.lean
#print axioms Ternary.moment_pos
#print axioms Ternary.Law.tilt
#print axioms Ternary.tilt_pos
#print axioms Ternary.log_tilt
#print axioms Ternary.score_identity
#print axioms Ternary.score_le
#print axioms Ternary.score_le_ent
#print axioms Ternary.shear_sum
#print axioms Ternary.shear_right
#print axioms Ternary.shear_total
#print axioms Ternary.Law.shear
#print axioms Ternary.Law.convolve
#print axioms Ternary.gibbs_sum
#print axioms Ternary.gibbs_law
#print axioms Ternary.gibbs_support
#print axioms Ternary.gibbs_identity
#print axioms Ternary.gibbs_identity_base
#print axioms Ternary.gibbs_nonneg

-- Grouped.lean
#print axioms Ternary.ModBlock.heavy_charge
#print axioms Ternary.ModBlock.Component.bound
#print axioms Ternary.ModBlock.Grouped.bound
#print axioms Ternary.ModBlock.separated_charge

-- GroupedRate.lean
#print axioms Ternary.ModBlock.polynomial_loss
#print axioms Ternary.ModBlock.Tower.power_lower
#print axioms Ternary.ModBlock.Tower.eventual_upper
#print axioms Ternary.ModBlock.Grouped.log_gain
#print axioms Ternary.ModBlock.Tower.sigma_lower_of_grouped
#print axioms Ternary.ModBlock.Tower.sigma_of_grouped
#print axioms Ternary.ModBlock.Tower.root_limit
#print axioms Ternary.ModBlock.Tower.grouped_root_limit

-- Information.lean
#print axioms Ternary.Law.exists_pos
#print axioms Ternary.Law.le_one
#print axioms Ternary.Law.left
#print axioms Ternary.Law.right
#print axioms Ternary.Law.independent
#print axioms Ternary.left_pos
#print axioms Ternary.right_pos
#print axioms Ternary.joint_dominated
#print axioms Ternary.sum_left
#print axioms Ternary.sum_right
#print axioms Ternary.kl_bounds
#print axioms Ternary.mi_nonneg
#print axioms Ternary.mi_zero_iff
#print axioms Ternary.mi_ent

-- Mixtures.lean
#print axioms Ternary.mixture_of_permutations
#print axioms Ternary.moment_le_mass
#print axioms Ternary.moment_push_ge
#print axioms Ternary.moment_recombine
#print axioms Ternary.ModBlock.tower_of_mixtures

-- ModBlock.lean
#print axioms Ternary.ModBlock.low_self
#print axioms Ternary.ModBlock.low_add
#print axioms Ternary.ModBlock.block_add
#print axioms Ternary.ModBlock.low_split
#print axioms Ternary.ModBlock.low_decompose
#print axioms Ternary.ModBlock.low_joint
#print axioms Ternary.ModBlock.first_step
#print axioms Ternary.ModBlock.sum_step
#print axioms Ternary.ModBlock.two_chains

-- Peak.lean
#print axioms Ternary.peak_pos
#print axioms Ternary.peak_sandwich
#print axioms Ternary.peak_limit_of_moments
#print axioms Ternary.letter_moment_bounds
#print axioms Ternary.ModBlock.GroupedModel.limits

-- Prefix.lean
#print axioms Ternary.push_pos_iff
#print axioms Ternary.cond_pos_iff
#print axioms Ternary.condH_le_card
#print axioms Ternary.push_cond
#print axioms Ternary.push_id
#print axioms Ternary.push_subsingleton
#print axioms Ternary.H_subsingleton
#print axioms Ternary.ModBlock.prefixH_step
#print axioms Ternary.ModBlock.prefixH_step_rev
#print axioms Ternary.ModBlock.logMass_step
#print axioms Ternary.ModBlock.reference_support
#print axioms Ternary.ModBlock.potential_step
#print axioms Ternary.ModBlock.potential_antitone
#print axioms Ternary.ModBlock.info_step
#print axioms Ternary.ModBlock.info_nonneg
#print axioms Ternary.ModBlock.info_le
#print axioms Ternary.ModBlock.firstH_step
#print axioms Ternary.ModBlock.prefixH_zero
#print axioms Ternary.ModBlock.potential_zero
#print axioms Ternary.ModBlock.prefixH_end
#print axioms Ternary.ModBlock.info_end
#print axioms Ternary.ModBlock.potential_end

-- Rigidity.lean
#print axioms Ternary.Law.push
#print axioms Ternary.exists_distinct_of_ent_pos
#print axioms Ternary.mi_rigid_translation
#print axioms Ternary.unit_difference
#print axioms Ternary.constant_of_unit_period
#print axioms Ternary.ent_constant
#print axioms Ternary.exact_rigidity
#print axioms Ternary.law_compact
#print axioms Ternary.continuous_ent
#print axioms Ternary.continuous_left
#print axioms Ternary.continuous_right
#print axioms Ternary.continuous_push
#print axioms Ternary.continuous_shear
#print axioms Ternary.continuous_miExt
#print axioms Ternary.log_prime_pos
#print axioms Ternary.block_rigidity
#print axioms Ternary.block_rigidity_base

-- Tower.lean
#print axioms Ternary.push_push
#print axioms Ternary.push_equiv
#print axioms Ternary.moment_equiv
#print axioms Ternary.ModBlock.Tower.cond_restrict
#print axioms Ternary.ModBlock.Tower.regular
#print axioms Ternary.ModBlock.Tower.submultiplicative
#print axioms Ternary.ModBlock.Tower.subadditive
#print axioms Ternary.ModBlock.Tower.uniform_lower
#print axioms Ternary.ModBlock.Tower.rate_upper
#print axioms Ternary.ModBlock.Tower.bounded
#print axioms Ternary.ModBlock.Tower.sigma_le
#print axioms Ternary.ModBlock.Tower.sigma_eq
#print axioms Ternary.ModBlock.Tower.convergence
#print axioms Ternary.ModBlock.Tower.global
#print axioms Ternary.ModBlock.Tower.flattening
#print axioms Ternary.ModBlock.Tower.flattening_affine

-- Windows.lean
#print axioms Ternary.ModBlock.exists_control
#print axioms Ternary.ModBlock.Control.point
#print axioms Ternary.ModBlock.Control.step
#print axioms Ternary.ModBlock.sliding_sum
#print axioms Ternary.ModBlock.sliding_upper
#print axioms Ternary.ModBlock.Control.total

-- Correction.lean
#print axioms Ternary.Clock.order_four
#print axioms Ternary.Clock.same_multiplier
#print axioms Ternary.Clock.delta_spec
#print axioms Ternary.Clock.delta_bijective
#print axioms Ternary.Clock.unique_correction

-- Digits.lean
#print axioms Ternary.Words.low_spec
#print axioms Ternary.Words.split_low
#print axioms Ternary.Words.low_append
#print axioms Ternary.Words.high_congr
#print axioms Ternary.Words.high_append
#print axioms Ternary.Words.high_separation

-- Enumeration.lean
#print axioms Ternary.Shortcut.realize
#print axioms Ternary.Shortcut.enumeration
#print axioms Ternary.Shortcut.count_eq
#print axioms Ternary.Shortcut.length_le
#print axioms Ternary.Shortcut.periodic

-- Envelope.lean
#print axioms Ternary.ModBlock.envelope_affine

-- Loss.lean
#print axioms Ternary.Transcript.path_law
#print axioms Ternary.Transcript.accumulated_le
#print axioms Ternary.Transcript.deviation_control
#print axioms Ternary.Transcript.mean_charge
#print axioms Ternary.Transcript.accumulated_charge
#print axioms Ternary.Transcript.correction_bound

-- Mean.lean
#print axioms Ternary.Shortcut.sum_fits
#print axioms Ternary.Shortcut.codes_sum
#print axioms Ternary.Shortcut.mean
#print axioms Ternary.Shortcut.mass
#print axioms Ternary.Shortcut.exists_large

-- Paths.lean
#print axioms Ternary.Words.Path.odd
#print axioms Ternary.Words.Path.valid
#print axioms Ternary.Words.Path.append
#print axioms Ternary.Words.Path.affine
#print axioms Ternary.Words.Path.unique_source
#print axioms Ternary.Words.Path.unique_word
#print axioms Ternary.Words.residue_iff
#print axioms Ternary.Words.Path.residue_eq
#print axioms Ternary.Words.path_of_modEq
#print axioms Ternary.Words.path_iff

-- Pruned.lean
#print axioms Ternary.Shortcut.extended.fits
#print axioms Ternary.Shortcut.padded_trit
#print axioms Ternary.Shortcut.realize_pruned
#print axioms Ternary.Shortcut.pruned_lower
#print axioms Ternary.Shortcut.pruned_le_full
#print axioms Ternary.Shortcut.odd_of_full
#print axioms Ternary.Shortcut.fixed_lower

-- Shortcut.lean
#print axioms Ternary.Shortcut.mem_codes
#print axioms Ternary.Shortcut.word_mem
#print axioms Ternary.Shortcut.word_length
#print axioms Ternary.Shortcut.word_affine
#print axioms Ternary.Shortcut.word_residue
#print axioms Ternary.Shortcut.word_inj
#print axioms Ternary.Shortcut.mem_pre
#print axioms Ternary.Shortcut.pre_pos

-- Syracuse.lean
#print axioms Ternary.Syracuse.length_letters
#print axioms Ternary.Syracuse.valid_letters
#print axioms Ternary.Syracuse.sum_letters
#print axioms Ternary.Syracuse.letters_injective
#print axioms Ternary.Syracuse.letters_append
#print axioms Ternary.Syracuse.separated
#print axioms Ternary.Syracuse.limits

-- Transcript.lean
#print axioms Ternary.Transcript.frozen
#print axioms Ternary.Transcript.nonneg
#print axioms Ternary.Transcript.monotone
#print axioms Ternary.Transcript.weight_div
#print axioms Ternary.Transcript.mass_le
#print axioms Ternary.Transcript.le_first
#print axioms Ternary.Transcript.le_second
#print axioms Ternary.Transcript.reciprocal
#print axioms Ternary.Transcript.count_pointwise
#print axioms Ternary.Transcript.count_fraction

-- Words.lean
#print axioms Ternary.Words.valid_cons
#print axioms Ternary.Words.num_nil
#print axioms Ternary.Words.num_cons
#print axioms Ternary.Words.num_append
#print axioms Ternary.Words.odd_num_cons
#print axioms Ternary.Words.num_injective
#print axioms Ternary.Words.num_lt
#print axioms Ternary.Words.num_lt_mod
#print axioms Ternary.Words.unit_two
#print axioms Ternary.Words.residue_clear
#print axioms Ternary.Words.separation

-- Affordable.lean
#print axioms Ternary.Discount.affordable

-- Alternating.lean
#print axioms Ternary.Alternating.dy_mul
#print axioms Ternary.Alternating.dy_add
#print axioms Ternary.Alternating.concat
#print axioms Ternary.Alternating.padded_valid
#print axioms Ternary.Alternating.padded_length
#print axioms Ternary.Alternating.padded_sum
#print axioms Ternary.Alternating.pad_difference
#print axioms Ternary.Alternating.slot_difference
#print axioms Ternary.Alternating.fixed_difference
#print axioms Ternary.Alternating.stream_bound

-- Assemble.lean
#print axioms Ternary.Clock.Alphabet.build_valid
#print axioms Ternary.Clock.Alphabet.build_length
#print axioms Ternary.Clock.Alphabet.build_sum
#print axioms Ternary.Clock.Alphabet.build_zero
#print axioms Ternary.Clock.Alphabet.build_push
#print axioms Ternary.Clock.Alphabet.build_head
#print axioms Ternary.Clock.Alphabet.recover_inputs
#print axioms Ternary.Clock.Alphabet.build_row
#print axioms Ternary.Clock.Alphabet.build_column
#print axioms Ternary.Clock.Alphabet.packet_add
#print axioms Ternary.Clock.Alphabet.build_add
#print axioms Ternary.Clock.Alphabet.quotient_add

-- BlockCount.lean
#print axioms Ternary.Clock.Alphabet.winners_iff
#print axioms Ternary.Clock.Alphabet.inject_winners
#print axioms Ternary.Clock.Alphabet.count_one
#print axioms Ternary.Clock.Alphabet.count_units

-- Discount.lean
#print axioms Ternary.Discount.one_step

-- Extrema.lean
#print axioms Ternary.IntegerTree.attained
#print axioms Ternary.IntegerTree.least
#print axioms Ternary.IntegerTree.greatest
#print axioms Ternary.IntegerTree.root_limit
#print axioms Ternary.IntegerTree.Upper.signed
#print axioms Ternary.IntegerTree.Upper.squeeze

-- FrozenDigits.lean
#print axioms Ternary.Alternating.previous
#print axioms Ternary.Alternating.trial_same
#print axioms Ternary.Alternating.hits_zero
#print axioms Ternary.Alternating.hits_anti
#print axioms Ternary.Alternating.hits_pair
#print axioms Ternary.Alternating.frozen_product

-- Geometric.lean
#print axioms Ternary.Syracuse.Geometric.normalizer_bounds
#print axioms Ternary.Syracuse.Geometric.weights_law
#print axioms Ternary.Syracuse.Geometric.mass_law
#print axioms Ternary.Syracuse.Geometric.tower
#print axioms Ternary.Syracuse.Geometric.mu_law
#print axioms Ternary.Syracuse.Geometric.weights_le
#print axioms Ternary.Syracuse.Geometric.weights_ge
#print axioms Ternary.Syracuse.Geometric.mass_ge
#print axioms Ternary.Syracuse.Geometric.input_moment
#print axioms Ternary.Syracuse.Geometric.letter_exp
#print axioms Ternary.Syracuse.Geometric.product_exp
#print axioms Ternary.Syracuse.Geometric.tail_mass

-- GeometricCount.lean
#print axioms Ternary.Shortcut.letters_cover
#print axioms Ternary.Shortcut.pre_count
#print axioms Ternary.Shortcut.words_fiber
#print axioms Ternary.Shortcut.counted_weight
#print axioms Ternary.Shortcut.pre_bound
#print axioms Ternary.Shortcut.uniform_upper

-- GeometricEnvelope.lean
#print axioms Ternary.Syracuse.Geometric.good_zero
#print axioms Ternary.Syracuse.Geometric.rate_le
#print axioms Ternary.Syracuse.Geometric.exponent_bounds
#print axioms Ternary.Syracuse.Geometric.good_mono
#print axioms Ternary.Syracuse.Geometric.good_of_lt
#print axioms Ternary.Syracuse.Geometric.whole
#print axioms Ternary.Syracuse.Geometric.windows
#print axioms Ternary.Syracuse.Geometric.fresh_gain

-- GeometricGrouping.lean
#print axioms Ternary.Syracuse.Geometric.tag_tail
#print axioms Ternary.Syracuse.Geometric.short_tag
#print axioms Ternary.Syracuse.Geometric.separated_row
#print axioms Ternary.Syracuse.Geometric.tag_mass
#print axioms Ternary.Syracuse.Geometric.tag_charge
#print axioms Ternary.Syracuse.Geometric.component
#print axioms Ternary.Syracuse.Geometric.joint_recombine
#print axioms Ternary.Syracuse.Geometric.grouped

-- GeometricLaw.lean
#print axioms Ternary.Syracuse.Geometric.letter_total
#print axioms Ternary.Syracuse.Geometric.forget_injective
#print axioms Ternary.Syracuse.Geometric.wordMass_nonneg
#print axioms Ternary.Syracuse.Geometric.wordMass_le
#print axioms Ternary.Syracuse.Geometric.box_exists
#print axioms Ternary.Syracuse.Geometric.partial_mass_le
#print axioms Ternary.Syracuse.Geometric.wordMass_summable
#print axioms Ternary.Syracuse.Geometric.wordMass_total
#print axioms Ternary.Syracuse.Geometric.atom_summable
#print axioms Ternary.Syracuse.Geometric.fullLaw_law
#print axioms Ternary.Syracuse.Geometric.fullLaw_le
#print axioms Ternary.Syracuse.Geometric.full_peak_bound
#print axioms Ternary.Syracuse.Geometric.full_peak_limit
#print axioms Ternary.Syracuse.Geometric.full_moment_limit

-- GeometricPeak.lean
#print axioms Ternary.Syracuse.Geometric.cut_bound
#print axioms Ternary.Syracuse.Geometric.improved_cuts
#print axioms Ternary.Syracuse.Geometric.improve
#print axioms Ternary.Syracuse.Geometric.exponent_eq
#print axioms Ternary.Syracuse.Geometric.peak_bound
#print axioms Ternary.Syracuse.Geometric.peak_all

-- Growth.lean
#print axioms Ternary.Shortcut.pruned_card_mono
#print axioms Ternary.Shortcut.Growth.neighbor
#print axioms Ternary.Shortcut.Growth.modal
#print axioms Ternary.Shortcut.Growth.central
#print axioms Ternary.Shortcut.Growth.weighted_lower
#print axioms Ternary.Shortcut.Growth.alphabet_lower
#print axioms Ternary.Shortcut.Growth.absorb_polynomial
#print axioms Ternary.Shortcut.Growth.alphabet_large
#print axioms Ternary.Shortcut.Growth.alphabet_gain
#print axioms Ternary.Shortcut.Growth.interpolate
#print axioms Ternary.Shortcut.uniform_lower_of_blocks

-- IntegerRates.lean
#print axioms Ternary.IntegerTree.cast_iterate
#print axioms Ternary.IntegerTree.nonneg_source
#print axioms Ternary.IntegerTree.cast_count
#print axioms Ternary.IntegerTree.representative
#print axioms Ternary.IntegerTree.uniform_lower
#print axioms Ternary.IntegerTree.pruned_le

-- IntegerTree.lean
#print axioms Ternary.IntegerTree.one_bound
#print axioms Ternary.IntegerTree.bound
#print axioms Ternary.IntegerTree.mem_pre
#print axioms Ternary.IntegerTree.mem_pruned
#print axioms Ternary.IntegerTree.odds_le
#print axioms Ternary.IntegerTree.translate
#print axioms Ternary.IntegerTree.lift_endpoint
#print axioms Ternary.IntegerTree.lift_inverse
#print axioms Ternary.IntegerTree.lift_unit
#print axioms Ternary.IntegerTree.periodic

-- Labels.lean
#print axioms Ternary.Clock.Alphabet.local_add
#print axioms Ternary.Clock.Alphabet.cut_next
#print axioms Ternary.Clock.Alphabet.cut_self
#print axioms Ternary.Clock.Alphabet.digit_add
#print axioms Ternary.Clock.Alphabet.label_split
#print axioms Ternary.Clock.Alphabet.live_next

-- LeafCap.lean
#print axioms Ternary.Clock.Alphabet.residue_of_extended
#print axioms Ternary.Clock.Alphabet.leaf_cap

-- LeafRecursion.lean
#print axioms ApplegateLagarias.leaves_eq
#print axioms ApplegateLagarias.periodTotals_eq
#print axioms ApplegateLagarias.conjecture_C_by_leaves

-- LiveTree.lean
#print axioms Ternary.Clock.Alphabet.fee_miss
#print axioms Ternary.Clock.Alphabet.time_snoc
#print axioms Ternary.Clock.Alphabet.split_tree
#print axioms Ternary.Clock.Alphabet.unit_tree

-- Packet.lean
#print axioms Ternary.Clock.width_pos
#print axioms Ternary.Clock.zero_fee
#print axioms Ternary.Clock.second_pos
#print axioms Ternary.Clock.second_sum
#print axioms Ternary.Clock.fee_le
#print axioms Ternary.Clock.Alphabet.packet_valid
#print axioms Ternary.Clock.Alphabet.packet_length
#print axioms Ternary.Clock.Alphabet.packet_total
#print axioms Ternary.Clock.Alphabet.packet_num
#print axioms Ternary.Clock.Alphabet.recover

-- Rectangle.lean
#print axioms Ternary.Discount.part_card
#print axioms Ternary.Discount.parts
#print axioms Ternary.Discount.iterate

-- Residual.lean
#print axioms Ternary.Clock.extended_iff
#print axioms Ternary.Clock.gap_quotient
#print axioms Ternary.Clock.gap_append
#print axioms Ternary.Clock.extended_append_iff
#print axioms Ternary.Clock.Alphabet.packet_gap_dvd
#print axioms Ternary.Clock.Alphabet.packet_gap_shift

-- Results.lean
#print axioms Ternary.Shortcut.finite_block_lower
#print axioms Ternary.IntegerTree.full_set
#print axioms Ternary.IntegerTree.pruned_set
#print axioms Ternary.IntegerTree.finite_fibres
#print axioms Ternary.IntegerTree.uniform_growth
#print axioms Ternary.IntegerTree.uniform_roots
#print axioms Ternary.IntegerTree.conjecture_B
#print axioms Ternary.IntegerTree.conjecture_C

-- Rows.lean
#print axioms Ternary.Syracuse.Rows.row_law
#print axioms Ternary.Syracuse.Rows.row_mul
#print axioms Ternary.Syracuse.Rows.row_support
#print axioms Ternary.Syracuse.Rows.moment_injective_support
#print axioms Ternary.Syracuse.Rows.row_charge
#print axioms Ternary.Syracuse.Rows.mix_law
#print axioms Ternary.Syracuse.Rows.mix_moment
#print axioms Ternary.Syracuse.Rows.mix_convolution
#print axioms Ternary.Syracuse.Rows.recombine
#print axioms Ternary.Syracuse.Rows.total_charge

-- ScheduledCode.lean
#print axioms Ternary.ModBlock.ScheduledCode.uniform_law
#print axioms Ternary.ModBlock.ScheduledCode.law
#print axioms Ternary.ModBlock.ScheduledCode.low_low
#print axioms Ternary.ModBlock.ScheduledCode.Cut.prefix_eq
#print axioms Ternary.ModBlock.ScheduledCode.Cut.marginal
#print axioms Ternary.ModBlock.ScheduledCode.Cut.joint
#print axioms Ternary.ModBlock.ScheduledCode.Cut.conditional_moment
#print axioms Ternary.ModBlock.ScheduledCode.project

-- ScheduleEnvelope.lean
#print axioms Ternary.ModBlock.ScheduledCode.good_zero
#print axioms Ternary.ModBlock.ScheduledCode.rates_nonempty
#print axioms Ternary.ModBlock.ScheduledCode.rate_le
#print axioms Ternary.ModBlock.ScheduledCode.exponent_le
#print axioms Ternary.ModBlock.ScheduledCode.good_of_lt
#print axioms Ternary.ModBlock.ScheduledCode.whole
#print axioms Ternary.ModBlock.ScheduledCode.windows
#print axioms Ternary.ModBlock.ScheduledCode.fresh_gain

-- ScheduleGain.lean
#print axioms Ternary.ModBlock.ScheduledCode.Cut.log_bound
#print axioms Ternary.ModBlock.ScheduledCode.improving_cuts
#print axioms Ternary.ModBlock.ScheduledCode.shorten
#print axioms Ternary.ModBlock.ScheduledCode.improve
#print axioms Ternary.ModBlock.ScheduledCode.good_mono
#print axioms Ternary.ModBlock.ScheduledCode.exponent_eq

-- SchedulePeak.lean
#print axioms Ternary.ModBlock.ScheduledCode.moment_bound
#print axioms Ternary.ModBlock.ScheduledCode.peak_bound
#print axioms Ternary.ModBlock.ScheduledCode.dist_eq_count
#print axioms Ternary.ModBlock.ScheduledCode.count_bound

-- ScheduleSplit.lean
#print axioms Ternary.ModBlock.ScheduledCode.injective_moment
#print axioms Ternary.ModBlock.ScheduledCode.input_moment
#print axioms Ternary.ModBlock.ScheduledCode.combined_bound
#print axioms Ternary.ModBlock.ScheduledCode.Cut.output
#print axioms Ternary.ModBlock.ScheduledCode.Cut.moment_estimate

-- ScheduleWindows.lean
#print axioms Ternary.ModBlock.ScheduledCode.block_in_block
#print axioms Ternary.ModBlock.ScheduledCode.block_low
#print axioms Ternary.ModBlock.ScheduledCode.cond_project
#print axioms Ternary.ModBlock.ScheduledCode.window

-- Statement.lean
#print axioms ApplegateLagarias.step_eq
#print axioms ApplegateLagarias.finite
#print axioms ApplegateLagarias.totals_eq
#print axioms ApplegateLagarias.extrema_attained
#print axioms ApplegateLagarias.uniform
#print axioms ApplegateLagarias.conjecture_B
#print axioms ApplegateLagarias.conjecture_C

-- Tile.lean
#print axioms Ternary.Clock.valid_append
#print axioms Ternary.Clock.Tile.pack_succ
#print axioms Ternary.Clock.Tile.pack_append
#print axioms Ternary.Clock.Tile.pack_valid
#print axioms Ternary.Clock.Tile.pack_length
#print axioms Ternary.Clock.Tile.pack_total
#print axioms Ternary.Clock.Tile.time_bound
#print axioms Ternary.Clock.Tile.pack_injective
#print axioms Ternary.Clock.Tile.pack_separated

-- TileSchedule.lean
#print axioms Ternary.Clock.Tile.offset_injective

-- Trial.lean
#print axioms Ternary.Clock.repair_spec
#print axioms Ternary.Clock.repair_zero
#print axioms Ternary.Clock.Alphabet.correct
#print axioms Ternary.Clock.Alphabet.repair_correct

-- Uniform.lean
#print axioms Ternary.Shortcut.uniform_growth_of_blocks
#print axioms Ternary.Shortcut.uniform_roots_of_blocks
#print axioms Ternary.Shortcut.pre_of_three_dvd
#print axioms Ternary.Shortcut.pruned_of_three_dvd
#print axioms Ternary.Shortcut.pre_le_maxCount
#print axioms Ternary.Shortcut.mean_le_maxCount
#print axioms Ternary.Shortcut.maxCount_root_limit

-- UniformLower.lean
#print axioms Ternary.Clock.positive_words
#print axioms Ternary.Clock.block_bound
#print axioms Ternary.Shortcut.uniform_pruned_lower

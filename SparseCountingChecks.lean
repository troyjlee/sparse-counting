import SparseCounting

/-!
# Axiom checks

Each guard fails if the reported dependencies change. This file covers all
named theorems in the library.
-/

/-- info: 'SparseCounting.split_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.split_decode

/-- info: 'SparseCounting.split_decode_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.split_decode_mod

/-- info: 'SparseCounting.Plan.decode_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.decode_sum

/-- info: 'SparseCounting.Plan.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.decode_encode

/-- info: 'SparseCounting.Plan.decode_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.decode_add

/-- info: 'SparseCounting.Plan.decode_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.decode_residue

/-- info: 'SparseCounting.digit_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.digit_sum

/-- info: 'SparseCounting.choose_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.choose_digit

/-- info: 'SparseCounting.coeff_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.coeff_digit

/-- info: 'SparseCounting.promoted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.promoted_eq

/-- info: 'SparseCounting.low_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.low_coeff

/-- info: 'SparseCounting.high_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.high_coeff

/-- info: 'SparseCounting.selection_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.selection_bounds

/-- info: 'SparseCounting.bounded_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.bounded_profiles

/-- info: 'SparseCounting.selection_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.selection_count

/-- info: 'SparseCounting.interval_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.interval_unique

/-- info: 'SparseCounting.bit_and' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.bit_and

/-- info: 'SparseCounting.Table.read_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.read_correct

/-- info: 'SparseCounting.Table.read_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.read_eq_sum

/-- info: 'SparseCounting.Table.rank_onAnd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.rank_onAnd_le

/-- info: 'SparseCounting.failures_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.failures_eq

/-- info: 'SparseCounting.fixing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.fixing

/-- info: 'SparseCounting.count_to_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.count_to_matrix

/-- info: 'SparseCounting.Sparse.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.mono

/-- info: 'SparseCounting.Sparse.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.congr

/-- info: 'SparseCounting.Sparse.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.zero

/-- info: 'SparseCounting.Sparse.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.const

/-- info: 'SparseCounting.Sparse.coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.coord

/-- info: 'SparseCounting.Sparse.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.add

/-- info: 'SparseCounting.Sparse.monomial_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.monomial_union

/-- info: 'SparseCounting.Sparse.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.mul

/-- info: 'SparseCounting.Sparse.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.sum

/-- info: 'SparseCounting.Sparse.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.prod

/-- info: 'SparseCounting.choose_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.choose_step

/-- info: 'SparseCounting.sparse_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sparse_choose

/-- info: 'SparseCounting.expand_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.expand_factor

/-- info: 'SparseCounting.mem_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mem_profiles

/-- info: 'SparseCounting.expand_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.expand_coeff

/-- info: 'SparseCounting.weighted_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.weighted_budget

/-- info: 'SparseCounting.sparse_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sparse_profile

/-- info: 'SparseCounting.sparse_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sparse_coeff

/-- info: 'SparseCounting.promotion_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.promotion_bounds

/-- info: 'SparseCounting.factor_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.factor_count

/-- info: 'SparseCounting.budget_superadd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.budget_superadd

/-- info: 'SparseCounting.budget_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.budget_step

/-- info: 'SparseCounting.block_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.block_charge

/-- info: 'SparseCounting.charge_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.charge_reserve

/-- info: 'SparseCounting.budget_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.budget_le

/-- info: 'SparseCounting.wire_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.wire_le

/-- info: 'SparseCounting.sparse_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sparse_wire

/-- info: 'SparseCounting.leaf_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.leaf_digits

/-- info: 'SparseCounting.sparse_promoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sparse_promoted

/-- info: 'SparseCounting.low_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.low_digits

/-- info: 'SparseCounting.high_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.high_digits

/-- info: 'SparseCounting.half_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.half_lt

/-- info: 'SparseCounting.blocks_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.blocks_le

/-- info: 'SparseCounting.blocks_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.blocks_mul

/-- info: 'SparseCounting.Layout.dyadic_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.dyadic_total

/-- info: 'SparseCounting.Layout.dyadic_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.dyadic_decode

/-- info: 'SparseCounting.high_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.high_bound

/-- info: 'SparseCounting.low_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.low_bound

/-- info: 'SparseCounting.Layout.valid_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.valid_leaf

/-- info: 'SparseCounting.Layout.valid_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.valid_split

/-- info: 'SparseCounting.Layout.valid_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.valid_dyadic

/-- info: 'SparseCounting.Layout.exact_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.exact_digit

/-- info: 'SparseCounting.Layout.decode_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.decode_values

/-- info: 'SparseCounting.Sparse.pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.pow

/-- info: 'SparseCounting.add_one_term' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.add_one_term

/-- info: 'SparseCounting.Sparse.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.test

/-- info: 'SparseCounting.next_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.next_residue

/-- info: 'SparseCounting.residue_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.residue_indicator

/-- info: 'SparseCounting.Layout.exact_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.exact_residue

/-- info: 'SparseCounting.Table.ofTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.ofTerms

/-- info: 'SparseCounting.Table.pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.pack

/-- info: 'SparseCounting.Table.tuple_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.tuple_bound

/-- info: 'SparseCounting.Table.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.lookup

/-- info: 'SparseCounting.padding_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.padding_weight

/-- info: 'SparseCounting.liftWindow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.liftWindow_eq

/-- info: 'SparseCounting.Layout.window_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.window_table

/-- info: 'SparseCounting.monomial_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.monomial_image

/-- info: 'SparseCounting.Table.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.compose

/-- info: 'SparseCounting.Layout.sample_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.sample_table

/-- info: 'SparseCounting.failures_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.failures_pair

/-- info: 'SparseCounting.Layout.sample_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.sample_distribution

/-- info: 'SparseCounting.Predicts.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Predicts.mono

/-- info: 'SparseCounting.exact_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.exact_base

/-- info: 'SparseCounting.WindowsAt.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.WindowsAt.step

/-- info: 'SparseCounting.sample_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sample_shrink

/-- info: 'SparseCounting.step_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.step_cost

/-- info: 'SparseCounting.count_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.count_of_windows

/-- info: 'SparseCounting.Predicts.to_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Predicts.to_matrix

/-- info: 'SparseCounting.Plan.node_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.node_width

/-- info: 'SparseCounting.Plan.node_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.node_multiplicity

/-- info: 'SparseCounting.Layout.width_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.width_bound

/-- info: 'SparseCounting.Layout.label_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.label_count

/-- info: 'SparseCounting.reads_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.reads_cost

/-- info: 'SparseCounting.reads_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.reads_cover

/-- info: 'SparseCounting.sqrt_le_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sqrt_le_twice

/-- info: 'SparseCounting.reads_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.reads_total

/-- info: 'SparseCounting.CenteredAt.windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.CenteredAt.windows

/-- info: 'SparseCounting.count_of_centers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.count_of_centers

/-- info: 'SparseCounting.rootSize_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rootSize_pos

/-- info: 'SparseCounting.rootSize_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rootSize_split

/-- info: 'SparseCounting.Plan.sigma_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.sigma_nonneg

/-- info: 'SparseCounting.Plan.label_main' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Plan.label_main

/-- info: 'SparseCounting.Plan.label_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.label_le

/-- info: 'SparseCounting.Plan.labelWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.labelWeight_le

/-- info: 'SparseCounting.Plan.sideMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.sideMass_nonneg

/-- info: 'SparseCounting.Plan.mass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.mass_eq

/-- info: 'SparseCounting.Plan.node_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.node_mass

/-- info: 'SparseCounting.root16_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.root16_nonneg

/-- info: 'SparseCounting.root16_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.root16_pow

/-- info: 'SparseCounting.root16_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.root16_ge_one

/-- info: 'SparseCounting.root16_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.root16_two

/-- info: 'SparseCounting.cutoff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.cutoff_le

/-- info: 'SparseCounting.promotion_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.promotion_le

/-- info: 'SparseCounting.rootSize_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rootSize_lower

/-- info: 'SparseCounting.scaleTerm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.scaleTerm_nonneg

/-- info: 'SparseCounting.scaleTerm_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.scaleTerm_summable

/-- info: 'SparseCounting.scaleConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.scaleConstant_nonneg

/-- info: 'SparseCounting.scale_increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.scale_increase

/-- info: 'SparseCounting.Layout.main_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.main_lower

/-- info: 'SparseCounting.Layout.mass_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.mass_step

/-- info: 'SparseCounting.Layout.mass_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.mass_partial

/-- info: 'SparseCounting.Layout.mass_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.mass_excess

/-- info: 'SparseCounting.Layout.mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.mass_bound

/-- info: 'SparseCounting.Layout.scale_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.scale_bounds

/-- info: 'SparseCounting.CenteredMGF.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.CenteredMGF.congr

/-- info: 'SparseCounting.CenteredMGF.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.CenteredMGF.mono

/-- info: 'SparseCounting.CenteredMGF.mgf_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.CenteredMGF.mgf_bound

/-- info: 'SparseCounting.CenteredMGF.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.CenteredMGF.tail

/-- info: 'SparseCounting.CenteredMGF.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.CenteredMGF.integrable

/-- info: 'SparseCounting.CenteredMGF.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.CenteredMGF.bounded

/-- info: 'SparseCounting.CenteredMGF.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.CenteredMGF.sub

/-- info: 'SparseCounting.CenteredMGF.add_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.CenteredMGF.add_indep

/-- info: 'SparseCounting.CenteredMGF.partial_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.CenteredMGF.partial_sum

/-- info: 'SparseCounting.row_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.row_indep

/-- info: 'SparseCounting.blockScale_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.blockScale_nonneg

/-- info: 'SparseCounting.Plan.node_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.node_sigma

/-- info: 'SparseCounting.contribution_mgf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.contribution_mgf

/-- info: 'SparseCounting.bit_sum_mgf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.bit_sum_mgf

/-- info: 'SparseCounting.Layout.split_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.split_entry

/-- info: 'SparseCounting.Layout.leaf_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.leaf_scales

/-- info: 'SparseCounting.Layout.partial_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.partial_scales

/-- info: 'SparseCounting.Layout.partial_mgf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.partial_mgf

/-- info: 'SparseCounting.Layout.split_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.split_scales

/-- info: 'SparseCounting.Layout.dyadic_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.dyadic_scales

/-- info: 'SparseCounting.indep_append_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.indep_append_zero

/-- info: 'SparseCounting.padding_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.padding_indep

/-- info: 'SparseCounting.Layout.padded_mgf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.padded_mgf

/-- info: 'SparseCounting.exp_pair_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.exp_pair_lower

/-- info: 'SparseCounting.second_moment_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.second_moment_bound

/-- info: 'SparseCounting.CenteredMGF.variance_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.CenteredMGF.variance_bound

/-- info: 'SparseCounting.Layout.sigma_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.sigma_pos

/-- info: 'SparseCounting.Layout.lemma_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.lemma_four

/-- info: 'SparseCounting.Plan.radius_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.radius_nonneg

/-- info: 'SparseCounting.sample_sqrt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sample_sqrt_le

/-- info: 'SparseCounting.Plan.radius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.radius_le

/-- info: 'SparseCounting.root_padding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.root_padding

/-- info: 'SparseCounting.rootSize_padding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rootSize_padding

/-- info: 'SparseCounting.Layout.radius_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.radius_sum

/-- info: 'SparseCounting.Covers.centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Covers.centered

/-- info: 'SparseCounting.count_of_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.count_of_coverage

/-- info: 'SparseCounting.flag_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.flag_true

/-- info: 'SparseCounting.flag_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.flag_false

/-- info: 'SparseCounting.flag_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.flag_nonneg

/-- info: 'SparseCounting.avg_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.avg_mul

/-- info: 'SparseCounting.avg_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.avg_sum

/-- info: 'SparseCounting.avg_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.avg_equiv

/-- info: 'SparseCounting.chance_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_nonneg

/-- info: 'SparseCounting.chance_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_mono

/-- info: 'SparseCounting.chance_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_union

/-- info: 'SparseCounting.chance_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_exists

/-- info: 'SparseCounting.avg_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.avg_const

/-- info: 'SparseCounting.chance_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_le_one

/-- info: 'SparseCounting.chance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_spec

/-- info: 'SparseCounting.chance_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_fst

/-- info: 'SparseCounting.chance_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_snd

/-- info: 'SparseCounting.event_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.event_atoms

/-- info: 'SparseCounting.tally_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.tally_sum

/-- info: 'SparseCounting.freq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.freq_nonneg

/-- info: 'SparseCounting.freq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.freq_le

/-- info: 'SparseCounting.tally_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.tally_univ

/-- info: 'SparseCounting.freq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.freq_sum

/-- info: 'SparseCounting.bitLaw_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.bitLaw_atom

/-- info: 'SparseCounting.likelihood_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.likelihood_nonneg

/-- info: 'SparseCounting.product_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.product_atom

/-- info: 'SparseCounting.product_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.product_event

/-- info: 'SparseCounting.swap_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.swap_agrees

/-- info: 'SparseCounting.swap_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.swap_count

/-- info: 'SparseCounting.permMass_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.permMass_insert

/-- info: 'SparseCounting.removal_color' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.removal_color

/-- info: 'SparseCounting.permMass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.permMass_bound

/-- info: 'SparseCounting.permMass_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.permMass_half

/-- info: 'SparseCounting.chance_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_comp

/-- info: 'SparseCounting.law_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.law_comp

/-- info: 'SparseCounting.cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.cylinder

/-- info: 'SparseCounting.permutation_domination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.permutation_domination

/-- info: 'SparseCounting.quarter_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.quarter_mul

/-- info: 'SparseCounting.sum_quarters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sum_quarters

/-- info: 'SparseCounting.padding_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.padding_perm

/-- info: 'SparseCounting.Layout.perm_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.perm_observation

/-- info: 'SparseCounting.Layout.block_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.block_support

/-- info: 'SparseCounting.Layout.split_quartered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.split_quartered

/-- info: 'SparseCounting.Layout.dyadic_quartered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.dyadic_quartered

/-- info: 'SparseCounting.center_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.center_sum

/-- info: 'SparseCounting.component_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.component_tail

/-- info: 'SparseCounting.Layout.Quartered.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.Quartered.tail

/-- info: 'SparseCounting.Layout.permutation_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.permutation_tail

/-- info: 'SparseCounting.affinity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.affinity_nonneg

/-- info: 'SparseCounting.affinity_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.affinity_pow

/-- info: 'SparseCounting.sample_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sample_atom

/-- info: 'SparseCounting.sample_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sample_event

/-- info: 'SparseCounting.weight_sampleWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.weight_sampleWord

/-- info: 'SparseCounting.freq_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.freq_weight

/-- info: 'SparseCounting.freq_sampleWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.freq_sampleWord

/-- info: 'SparseCounting.affinity_sampleWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.affinity_sampleWord

/-- info: 'SparseCounting.freq_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.freq_other

/-- info: 'SparseCounting.freq_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.freq_lt_one

/-- info: 'SparseCounting.bit_likelihood_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.bit_likelihood_bound

/-- info: 'SparseCounting.likelihood_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.likelihood_mono

/-- info: 'SparseCounting.sample_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sample_side

/-- info: 'SparseCounting.sample_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sample_tail

/-- info: 'SparseCounting.tilted_am_gm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.tilted_am_gm

/-- info: 'SparseCounting.centered_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.centered_sum_bound

/-- info: 'SparseCounting.affinity_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.affinity_center

/-- info: 'SparseCounting.shift_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.shift_inequality

/-- info: 'SparseCounting.center_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.center_shift

/-- info: 'SparseCounting.exp_neg_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.exp_neg_seven

/-- info: 'SparseCounting.error_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.error_budget

/-- info: 'SparseCounting.Layout.label_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.label_exponential

/-- info: 'SparseCounting.Layout.label_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.label_sum

/-- info: 'SparseCounting.Layout.simultaneous_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.simultaneous_tail

/-- info: 'SparseCounting.chance_product_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_product_union

/-- info: 'SparseCounting.combine_radii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.combine_radii

/-- info: 'SparseCounting.Layout.sample_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.sample_shift

/-- info: 'SparseCounting.Layout.lemma_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.lemma_five

/-- info: 'SparseCounting.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.coverage

/-- info: 'SparseCounting.counting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.counting

/-- info: 'SparseCounting.sqrt_round_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sqrt_round_up

/-- info: 'SparseCounting.counting_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.counting_real

/-- info: 'SparseCounting.Table.correctMod_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.correctMod_iff

/-- info: 'SparseCounting.Table.Correct.groupMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.Correct.groupMod

/-- info: 'SparseCounting.Predicts.modulo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Predicts.modulo

/-- info: 'SparseCounting.Plan.reduceMain_main' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Plan.reduceMain_main

/-- info: 'SparseCounting.Plan.reduceMain_side' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Plan.reduceMain_side

/-- info: 'SparseCounting.Layout.decode_mod_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.decode_mod_values

/-- info: 'SparseCounting.Layout.mod_window_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.mod_window_table

/-- info: 'SparseCounting.Layout.leaf_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.leaf_slot

/-- info: 'SparseCounting.Layout.leaf_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.leaf_mod

/-- info: 'SparseCounting.Layout.mod_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.mod_sample

/-- info: 'SparseCounting.Plan.modRadius_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.modRadius_nonneg

/-- info: 'SparseCounting.Plan.modReads_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.modReads_main

/-- info: 'SparseCounting.Plan.modReads_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.modReads_side

/-- info: 'SparseCounting.Plan.modReads_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.modReads_cost

/-- info: 'SparseCounting.Layout.covered_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.covered_mod

/-- info: 'SparseCounting.mod_sample_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mod_sample_sqrt

/-- info: 'SparseCounting.Plan.modRadius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Plan.modRadius_le

/-- info: 'SparseCounting.Layout.side_radius_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.side_radius_sum

/-- info: 'SparseCounting.Layout.mod_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Layout.mod_cost

/-- info: 'SparseCounting.modCutoff_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.modCutoff_log

/-- info: 'SparseCounting.modCutoff_large' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.modCutoff_large

/-- info: 'SparseCounting.modCutoff_sample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.modCutoff_sample

/-- info: 'SparseCounting.modCutoff_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.modCutoff_root

/-- info: 'SparseCounting.mod_sample_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mod_sample_bounds

/-- info: 'SparseCounting.mod_sample_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mod_sample_degree

/-- info: 'SparseCounting.modDegree_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.modDegree_ge

/-- info: 'SparseCounting.modDegree_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.modDegree_one

/-- info: 'SparseCounting.active_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.active_modulus

/-- info: 'SparseCounting.small_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.small_modulus

/-- info: 'SparseCounting.round_mod_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.round_mod_height

/-- info: 'SparseCounting.choose_mod_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.choose_mod_scale

/-- info: 'SparseCounting.mod_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mod_choice

/-- info: 'SparseCounting.PredictsMod.real_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PredictsMod.real_error

/-- info: 'SparseCounting.residue_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.residue_upper

/-- info: 'SparseCounting.ones_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.ones_vertex

/-- info: 'SparseCounting.vertex_ones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.vertex_ones

/-- info: 'SparseCounting.mono_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mono_vertex

/-- info: 'SparseCounting.cubeEval_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.cubeEval_zero

/-- info: 'SparseCounting.Sparse.bottom_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.bottom_zero

/-- info: 'SparseCounting.flipBits_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.flipBits_twice

/-- info: 'SparseCounting.ones_flipBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.ones_flipBits

/-- info: 'SparseCounting.Sparse.flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.flip

/-- info: 'SparseCounting.Sparse.top_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.top_zero

/-- info: 'SparseCounting.cubeEval_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.cubeEval_sparse

/-- info: 'SparseCounting.bottom_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.bottom_card

/-- info: 'SparseCounting.failures_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.failures_card

/-- info: 'SparseCounting.bottom_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.bottom_count

/-- info: 'SparseCounting.majority_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majority_errors

/-- info: 'SparseCounting.avg_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.avg_mono

/-- info: 'SparseCounting.avg_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.avg_add

/-- info: 'SparseCounting.avg_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.avg_swap

/-- info: 'SparseCounting.chance_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_swap

/-- info: 'SparseCounting.chance_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_fraction

/-- info: 'SparseCounting.chance_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_equiv

/-- info: 'SparseCounting.chance_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_true

/-- info: 'SparseCounting.chance_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_false

/-- info: 'SparseCounting.chance_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_compl

/-- info: 'SparseCounting.avg_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.avg_cauchy

/-- info: 'SparseCounting.chance_exists_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_exists_le

/-- info: 'SparseCounting.central_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.central_square

/-- info: 'SparseCounting.atom_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.atom_square

/-- info: 'SparseCounting.layer_chance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.layer_chance

/-- info: 'SparseCounting.layer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.layer_le

/-- info: 'SparseCounting.small_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.small_tail

/-- info: 'SparseCounting.imbalance_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.imbalance_flip

/-- info: 'SparseCounting.fair_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.fair_moment

/-- info: 'SparseCounting.fair_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.fair_upper

/-- info: 'SparseCounting.fair_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.fair_lower

/-- info: 'SparseCounting.lower_from_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.lower_from_moment

/-- info: 'SparseCounting.error_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.error_third

/-- info: 'SparseCounting.large_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.large_tail

/-- info: 'SparseCounting.majority_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majority_tail

/-- info: 'SparseCounting.lemma_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.lemma_six

/-- info: 'SparseCounting.mem_ones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mem_ones

/-- info: 'SparseCounting.ones_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.ones_perm

/-- info: 'SparseCounting.ones_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.ones_pin

/-- info: 'SparseCounting.ones_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.ones_restrict

/-- info: 'SparseCounting.survival_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.survival_bound

/-- info: 'SparseCounting.pin_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.pin_factor

/-- info: 'SparseCounting.pin_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.pin_term

/-- info: 'SparseCounting.Sparse.restrict_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Sparse.restrict_bound

/-- info: 'SparseCounting.TestBound.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.TestBound.mono

/-- info: 'SparseCounting.test_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.test_uniform

/-- info: 'SparseCounting.test_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.test_measure

/-- info: 'SparseCounting.chance_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_product

/-- info: 'SparseCounting.free_cube_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.free_cube_error

/-- info: 'SparseCounting.restriction_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.restriction_lower

/-- info: 'SparseCounting.restriction_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.restriction_obstruction

/-- info: 'SparseCounting.log_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.log_two_pow

/-- info: 'SparseCounting.log_three_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.log_three_bounds

/-- info: 'SparseCounting.log_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.log_size

/-- info: 'SparseCounting.height_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.height_bounds

/-- info: 'SparseCounting.scale_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.scale_floor

/-- info: 'SparseCounting.majority_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majority_preserved

/-- info: 'SparseCounting.majority_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majority_log

/-- info: 'SparseCounting.majority_of_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majority_of_tests

/-- info: 'SparseCounting.sign_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sign_upper

/-- info: 'SparseCounting.band_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.band_tail

/-- info: 'SparseCounting.band_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.band_error

/-- info: 'SparseCounting.Table.read_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.read_sparse

/-- info: 'SparseCounting.Table.read_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.read_mod

/-- info: 'SparseCounting.residueTest_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.residueTest_band

/-- info: 'SparseCounting.residueTest_restricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.residueTest_restricted

/-- info: 'SparseCounting.mod_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mod_obstruction

/-- info: 'SparseCounting.free_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.free_bounds

/-- info: 'SparseCounting.free_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.free_ratio

/-- info: 'SparseCounting.free_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.free_band

/-- info: 'SparseCounting.free_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.free_degree

/-- info: 'SparseCounting.residue_log_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.residue_log_large

/-- info: 'SparseCounting.residue_log_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.residue_log_small

/-- info: 'SparseCounting.unit_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.unit_obstruction

/-- info: 'SparseCounting.residues_of_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.residues_of_tests

/-- info: 'SparseCounting.Table.Correct.mod_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.Correct.mod_succ

/-- info: 'SparseCounting.counting_of_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.counting_of_tests

/-- info: 'SparseCounting.majority_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majority_lower

/-- info: 'SparseCounting.counting_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.counting_lower

/-- info: 'SparseCounting.residue_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.residue_lower

/-- info: 'SparseCounting.rank_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_factor

/-- info: 'SparseCounting.rank_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_terms

/-- info: 'SparseCounting.rank_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_plus

/-- info: 'SparseCounting.rank_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_scale

/-- info: 'SparseCounting.rank_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_minus

/-- info: 'SparseCounting.rank_entryMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_entryMul

/-- info: 'SparseCounting.rank_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_sum_bound

/-- info: 'SparseCounting.rank_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_constant

/-- info: 'SparseCounting.avg_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.avg_fix

/-- info: 'SparseCounting.PRankLE.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.mono

/-- info: 'SparseCounting.PRankLE.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.uniform

/-- info: 'SparseCounting.PRankLE.submatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.submatrix

/-- info: 'SparseCounting.PRankLE.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.affine

/-- info: 'SparseCounting.PRankLE.pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.pos

/-- info: 'SparseCounting.Table.eval_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.eval_map

/-- info: 'SparseCounting.Table.Correct.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.Correct.map

/-- info: 'SparseCounting.Table.CorrectMod.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.CorrectMod.map

/-- info: 'SparseCounting.counting_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.counting_field

/-- info: 'SparseCounting.intersection_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.intersection_upper

/-- info: 'SparseCounting.rank_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_upper

/-- info: 'SparseCounting.bitShift_comm' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.bitShift_comm

/-- info: 'SparseCounting.walsh_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.walsh_product

/-- info: 'SparseCounting.walsh_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.walsh_shift

/-- info: 'SparseCounting.rank_shiftMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_shiftMatrix

/-- info: 'SparseCounting.walsh_uniform_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.walsh_uniform_iff

/-- info: 'SparseCounting.chance_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_indep

/-- info: 'SparseCounting.chance_twoBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_twoBad

/-- info: 'SparseCounting.rank_vote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_vote

/-- info: 'SparseCounting.PRankLE.three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.three

/-- info: 'SparseCounting.PRankLE.iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.iterate

/-- info: 'SparseCounting.amplification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.amplification

/-- info: 'SparseCounting.extra_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.extra_bit

/-- info: 'SparseCounting.WalshRigidity.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.WalshRigidity.bits

/-- info: 'SparseCounting.boost_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.boost_error

/-- info: 'SparseCounting.walsh_bit_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.walsh_bit_lower

/-- info: 'SparseCounting.rank_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_round

/-- info: 'SparseCounting.BitLower.to_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.BitLower.to_log

/-- info: 'SparseCounting.walsh_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.walsh_lower

/-- info: 'SparseCounting.walsh_uniform_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.walsh_uniform_lower

/-- info: 'SparseCounting.overlap_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.overlap_signs

/-- info: 'SparseCounting.chance_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.chance_shift

/-- info: 'SparseCounting.overlap_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.overlap_tail

/-- info: 'SparseCounting.central_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.central_width

/-- info: 'SparseCounting.candidate_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.candidate_count

/-- info: 'SparseCounting.binary_majAnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.binary_majAnd

/-- info: 'SparseCounting.compare_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.compare_pad

/-- info: 'SparseCounting.rank_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_recover

/-- info: 'SparseCounting.recover_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.recover_correct

/-- info: 'SparseCounting.recover_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.recover_error

/-- info: 'SparseCounting.Table.rank_matrixRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.rank_matrixRead

/-- info: 'SparseCounting.Table.matrixRead_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Table.matrixRead_mod

/-- info: 'SparseCounting.matrixRead_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.matrixRead_error

/-- info: 'SparseCounting.uniform_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.uniform_exception

/-- info: 'SparseCounting.function_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.function_reduction

/-- info: 'SparseCounting.walsh_from_majority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.walsh_from_majority

/-- info: 'SparseCounting.square_le_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.square_le_pow_two

/-- info: 'SparseCounting.mask_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mask_scale

/-- info: 'SparseCounting.mask_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mask_power

/-- info: 'SparseCounting.mask_precision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mask_precision

/-- info: 'SparseCounting.mask_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.mask_size

/-- info: 'SparseCounting.rank_masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_masks

/-- info: 'SparseCounting.comparison_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.comparison_error

/-- info: 'SparseCounting.reduction_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.reduction_scale

/-- info: 'SparseCounting.majAnd_bit_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majAnd_bit_lower

/-- info: 'SparseCounting.majAnd_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majAnd_lower

/-- info: 'SparseCounting.Rectangles.rank_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Rectangles.rank_form

/-- info: 'SparseCounting.Rectangles.form_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Rectangles.form_empty

/-- info: 'SparseCounting.Rectangles.form_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Rectangles.form_translate

/-- info: 'SparseCounting.Rectangles.chance_form_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Rectangles.chance_form_zero

/-- info: 'SparseCounting.Rectangles.rank_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Rectangles.rank_test

/-- info: 'SparseCounting.Rectangles.test_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Rectangles.test_apply

/-- info: 'SparseCounting.Rectangles.chance_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Rectangles.chance_test

/-- info: 'SparseCounting.Rectangles.test_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Rectangles.test_error

/-- info: 'SparseCounting.round_coins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.round_coins

/-- info: 'SparseCounting.finite_coins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.finite_coins

/-- info: 'SparseCounting.rectangle_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rectangle_budget

/-- info: 'SparseCounting.rectangle_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rectangle_rank

/-- info: 'SparseCounting.AMCostLE.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.AMCostLE.rank

/-- info: 'SparseCounting.public_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.public_rank

/-- info: 'SparseCounting.MeasureRankLE.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.MeasureRankLE.round

/-- info: 'SparseCounting.MeasureRankLE.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.MeasureRankLE.uniform

/-- info: 'SparseCounting.walsh_measure_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.walsh_measure_lower

/-- info: 'SparseCounting.LogRankLower.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.LogRankLower.robust

/-- info: 'SparseCounting.LogRankLower.measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.LogRankLower.measure

/-- info: 'SparseCounting.majAnd_measure_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majAnd_measure_lower

/-- info: 'SparseCounting.communication_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.communication_lower

/-- info: 'SparseCounting.PRankLE.to_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.to_measure

/-- info: 'SparseCounting.walsh_measure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.walsh_measure_iff

/-- info: 'SparseCounting.rank_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_bounds

/-- info: 'SparseCounting.overlap_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.overlap_reindex

/-- info: 'SparseCounting.exponent_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.exponent_code

/-- info: 'SparseCounting.tensor_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.tensor_upper

/-- info: 'SparseCounting.PRankLE.plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.plus

/-- info: 'SparseCounting.PRankLE.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.scale

/-- info: 'SparseCounting.prank_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.prank_sum

/-- info: 'SparseCounting.rank_lagrange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_lagrange

/-- info: 'SparseCounting.binary_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.binary_symbol

/-- info: 'SparseCounting.sum_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.sum_symbol

/-- info: 'SparseCounting.PRankLE.symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.symbol

/-- info: 'SparseCounting.alphabet_amplification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.alphabet_amplification

/-- info: 'SparseCounting.IsBicharacter.tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.IsBicharacter.tensor

/-- info: 'SparseCounting.IsBicharacter.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.IsBicharacter.shift

/-- info: 'SparseCounting.IsBicharacter.uniform_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.IsBicharacter.uniform_iff

/-- info: 'SparseCounting.IsBicharacter.measure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.IsBicharacter.measure_iff

/-- info: 'SparseCounting.tensor_alphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.tensor_alphabet

/-- info: 'SparseCounting.tensor_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.tensor_lower

/-- info: 'SparseCounting.character_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.character_bounds

/-- info: 'SparseCounting.trit_bounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.trit_bounds

/-- info: 'SparseCounting.trit_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.trit_moment

/-- info: 'SparseCounting.trit_sum_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.trit_sum_moment

/-- info: 'SparseCounting.trit_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.trit_side

/-- info: 'SparseCounting.trit_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.trit_tail

/-- info: 'SparseCounting.trit_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.trit_central

/-- info: 'SparseCounting.trit_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.trit_phase

/-- info: 'SparseCounting.trit_from_majority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.trit_from_majority

/-- info: 'SparseCounting.trit_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.trit_gap

/-- info: 'SparseCounting.rank_map_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rank_map_le

/-- info: 'SparseCounting.PRankLE.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.map

/-- info: 'SparseCounting.PRankLE.extend_majAnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.PRankLE.extend_majAnd

/-- info: 'SparseCounting.cube_root_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.cube_root_exists

/-- info: 'SparseCounting.trit_bit_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.trit_bit_lower

/-- info: 'SparseCounting.majAnd_two_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majAnd_two_lower

/-- info: 'SparseCounting.majAnd_two_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majAnd_two_bounds

/-- info: 'SparseCounting.Fourier.width_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.width_bounds

/-- info: 'SparseCounting.Fourier.half_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.half_height

/-- info: 'SparseCounting.Fourier.unit_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.unit_height

/-- info: 'SparseCounting.Fourier.full_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.full_excess

/-- info: 'SparseCounting.Fourier.width_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.width_gap

/-- info: 'SparseCounting.Fourier.log_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.log_sum_bound

/-- info: 'SparseCounting.Fourier.support_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.support_pos

/-- info: 'SparseCounting.Fourier.support_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.support_sub

/-- info: 'SparseCounting.Fourier.positive_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.positive_rank

/-- info: 'SparseCounting.Fourier.support_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.support_log

/-- info: 'SparseCounting.Fourier.RectanglePrice.approx_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.RectanglePrice.approx_bound

/-- info: 'SparseCounting.Fourier.RectanglePrice.error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.RectanglePrice.error_bound

/-- info: 'SparseCounting.Fourier.Saturates.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Saturates.rigidity

/-- info: 'SparseCounting.Fourier.price_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.price_rigidity

/-- info: 'SparseCounting.Fourier.all_characters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.all_characters

/-- info: 'SparseCounting.Fourier.of_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.of_columns

/-- info: 'SparseCounting.Fourier.IsCharacterTable.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.IsCharacterTable.map

/-- info: 'SparseCounting.Fourier.support_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.support_map

/-- info: 'SparseCounting.Fourier.strict_log_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.strict_log_mono

/-- info: 'SparseCounting.Fourier.williams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.williams

/-- info: 'SparseCounting.Fourier.williams_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.williams_uniform

/-- info: 'SparseCounting.Fourier.rigidity_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.rigidity_attained

/-- info: 'SparseCounting.Fourier.rigidity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.rigidity_le

/-- info: 'SparseCounting.Fourier.williams_edits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.williams_edits

/-- info: 'SparseCounting.Fourier.williams_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.williams_constant

/-- info: 'SparseCounting.Fourier.IsCharacterTable.tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.IsCharacterTable.tensor

/-- info: 'SparseCounting.Fourier.log_power_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.log_power_order

/-- info: 'SparseCounting.Fourier.RectangleGeometry.tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.RectangleGeometry.tensor

/-- info: 'SparseCounting.Fourier.binary_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.binary_power

/-- info: 'SparseCounting.Fourier.binary_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.binary_character

/-- info: 'SparseCounting.Fourier.RectangleGeometry.walsh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.RectangleGeometry.walsh

/-- info: 'SparseCounting.Fourier.cube_reduce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.cube_reduce

/-- info: 'SparseCounting.Fourier.trit_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.trit_injective

/-- info: 'SparseCounting.Fourier.ternary_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.ternary_character

/-- info: 'SparseCounting.Fourier.RectangleGeometry.ternary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.RectangleGeometry.ternary

/-- info: 'SparseCounting.Fourier.IsCharacterTable.entry_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.IsCharacterTable.entry_pow

/-- info: 'SparseCounting.Fourier.IsCharacterTable.alphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.IsCharacterTable.alphabet

/-- info: 'SparseCounting.Fourier.IsCharacterTable.column_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.IsCharacterTable.column_group

/-- info: 'SparseCounting.Fourier.RectangleGeometry.majority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.RectangleGeometry.majority

/-- info: 'SparseCounting.Fourier.RectangleGeometry.walsh_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.RectangleGeometry.walsh_rank

/-- info: 'SparseCounting.Fourier.RectangleGeometry.communication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.RectangleGeometry.communication

/-- info: 'SparseCounting.Fourier.RectangleGeometry.characters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.RectangleGeometry.characters

/-- info: 'SparseCounting.Fourier.IsCharacterTable.uniform_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.IsCharacterTable.uniform_iff

/-- info: 'SparseCounting.Fourier.IsCharacterTable.row_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.IsCharacterTable.row_add

/-- info: 'SparseCounting.Fourier.IsCharacterTable.entry_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.IsCharacterTable.entry_ne

/-- info: 'SparseCounting.Fourier.IsCharacterTable.inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.IsCharacterTable.inverse

/-- info: 'SparseCounting.Fourier.phase_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.phase_right

/-- info: 'SparseCounting.Fourier.phase_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.phase_left

/-- info: 'SparseCounting.Fourier.phase_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.phase_ne

/-- info: 'SparseCounting.Fourier.swap_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.swap_ne

/-- info: 'SparseCounting.Fourier.firstGate_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.firstGate_apply

/-- info: 'SparseCounting.Fourier.swap_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.swap_product

/-- info: 'SparseCounting.Fourier.IsCharacterTable.two_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.IsCharacterTable.two_phase

/-- info: 'SparseCounting.Fourier.Plane.Copying.phase_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.Copying.phase_upper

/-- info: 'SparseCounting.Fourier.Plane.side_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.side_len

/-- info: 'SparseCounting.Fourier.Plane.central_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.central_cost

/-- info: 'SparseCounting.Fourier.Plane.phase_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.phase_add

/-- info: 'SparseCounting.Fourier.Plane.diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.diameter

/-- info: 'SparseCounting.Fourier.Plane.free_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.free_center

/-- info: 'SparseCounting.Fourier.Plane.Copying.swap_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.Copying.swap_lower

/-- info: 'SparseCounting.Fourier.Plane.phase_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.phase_zero

/-- info: 'SparseCounting.Fourier.Plane.swap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.swap_bound

/-- info: 'SparseCounting.Fourier.Plane.len_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.len_sq

/-- info: 'SparseCounting.Fourier.Plane.len_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.len_symm

/-- info: 'SparseCounting.Fourier.Plane.len_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.len_scale

/-- info: 'SparseCounting.Fourier.Plane.len_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.len_reflect

/-- info: 'SparseCounting.Fourier.Plane.reflect_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.reflect_neg

/-- info: 'SparseCounting.Fourier.Plane.reflect_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.reflect_left

/-- info: 'SparseCounting.Fourier.Plane.reflect_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.reflect_crossing

/-- info: 'SparseCounting.Fourier.Plane.radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.radial

/-- info: 'SparseCounting.Fourier.Plane.on_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.on_diagonal

/-- info: 'SparseCounting.Fourier.Plane.trapezoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.trapezoid

/-- info: 'SparseCounting.Fourier.Plane.total_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.total_excess

/-- info: 'SparseCounting.Fourier.Plane.four_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.four_squares

/-- info: 'SparseCounting.Fourier.Plane.travel_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.travel_estimate

/-- info: 'SparseCounting.Fourier.Plane.force_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.force_price

/-- info: 'SparseCounting.Fourier.Plane.saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.Plane.saturation

/-- info: 'SparseCounting.Fourier.SpectralPlane.rectangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.SpectralPlane.rectangles

/-- info: 'SparseCounting.williams_theorem_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.williams_theorem_one

/-- info: 'SparseCounting.majority_rank_from_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.majority_rank_from_geometry

/-- info: 'SparseCounting.communication_from_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.communication_from_geometry

/-- info: 'SparseCounting.Fourier.character_table_of_primitive_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Fourier.character_table_of_primitive_root

/-- info: 'SparseCounting.williams_from_primitive_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.williams_from_primitive_root

/-- info: 'SparseCounting.williams_walsh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.williams_walsh

/-- info: 'SparseCounting.Expansion.eval_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.eval_sum

/-- info: 'SparseCounting.Expansion.eval_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.eval_single

/-- info: 'SparseCounting.Expansion.faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.faithful

/-- info: 'SparseCounting.Expansion.collected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.collected

/-- info: 'SparseCounting.Expansion.eval_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.eval_times

/-- info: 'SparseCounting.Expansion.load_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.load_spec

/-- info: 'SparseCounting.Expansion.merge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.merge_spec

/-- info: 'SparseCounting.Expansion.visits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.visits_eq

/-- info: 'SparseCounting.Expansion.merge_work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.merge_work_le

/-- info: 'SparseCounting.Expansion.Tree.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Tree.run_spec

/-- info: 'SparseCounting.Expansion.split_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.split_compatible

/-- info: 'SparseCounting.Expansion.Tree.fits_of_register' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Tree.fits_of_register

/-- info: 'SparseCounting.Expansion.Tree.safe_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Tree.safe_input

/-- info: 'SparseCounting.Expansion.Tree.scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Tree.scan_spec

/-- info: 'SparseCounting.Expansion.cap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.cap_pos

/-- info: 'SparseCounting.Expansion.fits_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.fits_value

/-- info: 'SparseCounting.Expansion.Compiler.split_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Compiler.split_size

/-- info: 'SparseCounting.Expansion.emit_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.emit_eval

/-- info: 'SparseCounting.Expansion.emit_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.emit_deg

/-- info: 'SparseCounting.Expansion.monomial_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.monomial_many

/-- info: 'SparseCounting.Expansion.choice_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.choice_eval

/-- info: 'SparseCounting.Expansion.output_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.output_eval

/-- info: 'SparseCounting.Expansion.output_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.output_bound

/-- info: 'SparseCounting.Expansion.compose_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.compose_spec

/-- info: 'SparseCounting.Expansion.up_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.up_lower

/-- info: 'SparseCounting.Expansion.up_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.up_upper

/-- info: 'SparseCounting.Expansion.up_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.up_mul

/-- info: 'SparseCounting.Expansion.positive_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.positive_plan

/-- info: 'SparseCounting.Expansion.scale_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.scale_bounds

/-- info: 'SparseCounting.Expansion.radius_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.radius_bounds

/-- info: 'SparseCounting.Expansion.digits_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.digits_total

/-- info: 'SparseCounting.Expansion.synthetic_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.synthetic_tail

/-- info: 'SparseCounting.Expansion.int_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.int_cover

/-- info: 'SparseCounting.Expansion.cover_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.cover_draw

/-- info: 'SparseCounting.Expansion.width_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.width_pos

/-- info: 'SparseCounting.Expansion.width_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.width_mono

/-- info: 'SparseCounting.Expansion.width_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.width_ge

/-- info: 'SparseCounting.Expansion.width_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.width_slot

/-- info: 'SparseCounting.Expansion.slot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.slot_spec

/-- info: 'SparseCounting.Expansion.lift_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.lift_spec

/-- info: 'SparseCounting.Expansion.window_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.window_spec

/-- info: 'SparseCounting.Expansion.block_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.block_law

/-- info: 'SparseCounting.Expansion.miss_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.miss_bounds

/-- info: 'SparseCounting.Expansion.rejection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.rejection

/-- info: 'SparseCounting.Expansion.Source.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Source.uniform

/-- info: 'SparseCounting.Expansion.Source.expected_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Source.expected_le

/-- info: 'SparseCounting.Expansion.Source.tuple_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Source.tuple_charge

/-- info: 'SparseCounting.Expansion.Source.permutation_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Source.permutation_charge

/-- info: 'SparseCounting.Expansion.tree_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.tree_budget

/-- info: 'SparseCounting.Expansion.window_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.window_budget

/-- info: 'SparseCounting.Expansion.frame_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.frame_budget

/-- info: 'SparseCounting.Expansion.width_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.width_space

/-- info: 'SparseCounting.Expansion.base_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.base_degree

/-- info: 'SparseCounting.Expansion.step_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.step_degrees

/-- info: 'SparseCounting.Expansion.width_add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.width_add

/-- info: 'SparseCounting.Expansion.exactTable_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.exactTable_spec

/-- info: 'SparseCounting.Expansion.base_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.base_good

/-- info: 'SparseCounting.Expansion.outer_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.outer_bound

/-- info: 'SparseCounting.Expansion.bump_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.bump_sqrt

/-- info: 'SparseCounting.Expansion.branch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.branch_spec

/-- info: 'SparseCounting.Expansion.window_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.window_mono

/-- info: 'SparseCounting.Expansion.step_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.step_good

/-- info: 'SparseCounting.Expansion.build_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.build_good

/-- info: 'SparseCounting.Expansion.Program.law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Program.law

/-- info: 'SparseCounting.Expansion.Program.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Program.total

/-- info: 'SparseCounting.Expansion.Good.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Good.cost

/-- info: 'SparseCounting.Expansion.Good.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Good.error

/-- info: 'SparseCounting.Expansion.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.integral

/-- info: 'SparseCounting.Expansion.polynomial_overhead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.polynomial_overhead

/-- info: 'SparseCounting.counting_expansion_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.counting_expansion_time

/-- info: 'SparseCounting.Expansion.Source.numbering_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Source.numbering_bounds

/-- info: 'SparseCounting.Expansion.Source.seed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Source.seed_le

/-- info: 'SparseCounting.Expansion.Source.space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Source.space

/-- info: 'SparseCounting.Expansion.Source.embed_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Source.embed_inj

/-- info: 'SparseCounting.Expansion.Source.draw_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Expansion.Source.draw_bound

/-- info: 'SparseCounting.Nearest.distance_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.distance_val

/-- info: 'SparseCounting.Nearest.bit_xor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.bit_xor

/-- info: 'SparseCounting.Nearest.feature_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.feature_bound

/-- info: 'SparseCounting.Nearest.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.separated

/-- info: 'SparseCounting.Nearest.product_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.product_apply

/-- info: 'SparseCounting.Nearest.avg_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.avg_power

/-- info: 'SparseCounting.Nearest.chance_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.chance_all

/-- info: 'SparseCounting.Nearest.vote_wrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.vote_wrong

/-- info: 'SparseCounting.Nearest.majority_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.majority_tail

/-- info: 'SparseCounting.Nearest.amplify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.amplify

/-- info: 'SparseCounting.Nearest.sketch_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.sketch_zero

/-- info: 'SparseCounting.Nearest.alarm_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.alarm_error

/-- info: 'SparseCounting.Nearest.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.simultaneous

/-- info: 'SparseCounting.Nearest.test_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.test_error

/-- info: 'SparseCounting.Nearest.index_locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.index_locate

/-- info: 'SparseCounting.Nearest.pick_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.pick_le

/-- info: 'SparseCounting.Nearest.scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.scan_spec

/-- info: 'SparseCounting.Nearest.decode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.decode_spec

/-- info: 'SparseCounting.Nearest.Schedule.tape_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.Schedule.tape_card

/-- info: 'SparseCounting.Nearest.Schedule.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.Schedule.direct

/-- info: 'SparseCounting.Nearest.Schedule.decision_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.Schedule.decision_error

/-- info: 'SparseCounting.Nearest.Schedule.risk_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.Schedule.risk_bound

/-- info: 'SparseCounting.Nearest.Schedule.failure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.Schedule.failure_eq

/-- info: 'SparseCounting.Nearest.saving_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.saving_bounds

/-- info: 'SparseCounting.Nearest.precision_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.precision_bounds

/-- info: 'SparseCounting.Nearest.dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.dimensions

/-- info: 'SparseCounting.Nearest.scale_ineq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.scale_ineq

/-- info: 'SparseCounting.Nearest.ceiling_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.ceiling_small

/-- info: 'SparseCounting.Nearest.group_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.group_bounds

/-- info: 'SparseCounting.Nearest.height_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.height_bounds

/-- info: 'SparseCounting.Nearest.volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.volume

/-- info: 'SparseCounting.Nearest.short_height' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.short_height

/-- info: 'SparseCounting.Nearest.program_accurate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.program_accurate

/-- info: 'SparseCounting.Nearest.program_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.program_size

/-- info: 'SparseCounting.Nearest.program_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.program_fits

/-- info: 'SparseCounting.Nearest.Schedule.call_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.Schedule.call_count

/-- info: 'SparseCounting.Nearest.Schedule.bits_le_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.Schedule.bits_le_work

/-- info: 'SparseCounting.Nearest.price_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.price_le

/-- info: 'SparseCounting.Nearest.round_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.round_le

/-- info: 'SparseCounting.Nearest.scan_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.scan_le

/-- info: 'SparseCounting.Nearest.work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.work_le

/-- info: 'SparseCounting.Nearest.repeats_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.repeats_le

/-- info: 'SparseCounting.Nearest.union_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.union_budget

/-- info: 'SparseCounting.Nearest.plan_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.plan_bounds

/-- info: 'SparseCounting.Nearest.witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.witnesses

/-- info: 'SparseCounting.Nearest.Schedule.price_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.Schedule.price_sum

/-- info: 'SparseCounting.Nearest.Schedule.execute_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.Schedule.execute_eq

/-- info: 'SparseCounting.Nearest.Schedule.execute_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.Schedule.execute_work

/-- info: 'SparseCounting.Nearest.short_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.short_calls

/-- info: 'SparseCounting.Nearest.total_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Nearest.total_work

/-- info: 'SparseCounting.batched_hamming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.batched_hamming

/-- info: 'SparseCounting.batched_hamming_engine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.batched_hamming_engine

/-- info: 'SparseCounting.Short.vec_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.vec_card

/-- info: 'SparseCounting.Short.mem_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.mem_cube

/-- info: 'SparseCounting.Short.cube_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.cube_card

/-- info: 'SparseCounting.Short.zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.zero_mem

/-- info: 'SparseCounting.Short.sub_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.sub_mem

/-- info: 'SparseCounting.Short.label_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.label_sub

/-- info: 'SparseCounting.Short.fiber_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.fiber_bound

/-- info: 'SparseCounting.Short.kernel_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.kernel_cost

/-- info: 'SparseCounting.Short.missing_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.missing_cost

/-- info: 'SparseCounting.Short.extend_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.extend_kernel

/-- info: 'SparseCounting.Short.parity_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.parity_half

/-- info: 'SparseCounting.Short.extend_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.extend_average

/-- info: 'SparseCounting.Short.best_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.best_bound

/-- info: 'SparseCounting.Short.greedy_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.greedy_cost

/-- info: 'SparseCounting.Short.retained_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.retained_half

/-- info: 'SparseCounting.Short.hole_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.hole_iff

/-- info: 'SparseCounting.Short.paint_holes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.paint_holes

/-- info: 'SparseCounting.Short.layer_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.layer_fiber

/-- info: 'SparseCounting.Short.layer_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.layer_card

/-- info: 'SparseCounting.Short.mass_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.mass_step

/-- info: 'SparseCounting.Short.mass_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.mass_peak

/-- info: 'SparseCounting.Short.peak_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.peak_volume

/-- info: 'SparseCounting.Short.pack_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.pack_rows

/-- info: 'SparseCounting.Short.middle_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.middle_card

/-- info: 'SparseCounting.Short.edge_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.edge_capacity

/-- info: 'SparseCounting.Short.two_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.two_sum

/-- info: 'SparseCounting.Short.four_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.four_sum

/-- info: 'SparseCounting.Short.Leads.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Leads.coefficient

/-- info: 'SparseCounting.Short.Leads.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Leads.pair

/-- info: 'SparseCounting.Short.Leads.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Leads.all

/-- info: 'SparseCounting.Short.hole_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.hole_digit

/-- info: 'SparseCounting.Short.tag_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.tag_digit

/-- info: 'SparseCounting.Short.five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.five

/-- info: 'SparseCounting.Short.sweep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.sweep_spec

/-- info: 'SparseCounting.Short.sweep_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.sweep_degree

/-- info: 'SparseCounting.Short.operations_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Short.operations_bound

/-- info: 'SparseCounting.Short.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.paired

/-- info: 'SparseCounting.Short.paired_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.paired_power

/-- info: 'SparseCounting.Short.expanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.expanded

/-- info: 'SparseCounting.Short.sparse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.sparse_spec

/-- info: 'SparseCounting.Short.node_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.node_digit

/-- info: 'SparseCounting.Short.route_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.route_digit

/-- info: 'SparseCounting.Short.inner_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.inner_iff

/-- info: 'SparseCounting.Short.outer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.outer_iff

/-- info: 'SparseCounting.Short.route_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.route_term

/-- info: 'SparseCounting.Short.route_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.route_entries

/-- info: 'SparseCounting.Short.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.contract

/-- info: 'SparseCounting.Short.rep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.rep_spec

/-- info: 'SparseCounting.Short.compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.compress

/-- info: 'SparseCounting.Short.readRow_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.readRow_first

/-- info: 'SparseCounting.Short.readKey_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.readKey_first

/-- info: 'SparseCounting.Short.Packing.addr_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Packing.addr_spec

/-- info: 'SparseCounting.Short.Packing.at_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Packing.at_A

/-- info: 'SparseCounting.Short.Packing.at_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Packing.at_B

/-- info: 'SparseCounting.Short.unit_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.unit_degree

/-- info: 'SparseCounting.Short.shifted_unit_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.shifted_unit_degree

/-- info: 'SparseCounting.Short.u_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.u_degree

/-- info: 'SparseCounting.Short.v_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.v_degree

/-- info: 'SparseCounting.Short.d_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.d_degree

/-- info: 'SparseCounting.Short.left_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.left_degree

/-- info: 'SparseCounting.Short.right_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.right_degree

/-- info: 'SparseCounting.Short.post_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.post_degree

/-- info: 'SparseCounting.Short.compute_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.compute_degree

/-- info: 'SparseCounting.Short.sweep_alphabets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.sweep_alphabets

/-- info: 'SparseCounting.Short.convolution_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.convolution_eq

/-- info: 'SparseCounting.Short.take_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.take_sum

/-- info: 'SparseCounting.Short.convolution_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.convolution_ops

/-- info: 'SparseCounting.Short.mapCoeffs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.mapCoeffs_eq

/-- info: 'SparseCounting.Short.prefixProduct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.prefixProduct_eq

/-- info: 'SparseCounting.Short.Packing.product_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Packing.product_eq

/-- info: 'SparseCounting.Short.padded_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.padded_dot

/-- info: 'SparseCounting.Short.tiled_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.tiled_eq

/-- info: 'SparseCounting.Short.envelope' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Short.envelope

/-- info: 'SparseCounting.Short.depth_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.depth_bounds

/-- info: 'SparseCounting.Short.size_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.size_bounds

/-- info: 'SparseCounting.Short.width_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.width_room

/-- info: 'SparseCounting.Short.width_172' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.width_172

/-- info: 'SparseCounting.Short.fast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.fast_eq

/-- info: 'SparseCounting.Short.slot_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.slot_card

/-- info: 'SparseCounting.Short.pattern_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.pattern_card

/-- info: 'SparseCounting.Short.address_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.address_row

/-- info: 'SparseCounting.Short.address_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.address_col

/-- info: 'SparseCounting.Short.edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.edge_bound

/-- info: 'SparseCounting.Short.visits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.visits_le

/-- info: 'SparseCounting.Short.setup_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.setup_le

/-- info: 'SparseCounting.Short.movement_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.movement_le

/-- info: 'SparseCounting.Short.visits_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.visits_card

/-- info: 'SparseCounting.Short.arithmetic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.arithmetic_le

/-- info: 'SparseCounting.Short.unit_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.unit_bounds

/-- info: 'SparseCounting.Short.visits_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.visits_bound

/-- info: 'SparseCounting.Short.work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.work_le

/-- info: 'SparseCounting.Short.final_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.final_cost

/-- info: 'SparseCounting.Short.multiply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.multiply_eq

/-- info: 'SparseCounting.Short.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.priced

/-- info: 'SparseCounting.Short.price_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.price_bound

/-- info: 'SparseCounting.short_ring_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.short_ring_products

/-- info: 'SparseCounting.short_binary_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.short_binary_products

/-- info: 'SparseCounting.batched_hamming_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.batched_hamming_time

/-- info: 'SparseCounting.Short.Circuit.Ready.const' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Ready.const

/-- info: 'SparseCounting.Short.Circuit.Ready.lift' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Ready.lift

/-- info: 'SparseCounting.Short.Circuit.Supplies.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Supplies.trans

/-- info: 'SparseCounting.Short.Circuit.Supplies.insert' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Supplies.insert

/-- info: 'SparseCounting.Short.Circuit.Trace.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Trace.keeps

/-- info: 'SparseCounting.Short.Circuit.Trace.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Trace.append

/-- info: 'SparseCounting.Short.Circuit.Builds.wire' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Builds.wire

/-- info: 'SparseCounting.Short.Circuit.Builds.weaken' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Builds.weaken

/-- info: 'SparseCounting.Short.Circuit.Builds.read' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Builds.read

/-- info: 'SparseCounting.Short.Circuit.Builds.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Builds.chain

/-- info: 'SparseCounting.Short.Circuit.Builds.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Builds.join

/-- info: 'SparseCounting.Short.Circuit.Builds.add' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Builds.add

/-- info: 'SparseCounting.Short.Circuit.Builds.mul' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Builds.mul

/-- info: 'SparseCounting.Short.Circuit.Builds.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Builds.batch

/-- info: 'SparseCounting.Short.Circuit.Builds.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Builds.table

/-- info: 'SparseCounting.Short.Circuit.Builds.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.Builds.sum

/-- info: 'SparseCounting.Short.Circuit.convolution_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.convolution_gate

/-- info: 'SparseCounting.Short.Circuit.in_signals' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.in_signals

/-- info: 'SparseCounting.Short.Circuit.build_signals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.build_signals

/-- info: 'SparseCounting.Short.Circuit.transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.transform

/-- info: 'SparseCounting.Short.Circuit.ready_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.ready_coeff

/-- info: 'SparseCounting.Short.Circuit.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.pointwise

/-- info: 'SparseCounting.Short.Circuit.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.kernel

/-- info: 'SparseCounting.Short.Circuit.in_entries' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.in_entries

/-- info: 'SparseCounting.Short.Circuit.encode_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.encode_ready

/-- info: 'SparseCounting.Short.Circuit.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.block

/-- info: 'SparseCounting.Short.Circuit.pad_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.pad_ready

/-- info: 'SparseCounting.Short.Circuit.tiles_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.tiles_build

/-- info: 'SparseCounting.Short.Circuit.gates_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.gates_le

/-- info: 'SparseCounting.Short.Circuit.final_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Short.Circuit.final_gates

/-- info: 'SparseCounting.short_ring_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.short_ring_circuit

/-- info: 'SparseCounting.Wide.Ready.zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Ready.zero

/-- info: 'SparseCounting.Wide.Ready.one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Ready.one

/-- info: 'SparseCounting.Wide.Ready.negOne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Ready.negOne

/-- info: 'SparseCounting.Wide.Ready.lift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Ready.lift

/-- info: 'SparseCounting.Wide.Supplies.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Supplies.trans

/-- info: 'SparseCounting.Wide.Supplies.insert' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Supplies.insert

/-- info: 'SparseCounting.Wide.Trace.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Trace.keeps

/-- info: 'SparseCounting.Wide.Trace.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Trace.append

/-- info: 'SparseCounting.Wide.Builds.wire' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.wire

/-- info: 'SparseCounting.Wide.Builds.weaken' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.weaken

/-- info: 'SparseCounting.Wide.Builds.read' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.read

/-- info: 'SparseCounting.Wide.Builds.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.chain

/-- info: 'SparseCounting.Wide.Builds.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.join

/-- info: 'SparseCounting.Wide.Builds.add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.add

/-- info: 'SparseCounting.Wide.Builds.mul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.mul

/-- info: 'SparseCounting.Wide.Builds.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.batch

/-- info: 'SparseCounting.Wide.Builds.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.table

/-- info: 'SparseCounting.Wide.Builds.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.sum

/-- info: 'SparseCounting.Wide.Builds.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.keep

/-- info: 'SparseCounting.Wide.Builds.input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.input

/-- info: 'SparseCounting.Wide.Builds.single' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.single

/-- info: 'SparseCounting.Wide.Builds.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.sub

/-- info: 'SparseCounting.Wide.Ready.map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Ready.map

/-- info: 'SparseCounting.Wide.Trace.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Trace.map

/-- info: 'SparseCounting.Wide.Builds.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Builds.map

/-- info: 'SparseCounting.Wide.Cyclo.basis_at_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.basis_at_other

/-- info: 'SparseCounting.Wide.Cyclo.distinct_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.distinct_powers

/-- info: 'SparseCounting.Wide.Cyclo.full_nodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.full_nodal

/-- info: 'SparseCounting.Wide.Cyclo.basis_at_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.basis_at_node

/-- info: 'SparseCounting.Wide.Cyclo.basis_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.basis_degree

/-- info: 'SparseCounting.Wide.Cyclo.interpolate_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.interpolate_domain

/-- info: 'SparseCounting.Wide.Cyclo.powers_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.powers_domain

/-- info: 'SparseCounting.Wide.Cyclo.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.domain

/-- info: 'SparseCounting.Wide.Cyclo.zeta_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.zeta_primitive

/-- info: 'SparseCounting.Wide.Cyclo.map_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.map_basis

/-- info: 'SparseCounting.Wide.Cyclo.change_zeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.change_zeta

/-- info: 'SparseCounting.Wide.Cyclo.zeta_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.zeta_pow

/-- info: 'SparseCounting.Wide.Cyclo.sum_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.sum_powers

/-- info: 'SparseCounting.Wide.Cyclo.interpolate_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.interpolate_power

/-- info: 'SparseCounting.Wide.Cyclo.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.interpolate

/-- info: 'SparseCounting.Wide.Cyclo.constant_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.constant_term

/-- info: 'SparseCounting.Wide.Cyclo.tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.tensor

/-- info: 'SparseCounting.Wide.Cyclo.tensor_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.tensor_fin

/-- info: 'SparseCounting.Wide.Cyclo.node_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.node_val

/-- info: 'SparseCounting.Wide.Cyclo.node_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.node_inv

/-- info: 'SparseCounting.Wide.Cyclo.exp_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.exp_identity

/-- info: 'SparseCounting.Wide.Cyclo.distSq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.distSq_bound

/-- info: 'SparseCounting.Wide.Cyclo.distSq_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.distSq_eq_zero

/-- info: 'SparseCounting.Wide.Cyclo.phase_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.phase_identity

/-- info: 'SparseCounting.Wide.Cyclo.phase_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.phase_sum

/-- info: 'SparseCounting.Wide.Cyclo.grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.grid

/-- info: 'SparseCounting.Wide.Cyclo.source_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.source_card

/-- info: 'SparseCounting.Wide.Cyclo.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.separate

/-- info: 'SparseCounting.Wide.Cyclo.separate_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.separate_labels

/-- info: 'SparseCounting.Wide.Cyclo.leg_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.leg_sizes

/-- info: 'SparseCounting.Wide.Cyclo.separate_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.separate_h

/-- info: 'SparseCounting.Wide.Cyclo.build_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.build_mul

/-- info: 'SparseCounting.Wide.Cyclo.build_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.build_sub

/-- info: 'SparseCounting.Wide.Cyclo.build_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.build_pow

/-- info: 'SparseCounting.Wide.Cyclo.build_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.build_prod

/-- info: 'SparseCounting.Wide.Cyclo.build_periodic_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.build_periodic_pow

/-- info: 'SparseCounting.Wide.Cyclo.nodal_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.nodal_step

/-- info: 'SparseCounting.Wide.Cyclo.nodal_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.nodal_build

/-- info: 'SparseCounting.Wide.Cyclo.basis_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.basis_build

/-- info: 'SparseCounting.Wide.Cyclo.matrix_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.matrix_flip

/-- info: 'SparseCounting.Wide.Cyclo.act_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.act_succ

/-- info: 'SparseCounting.Wide.Cyclo.act_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.act_transpose

/-- info: 'SparseCounting.Wide.Cyclo.axisCost_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.axisCost_succ

/-- info: 'SparseCounting.Wide.Cyclo.act_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.act_build

/-- info: 'SparseCounting.Wide.Cyclo.transpose_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.transpose_build

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.weaken

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.transpose

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.axes

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.columns

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.restrict

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.stack

/-- info: 'SparseCounting.Wide.Net.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.expand

/-- info: 'SparseCounting.Wide.Net.expand_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.expand_coeff

/-- info: 'SparseCounting.Wide.Net.all_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.all_inputs

/-- info: 'SparseCounting.Wide.Net.split_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.split_eval

/-- info: 'SparseCounting.Wide.Net.split_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.split_coeff

/-- info: 'SparseCounting.Wide.Cyclo.applyMat_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.applyMat_comp

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.reindex

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.identity

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.comp

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.mix

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.prod

/-- info: 'SparseCounting.Wide.Net.Map.prod_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.Map.prod_bound

/-- info: 'SparseCounting.Wide.Net.Rename.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.Rename.eq

/-- info: 'SparseCounting.Wide.Net.kind_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.kind_prod

/-- info: 'SparseCounting.Wide.Net.kind_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.kind_scalar

/-- info: 'SparseCounting.Wide.Window.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.run_eq

/-- info: 'SparseCounting.Wide.Window.telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.telescope

/-- info: 'SparseCounting.Wide.Window.encoded_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.encoded_length

/-- info: 'SparseCounting.Wide.Window.product_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.product_length

/-- info: 'SparseCounting.Wide.Window.recover_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.recover_eq

/-- info: 'SparseCounting.Wide.Window.middle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.middle_eq

/-- info: 'SparseCounting.Wide.Window.dimensions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.dimensions

/-- info: 'SparseCounting.Wide.Window.poly_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.poly_add

/-- info: 'SparseCounting.Wide.Window.poly_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.poly_smul

/-- info: 'SparseCounting.Wide.Window.poly_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.poly_length

/-- info: 'SparseCounting.Wide.Window.poly_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.poly_read

/-- info: 'SparseCounting.Wide.Window.poly_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.poly_coeff

/-- info: 'SparseCounting.Wide.Window.poly_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.poly_sum

/-- info: 'SparseCounting.Wide.Window.mul_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.mul_at

/-- info: 'SparseCounting.Wide.Window.switched_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.switched_at

/-- info: 'SparseCounting.Wide.Window.switched_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.switched_pair

/-- info: 'SparseCounting.Wide.Window.table_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.table_at

/-- info: 'SparseCounting.Wide.Window.table_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.table_length

/-- info: 'SparseCounting.Wide.Window.table_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.table_add

/-- info: 'SparseCounting.Wide.Window.table_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.table_smul

/-- info: 'SparseCounting.Wide.Window.aggregate_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.aggregate_congr

/-- info: 'SparseCounting.Wide.Window.recover_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.recover_congr

/-- info: 'SparseCounting.Wide.Window.aggregate_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.aggregate_add

/-- info: 'SparseCounting.Wide.Window.aggregate_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.aggregate_smul

/-- info: 'SparseCounting.Wide.Window.recover_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.recover_add

/-- info: 'SparseCounting.Wide.Window.recover_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.recover_smul

/-- info: 'SparseCounting.Wide.Window.encode_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.encode_add

/-- info: 'SparseCounting.Wide.Window.encode_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.encode_smul

/-- info: 'SparseCounting.Wide.Window.source_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.source_agrees

/-- info: 'SparseCounting.Wide.Window.decode_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.decode_first

/-- info: 'SparseCounting.Wide.Window.decode_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.decode_second

/-- info: 'SparseCounting.Wide.Window.degeneration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.degeneration

/-- info: 'SparseCounting.Wide.Window.Step.arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.arity

/-- info: 'SparseCounting.Wide.Window.Step.c_pos' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.c_pos

/-- info: 'SparseCounting.Wide.Window.Step.dim_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.dim_pos

/-- info: 'SparseCounting.Wide.Window.Step.shared_dims' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.shared_dims

/-- info: 'SparseCounting.Wide.Window.Step.unshared_dims' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.unshared_dims

/-- info: 'SparseCounting.Wide.Window.Step.z_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.z_increment

/-- info: 'SparseCounting.Wide.Window.Step.sum_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.sum_select

/-- info: 'SparseCounting.Wide.Window.Step.child_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.child_total

/-- info: 'SparseCounting.Wide.Window.Step.child_shared' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.child_shared

/-- info: 'SparseCounting.Wide.Net.kind_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.kind_pi

/-- info: 'SparseCounting.Wide.Net.kind_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.kind_pow

/-- info: 'SparseCounting.Wide.Net.kind_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.kind_diag

/-- info: 'SparseCounting.Wide.Net.D_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.D_mul

/-- info: 'SparseCounting.Wide.Net.D_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.D_one

/-- info: 'SparseCounting.Wide.Net.D_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.D_prod

/-- info: 'SparseCounting.Wide.Window.Rules.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Rules.prod

/-- info: 'SparseCounting.Wide.Window.Rules.keep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Rules.keep

/-- info: 'SparseCounting.Wide.Window.Rules.join' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Rules.join

/-- info: 'SparseCounting.Wide.Net.perm_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.perm_cost

/-- info: 'SparseCounting.Wide.Net.exists_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.exists_rename

/-- info: 'SparseCounting.Wide.Net.exists_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.exists_net

/-- info: 'SparseCounting.Wide.Net.relation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.relation_iff

/-- info: 'SparseCounting.Wide.Net.rel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.rel_iff

/-- info: 'SparseCounting.Wide.Net.rel_weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.rel_weaken

/-- info: 'SparseCounting.Wide.Net.eval_swapXY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.eval_swapXY

/-- info: 'SparseCounting.Wide.Net.eval_swapYZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.eval_swapYZ

/-- info: 'SparseCounting.Wide.Net.orient_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.orient_prod

/-- info: 'SparseCounting.Wide.Net.orient_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.orient_pi

/-- info: 'SparseCounting.Wide.Net.orient_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.orient_diag

/-- info: 'SparseCounting.Wide.Net.orient_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.orient_swap

/-- info: 'SparseCounting.Wide.Net.points_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.points_simple

/-- info: 'SparseCounting.Wide.Net.points_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.points_support

/-- info: 'SparseCounting.Wide.Net.Simple.swapXY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.Simple.swapXY

/-- info: 'SparseCounting.Wide.Net.Simple.swapYZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.Simple.swapYZ

/-- info: 'SparseCounting.Wide.Net.Simple.orient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.Simple.orient

/-- info: 'SparseCounting.Wide.Net.supports_swapXY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.supports_swapXY

/-- info: 'SparseCounting.Wide.Net.supports_swapYZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.supports_swapYZ

/-- info: 'SparseCounting.Wide.Net.mm_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.mm_mul

/-- info: 'SparseCounting.Wide.Net.mm_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.mm_one

/-- info: 'SparseCounting.Wide.Net.mm_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.mm_pow

/-- info: 'SparseCounting.Wide.Net.mm_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.mm_all

/-- info: 'SparseCounting.Wide.Net.shared_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.shared_shape

/-- info: 'SparseCounting.Wide.Net.B_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.B_all

/-- info: 'SparseCounting.Wide.Net.B_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.B_pow

/-- info: 'SparseCounting.Wide.Net.D_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.D_pow

/-- info: 'SparseCounting.Wide.Base.MonoSign.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.MonoSign.mul

/-- info: 'SparseCounting.Wide.Base.MonoSign.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.MonoSign.ready

/-- info: 'SparseCounting.Wide.Base.signed_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.signed_U

/-- info: 'SparseCounting.Wide.Base.signed_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.signed_V

/-- info: 'SparseCounting.Wide.Base.signed_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.signed_D

/-- info: 'SparseCounting.Wide.Base.convolution_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.convolution_gate

/-- info: 'SparseCounting.Wide.Base.in_signals' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.in_signals

/-- info: 'SparseCounting.Wide.Base.build_signals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.build_signals

/-- info: 'SparseCounting.Wide.Base.transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.transform

/-- info: 'SparseCounting.Wide.Base.ready_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.ready_coeff

/-- info: 'SparseCounting.Wide.Base.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.pointwise

/-- info: 'SparseCounting.Wide.Base.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.kernel

/-- info: 'SparseCounting.Wide.Base.in_entries' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.in_entries

/-- info: 'SparseCounting.Wide.Base.encode_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.encode_ready

/-- info: 'SparseCounting.Wide.Base.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.block

/-- info: 'SparseCounting.Wide.Base.pad_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.pad_ready

/-- info: 'SparseCounting.Wide.Base.tiles_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.tiles_build

/-- info: 'SparseCounting.Wide.Base.short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.short

/-- info: 'SparseCounting.Wide.Base.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Base.leaf

/-- info: 'SparseCounting.Wide.Cyclo.residue_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.residue_term

/-- info: 'SparseCounting.Wide.Cyclo.residue_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.residue_period

/-- info: 'SparseCounting.Wide.Cyclo.residue_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.residue_read

/-- info: 'SparseCounting.Wide.Cyclo.read_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.read_scalar

/-- info: 'SparseCounting.Wide.Cyclo.value_spike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.value_spike

/-- info: 'SparseCounting.Wide.Cyclo.value_zero_spike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.value_zero_spike

/-- info: 'SparseCounting.Wide.Cyclo.value_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.value_add

/-- info: 'SparseCounting.Wide.Cyclo.zeta_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.zeta_mod

/-- info: 'SparseCounting.Wide.Cyclo.value_cyc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.value_cyc

/-- info: 'SparseCounting.Wide.Cyclo.add_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.add_gates

/-- info: 'SparseCounting.Wide.Cyclo.mul_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.mul_gates

/-- info: 'SparseCounting.Wide.Cyclo.Rep.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.Rep.lift

/-- info: 'SparseCounting.Wide.Cyclo.Rep.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.Rep.base

/-- info: 'SparseCounting.Wide.Cyclo.Rep.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.Rep.initial

/-- info: 'SparseCounting.Wide.Cyclo.Rep.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.Rep.ready

/-- info: 'SparseCounting.Wide.Cyclo.simulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.simulate

/-- info: 'SparseCounting.Wide.Cyclo.compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.compile

/-- info: 'SparseCounting.Wide.Cyclo.descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.descend

/-- info: 'SparseCounting.Wide.Ready.left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Ready.left

/-- info: 'SparseCounting.Wide.Ready.last' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Ready.last

/-- info: 'SparseCounting.Wide.twice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.twice

/-- info: 'SparseCounting.Wide.thrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.thrice

/-- info: 'SparseCounting.Wide.recover_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.recover_one

/-- info: 'SparseCounting.Wide.recover_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.recover_both

/-- info: 'SparseCounting.Wide.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.combine

/-- info: 'SparseCounting.Wide.Scaled.down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Scaled.down

/-- info: 'SparseCounting.Wide.two_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.two_runs

/-- info: 'SparseCounting.Wide.Batch.weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Batch.weaken

/-- info: 'SparseCounting.Wide.Batch.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Batch.leaf

/-- info: 'SparseCounting.Wide.Batch.grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Batch.grid

/-- info: 'SparseCounting.Wide.Batch.pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Batch.pad

/-- info: 'SparseCounting.Wide.Layer.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Layer.step

/-- info: 'SparseCounting.Wide.level_cost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.level_cost

/-- info: 'SparseCounting.Wide.Layer.iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Layer.iterate

/-- info: 'SparseCounting.Wide.Layer.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Layer.run

/-- info: 'SparseCounting.Wide.output_cost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.output_cost

/-- info: 'SparseCounting.Wide.Axis.has' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.has

/-- info: 'SparseCounting.Wide.Axis.sliced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.sliced

/-- info: 'SparseCounting.Wide.Axis.sliced_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.sliced_along

/-- info: 'SparseCounting.Wide.Axis.by_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.by_slices

/-- info: 'SparseCounting.Wide.Axis.slice_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.slice_mul

/-- info: 'SparseCounting.Wide.Axis.slice_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.slice_smul

/-- info: 'SparseCounting.Wide.Axis.Cost.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.Cost.along

/-- info: 'SparseCounting.Wide.Axis.Restriction.amplify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.Restriction.amplify

/-- info: 'SparseCounting.Wide.Axis.Restriction.transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.Restriction.transform

/-- info: 'SparseCounting.Wide.Axis.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.recover

/-- info: 'SparseCounting.Wide.Axis.Restriction.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.Restriction.layer

/-- info: 'SparseCounting.Wide.Axis.pad_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.pad_ready

/-- info: 'SparseCounting.Wide.Axis.crop_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.crop_mul

/-- info: 'SparseCounting.Wide.Axis.remap_ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.remap_ready

/-- info: 'SparseCounting.Wide.Axis.Cost.weaken' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.Cost.weaken

/-- info: 'SparseCounting.Wide.Axis.Cost.thenMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.Cost.thenMap

/-- info: 'SparseCounting.Wide.Axis.fit_ax' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.fit_ax

/-- info: 'SparseCounting.Wide.Axis.index_apply' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.index_apply

/-- info: 'SparseCounting.Wide.Axis.index_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.index_cost

/-- info: 'SparseCounting.Wide.Axis.index_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.index_mul

/-- info: 'SparseCounting.Wide.Axis.index_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.index_cancel

/-- info: 'SparseCounting.Wide.Axis.tr_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.tr_cost

/-- info: 'SparseCounting.Wide.Axis.tr_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.tr_mul

/-- info: 'SparseCounting.Wide.Axis.tr_tr' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.tr_tr

/-- info: 'SparseCounting.Wide.Axis.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.same

/-- info: 'SparseCounting.Wide.Axis.Cost.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.Cost.grouped

/-- info: 'SparseCounting.Wide.Axis.group_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Axis.group_fit

/-- info: 'SparseCounting.Wide.TypeCount.sum_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.sum_count

/-- info: 'SparseCounting.Wide.TypeCount.count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.count_le

/-- info: 'SparseCounting.Wide.TypeCount.word_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.word_card_le

/-- info: 'SparseCounting.Wide.TypeCount.grouping_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.grouping_symbol

/-- info: 'SparseCounting.Wide.TypeCount.word_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.word_factorial

/-- info: 'SparseCounting.Wide.TypeCount.word_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.word_card

/-- info: 'SparseCounting.Wide.TypeCount.factorial_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.factorial_ratio

/-- info: 'SparseCounting.Wide.TypeCount.mass_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.mass_maximal

/-- info: 'SparseCounting.Wide.TypeCount.profile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.profile_iff

/-- info: 'SparseCounting.Wide.TypeCount.product_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.product_word

/-- info: 'SparseCounting.Wide.TypeCount.mass_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.mass_profile

/-- info: 'SparseCounting.Wide.TypeCount.mass_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.mass_sum

/-- info: 'SparseCounting.Wide.TypeCount.mass_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.mass_bounds

/-- info: 'SparseCounting.Wide.TypeCount.word_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.word_pos

/-- info: 'SparseCounting.Wide.TypeCount.mass_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.mass_real

/-- info: 'SparseCounting.Wide.TypeCount.probability_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.probability_bounds

/-- info: 'SparseCounting.Wide.TypeCount.log_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.log_probability

/-- info: 'SparseCounting.Wide.TypeCount.log_word_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.TypeCount.log_word_bounds

/-- info: 'SparseCounting.Wide.Digits.base_gt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.base_gt

/-- info: 'SparseCounting.Wide.Digits.digits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.digits_le

/-- info: 'SparseCounting.Wide.Digits.word_digits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.word_digits_le

/-- info: 'SparseCounting.Wide.Digits.box_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.box_bounds

/-- info: 'SparseCounting.Wide.Digits.length_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.length_bound

/-- info: 'SparseCounting.Wide.Digits.degree_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.degree_bound

/-- info: 'SparseCounting.Wide.Digits.legs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.legs_le

/-- info: 'SparseCounting.Wide.Digits.V_pos' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.V_pos

/-- info: 'SparseCounting.Wide.Digits.ratio_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.ratio_bound

/-- info: 'SparseCounting.Wide.Digits.input_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.input_bounds

/-- info: 'SparseCounting.Wide.Digits.output_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.output_bounds

/-- info: 'SparseCounting.Wide.Digits.log_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Digits.log_V

/-- info: 'SparseCounting.Wide.Window.Score.below.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.below.trans

/-- info: 'SparseCounting.Wide.Window.Score.output_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.output_mix

/-- info: 'SparseCounting.Wide.Window.Score.input_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.input_mix

/-- info: 'SparseCounting.Wide.Window.Score.cycle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.cycle_eq

/-- info: 'SparseCounting.Wide.Window.Score.mix_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.mix_mono

/-- info: 'SparseCounting.Wide.Window.Score.finish_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.finish_mono

/-- info: 'SparseCounting.Wide.Window.Score.reduced_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.reduced_mono

/-- info: 'SparseCounting.Wide.Window.Score.bias_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.bias_mono

/-- info: 'SparseCounting.Wide.Window.Score.scores_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.scores_succ

/-- info: 'SparseCounting.Wide.Window.Step.prob_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.prob_pos

/-- info: 'SparseCounting.Wide.Window.Step.prob_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.prob_sum

/-- info: 'SparseCounting.Wide.Window.Step.prob_sum_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.prob_sum_real

/-- info: 'SparseCounting.Wide.Window.Step.charge_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.charge_output

/-- info: 'SparseCounting.Wide.Window.Step.select_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.select_score

/-- info: 'SparseCounting.Wide.Window.Step.next_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.next_output

/-- info: 'SparseCounting.Wide.Window.Step.next_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.next_input

/-- info: 'SparseCounting.Wide.Window.Family.total_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.total_empty

/-- info: 'SparseCounting.Wide.Window.Family.total_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.total_singleton

/-- info: 'SparseCounting.Wide.Window.Family.total_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.total_prepend

/-- info: 'SparseCounting.Wide.Window.Family.total_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.total_merge

/-- info: 'SparseCounting.Wide.Window.Tree.reach_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.reach_pos

/-- info: 'SparseCounting.Wide.Window.Tree.leafReach_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.leafReach_pos

/-- info: 'SparseCounting.Wide.Window.Tree.edgeReach_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.edgeReach_pos

/-- info: 'SparseCounting.Wide.Window.Tree.score_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.score_eq

/-- info: 'SparseCounting.Wide.Window.Tree.frequency_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.frequency_cast

/-- info: 'SparseCounting.Wide.Window.Tree.denom_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.denom_pos

/-- info: 'SparseCounting.Wide.Window.Tree.m_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.m_cast

/-- info: 'SparseCounting.Wide.Window.Tree.leafM_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.leafM_cast

/-- info: 'SparseCounting.Wide.Window.Tree.childM_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.childM_cast

/-- info: 'SparseCounting.Wide.Window.Tree.childM_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.childM_sum

/-- info: 'SparseCounting.Wide.Window.Tree.h_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.h_pos

/-- info: 'SparseCounting.Wide.Window.Tree.h_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.h_card

/-- info: 'SparseCounting.Wide.Window.Tree.log_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.log_h

/-- info: 'SparseCounting.Wide.Window.Step.prob_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.prob_le_one

/-- info: 'SparseCounting.Wide.Window.Family.bounded_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.bounded_empty

/-- info: 'SparseCounting.Wide.Window.Family.bounded_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.bounded_singleton

/-- info: 'SparseCounting.Wide.Window.Family.bounded_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.bounded_prepend

/-- info: 'SparseCounting.Wide.Window.Family.bounded_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.bounded_merge

/-- info: 'SparseCounting.Wide.Window.Family.all_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.all_empty

/-- info: 'SparseCounting.Wide.Window.Family.all_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.all_singleton

/-- info: 'SparseCounting.Wide.Window.Family.all_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.all_prepend

/-- info: 'SparseCounting.Wide.Window.Family.all_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.all_merge

/-- info: 'SparseCounting.Wide.Window.Tree.reach_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.reach_le_one

/-- info: 'SparseCounting.Wide.Window.Tree.leafReach_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.leafReach_le_one

/-- info: 'SparseCounting.Wide.Window.Tree.arity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.arity_le

/-- info: 'SparseCounting.Wide.Window.Tree.leaf_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.leaf_cases

/-- info: 'SparseCounting.Wide.Window.Tree.telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.telescope

/-- info: 'SparseCounting.Wide.Window.Tree.valid_of_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.valid_of_large

/-- info: 'SparseCounting.Wide.Window.Tree.root_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.root_pos

/-- info: 'SparseCounting.Wide.Window.Tree.leaf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.leaf_pos

/-- info: 'SparseCounting.Wide.Window.Tree.axis_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.axis_le

/-- info: 'SparseCounting.Wide.Window.Tree.m_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.m_le

/-- info: 'SparseCounting.Wide.Window.Tree.leafM_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.leafM_le

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.digits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.digits_le

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.grid_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.grid_length

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.grid_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.grid_degree

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.volume_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.volume_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.grid_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.grid_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.input_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.input_grid

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.output_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.output_grid

/-- info: 'SparseCounting.Wide.Window.Tree.allowance_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.allowance_nonneg

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.log_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.log_M

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.log_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.log_three

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.type_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.type_error

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.shiftIn_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.shiftIn_bound

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.shiftOut_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.shiftOut_bound

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.loss_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.loss_bounds

/-- info: 'SparseCounting.Wide.Window.Step.output_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.output_change

/-- info: 'SparseCounting.Wide.Window.Tree.leafArea_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.leafArea_pos

/-- info: 'SparseCounting.Wide.Window.Tree.E_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.E_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Ez_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Ez_pos

/-- info: 'SparseCounting.Wide.Window.Tree.I_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.I_pos

/-- info: 'SparseCounting.Wide.Window.Tree.log_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.log_E

/-- info: 'SparseCounting.Wide.Window.Tree.log_Ez' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.log_Ez

/-- info: 'SparseCounting.Wide.Window.Tree.log_leafArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.log_leafArea

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.Q_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.Q_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.F_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.F_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.W_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.W_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.J_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.J_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.H_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.H_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.log_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.log_H

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.log_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.log_Q

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.log_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.log_F

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.log_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.log_W

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.area_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.area_identity

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.side_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.side_identity

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.width_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.width_identity

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.log_area_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.log_area_bounds

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.area_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.area_bounds

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.side_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.side_bounds

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.width_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.width_bounds

/-- info: 'SparseCounting.Wide.Window.Frontier.score_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Frontier.score_X

/-- info: 'SparseCounting.Wide.Window.Frontier.score_Y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Frontier.score_Y

/-- info: 'SparseCounting.Wide.Window.Frontier.score_Z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Frontier.score_Z

/-- info: 'SparseCounting.Wide.Window.Score.gain_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.gain_bounds

/-- info: 'SparseCounting.Wide.Window.Score.mix_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.mix_self

/-- info: 'SparseCounting.Wide.Window.Score.lower_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.lower_final

/-- info: 'SparseCounting.Wide.Window.Score.lower_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.lower_cycle

/-- info: 'SparseCounting.Wide.Window.Score.upper_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.upper_final

/-- info: 'SparseCounting.Wide.Window.Score.upper_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.upper_cycle

/-- info: 'SparseCounting.Wide.Window.Score.lower_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.lower_step

/-- info: 'SparseCounting.Wide.Window.Score.upper_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.upper_step

/-- info: 'SparseCounting.Wide.Window.Score.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.bounds

/-- info: 'SparseCounting.Wide.Window.Score.z_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.z_lower

/-- info: 'SparseCounting.Wide.Window.Score.z_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.z_error

/-- info: 'SparseCounting.Wide.Window.Score.eventually_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.eventually_paired

/-- info: 'SparseCounting.Wide.Window.Score.exists_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Score.exists_rate

/-- info: 'SparseCounting.Wide.Window.Tree.limits.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.limits.mono

/-- info: 'SparseCounting.Wide.Window.Tree.limits.fork' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.limits.fork

/-- info: 'SparseCounting.Wide.Window.Frontier.limits.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Frontier.limits.mono

/-- info: 'SparseCounting.Wide.Window.Frontier.limits.incX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Frontier.limits.incX

/-- info: 'SparseCounting.Wide.Window.Frontier.limits.incY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Frontier.limits.incY

/-- info: 'SparseCounting.Wide.Window.Frontier.limits.incZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Frontier.limits.incZ

/-- info: 'SparseCounting.Wide.Window.Frontier.score_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Frontier.score_cycle

/-- info: 'SparseCounting.Wide.Window.Frontier.score_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Frontier.score_stages

/-- info: 'SparseCounting.Wide.Window.Frontier.limits_stages' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Frontier.limits_stages

/-- info: 'SparseCounting.Wide.Window.tree_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.tree_exists

/-- info: 'SparseCounting.Wide.Window.trees_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.trees_eventually

/-- info: 'SparseCounting.Wide.Window.Padding.choose_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.choose_u

/-- info: 'SparseCounting.Wide.Window.Padding.choose_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.choose_k

/-- info: 'SparseCounting.Wide.Window.Padding.Law.mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.Law.mul_pow

/-- info: 'SparseCounting.Wide.Window.Padding.sublinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.sublinear

/-- info: 'SparseCounting.Wide.Window.Padding.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.regular

/-- info: 'SparseCounting.Wide.Window.Round.up_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Round.up_le

/-- info: 'SparseCounting.Wide.Window.Round.le_mul_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Round.le_mul_up

/-- info: 'SparseCounting.Wide.Window.Round.mul_up_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Round.mul_up_le

/-- info: 'SparseCounting.Wide.Window.Round.mul_up_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Round.mul_up_max

/-- info: 'SparseCounting.Wide.Window.Round.div_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Round.div_bounds

/-- info: 'SparseCounting.Wide.Window.Round.log_div_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Round.log_div_bounds

/-- info: 'SparseCounting.Wide.Window.Round.log_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Round.log_min

/-- info: 'SparseCounting.Wide.Window.Round.log_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Round.log_max

/-- info: 'SparseCounting.Wide.Window.Round.log_up_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Round.log_up_error

/-- info: 'SparseCounting.Wide.Window.Round.min_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Round.min_errors

/-- info: 'SparseCounting.Wide.Window.Round.log_floor_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Round.log_floor_error

/-- info: 'SparseCounting.Wide.Window.Tree.S_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.S_bounds

/-- info: 'SparseCounting.Wide.Window.Tree.two_pow_le_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.two_pow_le_S

/-- info: 'SparseCounting.Wide.Window.Tree.S_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.S_pos

/-- info: 'SparseCounting.Wide.Window.Tree.I_pow_le_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.I_pow_le_S

/-- info: 'SparseCounting.Wide.Window.Tree.E_dvd_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.E_dvd_S

/-- info: 'SparseCounting.Wide.Window.Tree.E_lam_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.E_lam_le

/-- info: 'SparseCounting.Wide.Window.Tree.mu_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.mu_le

/-- info: 'SparseCounting.Wide.Window.Tree.I_mu_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.I_mu_le

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.e1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.e1_le

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.L_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.L_sq_le

/-- info: 'SparseCounting.Wide.Window.Tree.Admissible.lam_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Admissible.lam_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Admissible.mu_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Admissible.mu_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Admissible.side_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Admissible.side_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Admissible.width_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Admissible.width_pos

/-- info: 'SparseCounting.Wide.Window.Tree.Admissible.rho_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Admissible.rho_bounds

/-- info: 'SparseCounting.Wide.Window.Tree.hIn_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.hIn_nonneg

/-- info: 'SparseCounting.Wide.Window.Tree.log_E_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.log_E_exact

/-- info: 'SparseCounting.Wide.Window.Tree.log_I_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.log_I_exact

/-- info: 'SparseCounting.Wide.Window.Tree.log_S_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.log_S_error

/-- info: 'SparseCounting.Wide.Window.Tree.law_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.law_I

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.log_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.log_two

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.law_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.law_H

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.law_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.law_S

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.law_HS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.law_HS

/-- info: 'SparseCounting.Wide.Window.Tree.sideError_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.sideError_nonneg

/-- info: 'SparseCounting.Wide.Window.Tree.eventually_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.eventually_admissible

/-- info: 'SparseCounting.Wide.Window.Tree.Admissible.law_lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Admissible.law_lam

/-- info: 'SparseCounting.Wide.Window.Tree.Admissible.law_mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Admissible.law_mu

/-- info: 'SparseCounting.Wide.Window.Tree.Admissible.law_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Admissible.law_side

/-- info: 'SparseCounting.Wide.Window.Tree.Admissible.law_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Admissible.law_width

/-- info: 'SparseCounting.Wide.Window.Padding.crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.crossing

/-- info: 'SparseCounting.Wide.Window.Padding.log_clog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.log_clog

/-- info: 'SparseCounting.Wide.Window.Padding.index_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.index_bound

/-- info: 'SparseCounting.Wide.Window.Padding.gap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.gap_bound

/-- info: 'SparseCounting.Wide.Window.Padding.side_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.side_bound

/-- info: 'SparseCounting.Wide.Window.Padding.multiples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.multiples

/-- info: 'SparseCounting.Wide.Window.Padding.arbitrary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.arbitrary

/-- info: 'SparseCounting.Wide.Window.Tree.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.sizes

/-- info: 'SparseCounting.Wide.Window.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.sizes

/-- info: 'SparseCounting.Wide.Universal.weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Universal.weaken

/-- info: 'SparseCounting.Wide.Universal.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Universal.base

/-- info: 'SparseCounting.Wide.Universal.specialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Universal.specialize

/-- info: 'SparseCounting.Wide.Universal.all_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Universal.all_inputs

/-- info: 'SparseCounting.Wide.Universal.from_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Universal.from_two

/-- info: 'SparseCounting.Wide.scaled_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.scaled_run

/-- info: 'SparseCounting.Wide.Cyclo.order_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.order_gt

/-- info: 'SparseCounting.Wide.Cyclo.order_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.order_le_mul

/-- info: 'SparseCounting.Wide.Cyclo.order_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.order_le_pow

/-- info: 'SparseCounting.Wide.Cyclo.orders_coprime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.orders_coprime

/-- info: 'SparseCounting.Wide.Cyclo.bezout_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.bezout_bounded

/-- info: 'SparseCounting.Wide.Cyclo.orders_bezout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.orders_bezout

/-- info: 'SparseCounting.Wide.Cyclo.combine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.combine

/-- info: 'SparseCounting.Wide.Cyclo.recover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.recover

/-- info: 'SparseCounting.Wide.gate_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.gate_le

/-- info: 'SparseCounting.Wide.Universal.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Universal.budget

/-- info: 'SparseCounting.Wide.Run.widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Run.widen

/-- info: 'SparseCounting.Wide.Run.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Run.finish

/-- info: 'SparseCounting.Wide.run_cost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.run_cost

/-- info: 'SparseCounting.Wide.Layer.toRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Layer.toRun

/-- info: 'SparseCounting.Wide.school' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.school

/-- info: 'SparseCounting.Wide.of_eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.of_eventual

/-- info: 'SparseCounting.Wide.ScaledFamily.fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.ScaledFamily.fast

/-- info: 'SparseCounting.Wide.fast_172' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.fast_172

/-- info: 'SparseCounting.Wide.Window.Padding.order_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.order_range

/-- info: 'SparseCounting.Wide.Window.Padding.budget_pow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.budget_pow

/-- info: 'SparseCounting.Wide.Window.Padding.core_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.core_le

/-- info: 'SparseCounting.Wide.Window.Padding.power_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.power_le

/-- info: 'SparseCounting.Wide.Window.Padding.order_budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.order_budget

/-- info: 'SparseCounting.Wide.Window.Padding.base_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.base_log

/-- info: 'SparseCounting.Wide.Window.Padding.layer_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.layer_budget

/-- info: 'SparseCounting.Wide.Window.Padding.to_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Padding.to_run

/-- info: 'SparseCounting.Wide.Window.Tree.LayerAt.weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.LayerAt.weaken

/-- info: 'SparseCounting.Wide.Window.Tree.FiniteLayers.layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.FiniteLayers.layers

/-- info: 'SparseCounting.Wide.Window.Tree.LayerAt.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.LayerAt.run

/-- info: 'SparseCounting.Wide.Window.Tree.Sizes.scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Sizes.scaled

/-- info: 'SparseCounting.Wide.Window.Tree.Sizes.fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Sizes.fast

/-- info: 'SparseCounting.Wide.Window.Tree.RestrictionAt.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.RestrictionAt.layer

/-- info: 'SparseCounting.Wide.Window.Tree.Restrictions.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Restrictions.finite

/-- info: 'SparseCounting.Wide.Window.Tree.Sizes.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Sizes.mono

/-- info: 'SparseCounting.Wide.Window.Tree.Sizes.fast_of_restrictions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Sizes.fast_of_restrictions

/-- info: 'SparseCounting.Wide.Window.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.selection

/-- info: 'SparseCounting.Wide.Window.fast_of_restrictions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.fast_of_restrictions

/-- info: 'SparseCounting.Wide.Window.fast_of_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.fast_of_layers

/-- info: 'SparseCounting.Wide.Window.Tree.share_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.share_product

/-- info: 'SparseCounting.Wide.Window.Tree.edge_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.edge_product

/-- info: 'SparseCounting.Wide.Window.Tree.MapsAt.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.MapsAt.restrict

/-- info: 'SparseCounting.Wide.Window.Tree.Maps.restrictions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Maps.restrictions

/-- info: 'SparseCounting.Wide.Window.fast_of_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.fast_of_maps

/-- info: 'SparseCounting.Wide.Net.mm_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.mm_simple

/-- info: 'SparseCounting.Wide.Net.mm_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.mm_support

/-- info: 'SparseCounting.Wide.Net.leaf_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.leaf_kind

/-- info: 'SparseCounting.Wide.Net.leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.leaves

/-- info: 'SparseCounting.Wide.Window.Family.prod_emptyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.prod_emptyAt

/-- info: 'SparseCounting.Wide.Window.Family.sum_emptyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.sum_emptyAt

/-- info: 'SparseCounting.Wide.Window.Family.prod_singletonAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.prod_singletonAt

/-- info: 'SparseCounting.Wide.Window.Family.prod_prependAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.prod_prependAt

/-- info: 'SparseCounting.Wide.Window.Family.sum_prependAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.sum_prependAt

/-- info: 'SparseCounting.Wide.Window.Family.prod_mergeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.prod_mergeAt

/-- info: 'SparseCounting.Wide.Window.Family.sum_mergeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.sum_mergeAt

/-- info: 'SparseCounting.Wide.Window.Family.every_prependAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.every_prependAt

/-- info: 'SparseCounting.Wide.Window.Family.every_mergeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.every_mergeAt

/-- info: 'SparseCounting.Wide.Window.Tree.composeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.composeAt

/-- info: 'SparseCounting.Wide.Window.Tree.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.compose

/-- info: 'SparseCounting.Wide.Window.Tree.compose_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.compose_counts

/-- info: 'SparseCounting.Wide.Window.Sector.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Sector.ordinary

/-- info: 'SparseCounting.Wide.Window.Sector.switched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Sector.switched

/-- info: 'SparseCounting.Wide.Window.Sector.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Sector.source_eq

/-- info: 'SparseCounting.Wide.Window.Step.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.coefficient

/-- info: 'SparseCounting.Wide.Window.affine_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.affine_power

/-- info: 'SparseCounting.Wide.Window.powered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.powered

/-- info: 'SparseCounting.Wide.Window.Step.entry_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.entry_eq

/-- info: 'SparseCounting.Wide.Window.Step.word_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.word_sum

/-- info: 'SparseCounting.Wide.Window.Step.copies_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.copies_card

/-- info: 'SparseCounting.Wide.Window.Step.isolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.isolate

/-- info: 'SparseCounting.Wide.Window.Step.arrange_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.arrange_val

/-- info: 'SparseCounting.Wide.Window.Step.flip_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.flip_raw

/-- info: 'SparseCounting.Wide.Window.Step.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.grouped

/-- info: 'SparseCounting.Wide.Window.Step.node_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.node_coefficient

/-- info: 'SparseCounting.Wide.Window.Tree.inner_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.inner_card

/-- info: 'SparseCounting.Wide.Window.Tree.copies_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.copies_card

/-- info: 'SparseCounting.Wide.Window.Tree.total_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.total_copies

/-- info: 'SparseCounting.Wide.Window.Tree.total_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.total_scale

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.node_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.node_sum

/-- info: 'SparseCounting.Wide.Net.scheme_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.scheme_of_rel

/-- info: 'SparseCounting.Wide.Net.power_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.power_rel

/-- info: 'SparseCounting.Wide.Window.Tree.all_required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.all_required

/-- info: 'SparseCounting.Wide.Window.Tree.all_produced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.all_produced

/-- info: 'SparseCounting.Wide.Window.Tree.assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.assemble

/-- info: 'SparseCounting.Wide.Cyclo.weight_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.weight_cost

/-- info: 'SparseCounting.Wide.Cyclo.decoder_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.decoder_cost

/-- info: 'SparseCounting.Wide.Cyclo.root_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.root_cost

/-- info: 'SparseCounting.Wide.Cyclo.shared_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.shared_cost

/-- info: 'SparseCounting.Wide.Cyclo.shared_label_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.shared_label_cost

/-- info: 'SparseCounting.Wide.Cyclo.second_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.second_cost

/-- info: 'SparseCounting.Wide.Cyclo.third_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.third_cost

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.dense

/-- info: 'SparseCounting.Wide.Cyclo.BiCost.short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.BiCost.short

/-- info: 'SparseCounting.Wide.Net.points_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.points_coeff

/-- info: 'SparseCounting.Wide.Net.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.root

/-- info: 'SparseCounting.Wide.Cyclo.mixed_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.mixed_cost

/-- info: 'SparseCounting.Wide.Cyclo.repeated_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Cyclo.repeated_cost

/-- info: 'SparseCounting.Wide.Window.Step.inAlphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.inAlphabet

/-- info: 'SparseCounting.Wide.Window.Step.outAlphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.outAlphabet

/-- info: 'SparseCounting.Wide.Window.Sector.unit_ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Sector.unit_ready

/-- info: 'SparseCounting.Wide.Window.Sector.cell_ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Sector.cell_ready

/-- info: 'SparseCounting.Wide.Window.Sector.poly_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Sector.poly_ready

/-- info: 'SparseCounting.Wide.Window.Sector.table_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Sector.table_ready

/-- info: 'SparseCounting.Wide.Window.Sector.shift_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Sector.shift_ready

/-- info: 'SparseCounting.Wide.Window.Sector.aggregate_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Sector.aggregate_build

/-- info: 'SparseCounting.Wide.Window.Sector.recover_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Sector.recover_build

/-- info: 'SparseCounting.Wide.Window.Sector.encode_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Sector.encode_build

/-- info: 'SparseCounting.Wide.Window.Step.feed_ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.feed_ready

/-- info: 'SparseCounting.Wide.Window.Step.inWeight_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.inWeight_build

/-- info: 'SparseCounting.Wide.Window.Step.outWeight_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.outWeight_build

/-- info: 'SparseCounting.Wide.Window.Step.inWeight_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.inWeight_cost

/-- info: 'SparseCounting.Wide.Window.Step.outWeight_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.outWeight_cost

/-- info: 'SparseCounting.Wide.Window.Step.sharedLeg_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.sharedLeg_cost

/-- info: 'SparseCounting.Wide.Window.Step.inLeg_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.inLeg_cost

/-- info: 'SparseCounting.Wide.Window.Step.outLeg_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.outLeg_cost

/-- info: 'SparseCounting.Wide.Window.Step.leg_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.leg_contract

/-- info: 'SparseCounting.Wide.Window.Step.leg_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.leg_sum

/-- info: 'SparseCounting.Wide.Window.Step.node_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.node_eqn

/-- info: 'SparseCounting.Wide.Window.Step.shared_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.shared_card

/-- info: 'SparseCounting.Wide.Window.Step.in_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.in_card

/-- info: 'SparseCounting.Wide.Window.Step.out_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.out_card

/-- info: 'SparseCounting.Wide.Window.Step.nodeFactor_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.nodeFactor_le

/-- info: 'SparseCounting.Wide.Window.Tree.overhead_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.overhead_bound

/-- info: 'SparseCounting.Wide.Window.Tree.maps_of_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.maps_of_nodes

/-- info: 'SparseCounting.Wide.Net.orient_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.orient_conv

/-- info: 'SparseCounting.Wide.Net.orient_spare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.orient_spare

/-- info: 'SparseCounting.Wide.Net.Simple.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.Simple.prod

/-- info: 'SparseCounting.Wide.Net.supports_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.supports_prod

/-- info: 'SparseCounting.Wide.Net.simple_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.simple_pi

/-- info: 'SparseCounting.Wide.Net.supports_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.supports_pi

/-- info: 'SparseCounting.Wide.Net.simple_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.simple_diag

/-- info: 'SparseCounting.Wide.Net.supports_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.supports_diag

/-- info: 'SparseCounting.Wide.Net.simple_spare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.simple_spare

/-- info: 'SparseCounting.Wide.Net.supports_spare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Net.supports_spare

/-- info: 'SparseCounting.Wide.Window.Step.source_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.source_simple

/-- info: 'SparseCounting.Wide.Window.Step.source_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.source_support

/-- info: 'SparseCounting.Wide.Window.Step.source_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.source_kind

/-- info: 'SparseCounting.Wide.Window.Step.child_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.child_kind

/-- info: 'SparseCounting.Wide.Window.Step.target_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.target_kind

/-- info: 'SparseCounting.Wide.Window.Tree.Valid.local_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.Valid.local_map

/-- info: 'SparseCounting.Wide.Window.Tree.maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.maps

/-- info: 'SparseCounting.Wide.fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.fast

/-- info: 'SparseCounting.rectangular_ring_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rectangular_ring_circuit

/-- info: 'SparseCounting.Wide.Window.Step.parent_dims' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.parent_dims

/-- info: 'SparseCounting.Wide.Window.Step.child_dims' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.child_dims

/-- info: 'SparseCounting.Wide.Window.Step.parent_tensor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.parent_tensor

/-- info: 'SparseCounting.Wide.Window.Step.child_tensor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.child_tensor

/-- info: 'SparseCounting.Wide.Window.Step.children_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.children_tensor

/-- info: 'SparseCounting.Wide.Window.Step.entry_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Step.entry_tensor

/-- info: 'SparseCounting.Wide.Window.Family.card_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.card_prepend

/-- info: 'SparseCounting.Wide.Window.Family.card_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Family.card_merge

/-- info: 'SparseCounting.Wide.Window.Tree.fork_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.fork_vertices

/-- info: 'SparseCounting.Wide.Window.Tree.limits.vertices_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Window.Tree.limits.vertices_le

/-- info: 'SparseCounting.Wide.Program.read_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Program.read_cons

/-- info: 'SparseCounting.Wide.Program.map_read' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Program.map_read

/-- info: 'SparseCounting.Wide.Program.map_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Program.map_run

/-- info: 'SparseCounting.Wide.Program.map_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Program.map_eval

/-- info: 'SparseCounting.Wide.Program.extract' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Program.extract

/-- info: 'SparseCounting.Wide.Universal.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.Wide.Universal.program

/-- info: 'SparseCounting.rectangular_ring_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SparseCounting.rectangular_ring_program

import Logarithms
import PointOrbits
import BasisChange

-- OrbitRanks
#print axioms OrbitRanks.eval_single
#print axioms OrbitRanks.admissible_iff_map
#print axioms OrbitRanks.admissible_iff_pencil
#print axioms OrbitRanks.structuralRank_pencil
#print axioms OrbitRanks.rank_base_change
#print axioms OrbitRanks.maximum_generic
#print axioms OrbitRanks.bsw_equivalence
#print axioms OrbitRanks.structuralRank_of_full
#print axioms OrbitRanks.powers_rank
#print axioms OrbitRanks.repeat_rank
#print axioms OrbitRanks.ordinary_rank
#print axioms OrbitRanks.interchange
#print axioms OrbitRanks.pairing_orbit
#print axioms OrbitRanks.atom_conjugate
#print axioms OrbitRanks.pairing_product
#print axioms OrbitRanks.Selection.admissible
#print axioms OrbitRanks.structural_rank
#print axioms OrbitRanks.threshold
#print axioms OrbitRanks.rational_columns
#print axioms OrbitRanks.Selection.rationally_independent
#print axioms OrbitRanks.cyclic_orbit
#print axioms OrbitRanks.root_transport
#print axioms OrbitRanks.prime_eigenbasis
#print axioms OrbitRanks.active_exponents
#print axioms OrbitRanks.five_orbit
#print axioms OrbitRanks.graph_structural
#print axioms OrbitRanks.graph_ordinary
#print axioms OrbitRanks.graph_counterexample
#print axioms OrbitRanks.explicit_matrix

-- DyadicCurve
#print axioms OrbitRanks.DyadicCurve.discriminant
#print axioms OrbitRanks.DyadicCurve.coord
#print axioms OrbitRanks.DyadicCurve.duplicate
#print axioms OrbitRanks.DyadicCurve.two_norm
#print axioms OrbitRanks.DyadicCurve.estimates
#print axioms OrbitRanks.DyadicCurve.R_succ
#print axioms OrbitRanks.DyadicCurve.U_succ
#print axioms OrbitRanks.DyadicCurve.R_zero
#print axioms OrbitRanks.DyadicCurve.R_norm
#print axioms OrbitRanks.DyadicCurve.R_small
#print axioms OrbitRanks.DyadicCurve.U_norm
#print axioms OrbitRanks.DyadicCurve.U_converges
#print axioms OrbitRanks.DyadicCurve.P_infinite
#print axioms OrbitRanks.DyadicCurve.independent
#print axioms OrbitRanks.DyadicCurve.R_Q
#print axioms OrbitRanks.DyadicCurve.U_Q
#print axioms OrbitRanks.DyadicCurve.neg_t
#print axioms OrbitRanks.DyadicCurve.U_neg
#print axioms OrbitRanks.DyadicCurve.rational_limit
#print axioms OrbitRanks.DyadicCurve.R_tendsto
#print axioms OrbitRanks.DyadicCurve.HasLog.small
#print axioms OrbitRanks.DyadicCurve.HasLog.unique
#print axioms OrbitRanks.DyadicCurve.P_hasLog
#print axioms OrbitRanks.DyadicCurve.HasLog.companion
#print axioms OrbitRanks.DyadicCurve.HasLog.opposite
#print axioms OrbitRanks.DyadicCurve.HasLogMatrix.eq
#print axioms OrbitRanks.DyadicCurve.dyadic_pair
#print axioms OrbitRanks.DyadicCurve.counterexample
#print axioms OrbitRanks.DyadicCurve.graph_basis
#print axioms OrbitRanks.DyadicCurve.graph_pencil
#print axioms OrbitRanks.DyadicCurve.function_field_counterexample

-- Transversal
#print axioms OrbitRanks.pool_le
#print axioms OrbitRanks.in_pool
#print axioms OrbitRanks.pool_union
#print axioms OrbitRanks.glue
#print axioms OrbitRanks.choose_reps
#print axioms OrbitRanks.rado
#print axioms OrbitRanks.transversal
#print axioms OrbitRanks.transitive_of_roots
#print axioms OrbitRanks.cyclic_symmetry
#print axioms OrbitRanks.all_bases

-- Evaluation
#print axioms OrbitRanks.rank_after_injection
#print axioms OrbitRanks.spectral_rank
#print axioms OrbitRanks.algebraic_maximum
#print axioms OrbitRanks.pairing_spectral
#print axioms OrbitRanks.spectral_theorem
#print axioms OrbitRanks.evalTable_rank
#print axioms OrbitRanks.evalTable_transitive
#print axioms OrbitRanks.polynomial_images

-- PointOrbits
#print axioms OrbitRanks.SimpleLog.independence
#print axioms OrbitRanks.independence_of_logs
#print axioms OrbitRanks.iterated_eigenvalue
#print axioms OrbitRanks.index_onto
#print axioms OrbitRanks.second_block
#print axioms OrbitRanks.catalan_orbit
#print axioms OrbitRanks.polynomial_points

-- Products
#print axioms OrbitRanks.DyadicCurve.blocks_at
#print axioms OrbitRanks.DyadicCurve.blocks_pencil
#print axioms OrbitRanks.DyadicCurve.direction_at
#print axioms OrbitRanks.DyadicCurve.column_direction
#print axioms OrbitRanks.DyadicCurve.blocks_rank
#print axioms OrbitRanks.DyadicCurve.blocks_full
#print axioms OrbitRanks.DyadicCurve.blocks_structural
#print axioms OrbitRanks.DyadicCurve.blocks_generic
#print axioms OrbitRanks.DyadicCurve.blocks_iff
#print axioms OrbitRanks.DyadicCurve.family_independent
#print axioms OrbitRanks.DyadicCurve.Certified.value
#print axioms OrbitRanks.DyadicCurve.block_logs
#print axioms OrbitRanks.DyadicCurve.product_theorem
#print axioms OrbitRanks.DyadicCurve.arbitrary_gap


-- Logarithms
#print axioms OrbitRanks.DyadicCurve.localLog_limit
#print axioms OrbitRanks.DyadicCurve.Certified.domain
#print axioms OrbitRanks.DyadicCurve.Certified.eval
#print axioms OrbitRanks.DyadicCurve.logMatrix_at
#print axioms OrbitRanks.DyadicCurve.product_logarithms

-- BasisChange
#print axioms OrbitRanks.BasisChange.coefficients
#print axioms OrbitRanks.BasisChange.change_det
#print axioms OrbitRanks.BasisChange.free_entries
#print axioms OrbitRanks.BasisChange.maximum_basis
#print axioms OrbitRanks.BasisChange.one_row
#print axioms OrbitRanks.BasisChange.interval
#print axioms OrbitRanks.BasisChange.no_power
#print axioms OrbitRanks.BasisChange.large_degree
#print axioms OrbitRanks.BasisChange.padic_interval
#print axioms OrbitRanks.BasisChange.pencil_exists
#print axioms OrbitRanks.BasisChange.universal_bounds
#print axioms OrbitRanks.BasisChange.all_bases_iff
#print axioms OrbitRanks.BasisChange.independent_logs

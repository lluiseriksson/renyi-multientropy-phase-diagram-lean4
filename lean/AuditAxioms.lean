import MultiEntropy

/-! Complete axiom audit of EVERY public theorem declaration across all five modules. -/

-- MultiEntropy.Basic (11 public theorems)
#print axioms MultiEntropy.sumList_eq_zero_of_allZero
#print axioms MultiEntropy.sumList_nonneg
#print axioms MultiEntropy.allZero_of_sumList_eq_zero
#print axioms MultiEntropy.offDiagSum_nonneg
#print axioms MultiEntropy.sq_sum_eq_sumSq_add_two_offDiag
#print axioms MultiEntropy.sumSq_le_sq_sum
#print axioms MultiEntropy.sumSq_pos_of_existsPos
#print axioms MultiEntropy.atMostOnePos_of_allZero
#print axioms MultiEntropy.offDiagSum_eq_zero_iff_atMostOnePos
#print axioms MultiEntropy.sumSq_eq_sq_sum_iff_atMostOnePos
#print axioms MultiEntropy.sq_sum_le_len_mul_sumSq

-- MultiEntropy.Theorem1_Renyi2 (7 public theorems)
#print axioms MultiEntropy.renyi2_replica_boundary_sandwich
#print axioms MultiEntropy.renyi2_saturation_iff_rank_le_one
#print axioms MultiEntropy.flat_spectrum_attains_upper_bound
#print axioms MultiEntropy.cluster_C4_strict_deficit_cert
#print axioms MultiEntropy.generic_q4_sandwich_cert
#print axioms MultiEntropy.divisibility_obstruction_2_3
#print axioms MultiEntropy.divisibility_r2_s6_cert

-- MultiEntropy.Theorem2_Contraction (9 public theorems)
#print axioms MultiEntropy.powInt_nonneg
#print axioms MultiEntropy.powInt_pos
#print axioms MultiEntropy.powInt_mul
#print axioms MultiEntropy.powInt_mono
#print axioms MultiEntropy.powInt_strict_mono
#print axioms MultiEntropy.sumWeightedPow_le
#print axioms MultiEntropy.sumWeightedPow_eq_iff
#print axioms MultiEntropy.sumPowList_tensorProd
#print axioms MultiEntropy.ghz_strict_deficit_exponent

-- MultiEntropy.Theorem3_NonPositivity (17 public theorems)
#print axioms MultiEntropy.P2_factorization
#print axioms MultiEntropy.P2_pos_of_ge_two
#print axioms MultiEntropy.P3_factorization
#print axioms MultiEntropy.P3_vanishes_at_3
#print axioms MultiEntropy.P4_neg_at_3
#print axioms MultiEntropy.Eisenstein.zeta_cubed_eq_neg_one
#print axioms MultiEntropy.Eisenstein.zetaBar_cubed_eq_neg_one
#print axioms MultiEntropy.Eisenstein.su3_T3_spectral_traces
#print axioms MultiEntropy.five_pow_odd
#print axioms MultiEntropy.powInt_neg_of_odd
#print axioms MultiEntropy.P5_neg_all_q
#print axioms MultiEntropy.seven_pow_odd
#print axioms MultiEntropy.P6_sign_flip_cert
#print axioms MultiEntropy.P7_neg_all_q
#print axioms MultiEntropy.nine_pow_odd
#print axioms MultiEntropy.P8_neg_at_7
#print axioms MultiEntropy.P9_neg_all_q

-- MultiEntropy.Theorem4_PhaseDiagram (3 public theorems)
#print axioms MultiEntropy.classifyPhase_spec
#print axioms MultiEntropy.classifyPositivity_spec
#print axioms MultiEntropy.jansma_q4_n3_violation_cert

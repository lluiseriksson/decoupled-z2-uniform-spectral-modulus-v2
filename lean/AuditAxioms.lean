/-
  AuditAxioms.lean
  Axiom dependency audit for all 50 audited headline declarations across
  RateCore.lean, TensorAndBoundary.lean, CutoffAndPrefactor.lean,
  PerturbationAndOnsager.lean, and SharpCounterexamples.lean
  (ARR-2026-3EXXMXJD119J1R6R v2).
  Every declaration must depend strictly on Lean 4 core axioms
  [propext, Classical.choice, Quot.sound] with no unproved stubs and no boolean-reflection axioms.
-/

import RateCore
import TensorAndBoundary
import CutoffAndPrefactor
import PerturbationAndOnsager
import SharpCounterexamples

-- RateCore.lean (16 audited headline declarations)
#print axioms RateWithoutExtent.instOrderedFieldQ
#print axioms RateWithoutExtent.matVec_symm
#print axioms RateWithoutExtent.matPowAct_symm
#print axioms RateWithoutExtent.cauchy_schwarz_sq
#print axioms RateWithoutExtent.weighted_cs_sq
#print axioms RateWithoutExtent.schur_test_sq
#print axioms RateWithoutExtent.decKer_eq_hamming
#print axioms RateWithoutExtent.decKer_symm
#print axioms RateWithoutExtent.decKer_rowSum
#print axioms RateWithoutExtent.site_split_normSq
#print axioms RateWithoutExtent.site_split_sum_even
#print axioms RateWithoutExtent.site_split_kernel_normSq
#print axioms RateWithoutExtent.decKer_fluct_bound_zero
#print axioms RateWithoutExtent.decKer_fluct_bound_all_L
#print axioms RateWithoutExtent.decKer_fluct_ratio_form
#print axioms RateWithoutExtent.decKer_specGap_exact_all_beta

-- TensorAndBoundary.lean (12 audited headline declarations)
#print axioms RateWithoutExtent.kron_perron_eigen
#print axioms RateWithoutExtent.kron_fluct_bound
#print axioms RateWithoutExtent.kron_fluct_attained_left
#print axioms RateWithoutExtent.kron_fluct_attained_right
#print axioms RateWithoutExtent.defect_extension_uniform_rate
#print axioms RateWithoutExtent.inhom_decKer_fluct_bound
#print axioms RateWithoutExtent.decKer_pow_fluct_bound
#print axioms RateWithoutExtent.free_partition_exact
#print axioms RateWithoutExtent.free_gibbs_cov_uniform_all_N
#print axioms RateWithoutExtent.free_gibbs_bounded_uniform_all_N
#print axioms RateWithoutExtent.periodic_partition_exact
#print axioms RateWithoutExtent.periodic_single_bond_num_exact
#print axioms RateWithoutExtent.periodic_exceeds_free_strict

-- CutoffAndPrefactor.lean (12 audited headline declarations)
#print axioms RateWithoutExtent.bernoulli_one_add_ge
#print axioms RateWithoutExtent.one_add_pow_mul_one_sub_le
#print axioms RateWithoutExtent.one_add_pow_sub_one_le
#print axioms RateWithoutExtent.walshChar_eigen
#print axioms RateWithoutExtent.walshChar_orth
#print axioms RateWithoutExtent.k_body_walsh_contraction
#print axioms RateWithoutExtent.extensive_mag_corr_exact
#print axioms RateWithoutExtent.intensive_mag_corr_exact
#print axioms RateWithoutExtent.point_mass_chi2_exact
#print axioms RateWithoutExtent.chi2_two_sided_cutoff
#print axioms RateWithoutExtent.tv_upper_cutoff_window
#print axioms RateWithoutExtent.tv_lower_chebyshev_cutoff
#print axioms RateWithoutExtent.hellinger_single_site_bound

-- PerturbationAndOnsager.lean (6 audited headline declarations)
#print axioms RateWithoutExtent.decKer_quadForm_lower_all_beta
#print axioms RateWithoutExtent.weyl_top_rayleigh_lower
#print axioms RateWithoutExtent.weyl_subleading_upper
#print axioms RateWithoutExtent.weyl_additive_stability_envelope
#print axioms RateWithoutExtent.onsager_duality_exact_equiv
#print axioms RateWithoutExtent.onsager_zero_mode_cosh
#print axioms RateWithoutExtent.onsager_dispersion_monotone_and_branch

-- SharpCounterexamples.lean (6 audited headline declarations)
#print axioms RateWithoutExtent.ce1_coupled_L2_refutes_v1_corollaries
#print axioms RateWithoutExtent.ce1_explicit_rational_witness
#print axioms RateWithoutExtent.ce1_ferro_limit_all_L
#print axioms RateWithoutExtent.ce2_neg_beta_sign_flip_and_oscillation
#print axioms RateWithoutExtent.ce3_periodic_antipode_sandwich
#print axioms RateWithoutExtent.ce4_inhom_unbounded_destroys_uniformity
#print axioms RateWithoutExtent.ce5_prefactor_and_chi2_divergence

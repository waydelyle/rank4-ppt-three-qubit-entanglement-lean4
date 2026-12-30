/-
  AxiomAudit.lean
  Explicit `#print axioms` verification for all major public theorems across
  all modules of the pure Init-only Rank4PPT formalization.
  (See also `verification/audit_lean_axioms.py` for exhaustive 100% checking of
  every public and private theorem declaration across all source files.)
  Every theorem MUST depend ONLY on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) -- ZERO `sorryAx`,
  ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms.
-/

import Rank4PPT.OrderedField
import Rank4PPT.PauliAlgebra
import Rank4PPT.SixDimSection
import Rank4PPT.Separability
import Rank4PPT.ClassificationLMM
import Rank4PPT.UnrestrictedProjectors
import Rank4PPT.CertifiedInstances

-- OrderedField core inequalities
#print axioms Rank4PPT.sq_nonneg
#print axioms Rank4PPT.cauchy_schwarz_2d
#print axioms Rank4PPT.amgm3_cube
#print axioms Rank4PPT.sum_sq_three_cs
#print axioms Rank4PPT.two_mul_fAbs_le_add_sq

-- PauliAlgebra sector & classification identities
#print axioms Rank4PPT.secA_sq_eq_secB_sq
#print axioms Rank4PPT.secC_sq_eq_secD_sq
#print axioms Rank4PPT.sec_partition
#print axioms Rank4PPT.sec_anti_AB
#print axioms Rank4PPT.sec_anti_CD
#print axioms Rank4PPT.sec_mul_AC
#print axioms Rank4PPT.rank2_M_sq
#print axioms Rank4PPT.single_XI_anti_ZZXX
#print axioms Rank4PPT.mcbeeF_sq
#print axioms Rank4PPT.mcbeeRho_lorentzQ_boundary
#print axioms Rank4PPT.spin_orthog_3q
#print axioms Rank4PPT.rWord_anticomm_sound_mcbee
#print axioms Rank4PPT.mcbee_five_pairwise_anticomm
#print axioms Rank4PPT.all_eight_pair_patterns_classified

-- SixDimSection exact characterization, necessity, dual witness & sufficiency
#print axioms Rank4PPT.rho6D_trace
#print axioms Rank4PPT.rho6D_symm
#print axioms Rank4PPT.rho6D_ptMask
#print axioms Rank4PPT.rho6D_ptA
#print axioms Rank4PPT.rho6D_ptB
#print axioms Rank4PPT.rho6D_ptC
#print axioms Rank4PPT.dev6D_sq
#print axioms Rank4PPT.rho6D_projector_iff
#print axioms Rank4PPT.rho6D_lorentzQ_general
#print axioms Rank4PPT.rho6D_lorentzQ_boundary
#print axioms Rank4PPT.product_K_contraction
#print axioms Rank4PPT.witness6D_ptMask
#print axioms Rank4PPT.witness6D_complex_lift
#print axioms Rank4PPT.witness6D_sos_identity
#print axioms Rank4PPT.witness6D_nonneg_all_products
#print axioms Rank4PPT.witness6D_universal_contact
#print axioms Rank4PPT.rank4_lmi_iff_det_bound
#print axioms Rank4PPT.triangle_iff_normalized_lmi
#print axioms Rank4PPT.bcOuterT_rank1_unit
#print axioms Rank4PPT.bcPairMat_eq_avg_two_products
#print axioms Rank4PPT.primal_8product_reconstructs_rho6D

-- Separability semantic foundations (PSD, PPT, LMM, ConvexMixture, Witness theorem)
#print axioms Rank4PPT.hermitian_scaled_projector_isPSD
#print axioms Rank4PPT.cmPtMask_hermitian
#print axioms Rank4PPT.isPPT_of_hermitian_all_pt_projector
#print axioms Rank4PPT.convexMixture_tr_eval
#print axioms Rank4PPT.weightedRealSum_sq_le
#print axioms Rank4PPT.witness_not_separable
#print axioms Rank4PPT.rho6D_isPPT
#print axioms Rank4PPT.rho6D_isLMM

-- ClassificationLMM bounds & true two-sided Type II octahedron theorem
#print axioms Rank4PPT.real_part_det_identity
#print axioms Rank4PPT.real_filter_det_product_gt_one
#print axioms Rank4PPT.rank2_det_bound
#print axioms Rank4PPT.mcbee_1pair_sq_identity
#print axioms Rank4PPT.mcbee_product_invariant
#print axioms Rank4PPT.mcbee_fixed_s_cubic_bound
#print axioms Rank4PPT.mcbee_strict_unattainability
#print axioms Rank4PPT.mcbee_cubic_tightness
#print axioms Rank4PPT.bell_quadrilateral_orthogonality
#print axioms Rank4PPT.octahedronRho_trace
#print axioms Rank4PPT.octahedronRho_hermitian
#print axioms Rank4PPT.octahedronRho_lorentzQ
#print axioms Rank4PPT.octahedronRho_ptMask
#print axioms Rank4PPT.octahedronRho_projector
#print axioms Rank4PPT.octahedronRho_all_pt_projector
#print axioms Rank4PPT.octahedronRho_isPPT
#print axioms Rank4PPT.octahedronRho_isLMM
#print axioms Rank4PPT.octahedron_product_bound
#print axioms Rank4PPT.octahedron_witness_necessity
#print axioms Rank4PPT.octahedron_12product_sufficiency
#print axioms Rank4PPT.octahedron_separable_iff
#print axioms Rank4PPT.octahedron_visibility_lower_bound
#print axioms Rank4PPT.octahedron_equal_axis_extremizer

-- UnrestrictedProjectors frontier theorems (Lemma 1, Tilted Type I, Case 2, Case 3, Unequal-Spectrum)
#print axioms Rank4PPT.amgm4_fourth
#print axioms Rank4PPT.cauchy_schwarz_3d
#print axioms Rank4PPT.lemma1_poly_gap
#print axioms Rank4PPT.lemma1_J_bounds
#print axioms Rank4PPT.tiltedTypeIRho_hermitian
#print axioms Rank4PPT.tiltedTypeIRho_trace
#print axioms Rank4PPT.tiltedTypeIRho_all_pt_projector
#print axioms Rank4PPT.tiltedTypeIRho_isPPT
#print axioms Rank4PPT.tiltedTypeIRho_lorentzQ
#print axioms Rank4PPT.tiltedTypeIRho_trAC
#print axioms Rank4PPT.tiltedTypeI_separable_necessity
#print axioms Rank4PPT.case2TypeIIRho_hermitian
#print axioms Rank4PPT.case2TypeIIRho_trace
#print axioms Rank4PPT.case2TypeIIRho_all_pt_projector
#print axioms Rank4PPT.case2TypeIIRho_isPPT
#print axioms Rank4PPT.case2TypeIIRho_lorentzQ
#print axioms Rank4PPT.case2TypeIIRho_trBC
#print axioms Rank4PPT.case2TypeII_separable_necessity
#print axioms Rank4PPT.case3TypeIIRho_hermitian
#print axioms Rank4PPT.case3TypeIIRho_trace
#print axioms Rank4PPT.case3TypeIIRho_all_pt_projector
#print axioms Rank4PPT.case3TypeIIRho_isPPT
#print axioms Rank4PPT.case3TypeIIRho_lorentzQ
#print axioms Rank4PPT.case3TypeIIRho_marginals
#print axioms Rank4PPT.case3_quartic_necessity
#print axioms Rank4PPT.case3_quartic_sufficiency
#print axioms Rank4PPT.case3_cubic_identity
#print axioms Rank4PPT.case3_root_bracket_unique
#print axioms Rank4PPT.case3_global_min_cert
#print axioms Rank4PPT.case3_k76_entangled_at_1001
#print axioms Rank4PPT.case3_k76_rat_gap
#print axioms Rank4PPT.oneSiteFilter_bloch_bound
#print axioms Rank4PPT.oneSiteFilter_conditional_axis_bound
#print axioms Rank4PPT.commonAxis_capacity_bounds

-- CertifiedInstances concrete kernel-checked certificates
#print axioms Rank4PPT.shifts_all_nonzero
#print axioms Rank4PPT.shifts_all_six_pairs_orthogonal
#print axioms Rank4PPT.shifts_all_81_unextendible
#print axioms Rank4PPT.crossing_radii_unit
#print axioms Rank4PPT.crossing_trace
#print axioms Rank4PPT.crossing_projector
#print axioms Rank4PPT.crossing_pt_all_masks
#print axioms Rank4PPT.crossing_lorentzQ
#print axioms Rank4PPT.crossing_threshold_exact
#print axioms Rank4PPT.crossing_dual_contact_any_field
#print axioms Rank4PPT.crossing_isPPT
#print axioms Rank4PPT.crossing_isLMM
#print axioms Rank4PPT.ratCrossLine
#print axioms Rank4PPT.ratCrossNeg
#print axioms Rank4PPT.ratCross_not_separable
#print axioms Rank4PPT.typeII221_unit_sphere
#print axioms Rank4PPT.typeII221_trace
#print axioms Rank4PPT.typeII221_hermitian
#print axioms Rank4PPT.typeII221_all_pt_projector
#print axioms Rank4PPT.typeII221_isPPT
#print axioms Rank4PPT.typeII221_isLMM
#print axioms Rank4PPT.typeII221_exact_threshold
#print axioms Rank4PPT.typeII221_lorentzQ_zero
#print axioms Rank4PPT.typeII221_primal_12product
#print axioms Rank4PPT.typeII221_dual_certificate

/-
Axiom audit: `lake env lean Audit.lean` (or `make audit`). Every theorem of
`CategoricalEcologyProofs` is listed; each must report at most `propext`,
`Classical.choice`, and `Quot.sound`.
-/
import CategoricalEcologyProofs

#print axioms CategoricalEcologyProofs.smoke

-- Faith's PD polymatroid submodularity (BiodiversityMetrics)
#print axioms CategoricalEcologyProofs.activeEdges_empty
#print axioms CategoricalEcologyProofs.activeEdges_mono
#print axioms CategoricalEcologyProofs.activeEdges_union
#print axioms CategoricalEcologyProofs.activeEdges_inter_subset
#print axioms CategoricalEcologyProofs.faithPD_empty
#print axioms CategoricalEcologyProofs.faithPD_nonneg
#print axioms CategoricalEcologyProofs.faithPD_monotone
#print axioms CategoricalEcologyProofs.faithPD_submodular
#print axioms CategoricalEcologyProofs.faithPD_diminishing_returns
#print axioms CategoricalEcologyProofs.faithPD_subadditive

-- Tropical wildfire MTT & asymmetric Lawvere metric (LandscapeDisturbance)
#print axioms CategoricalEcologyProofs.mttRelax_le_init
#print axioms CategoricalEcologyProofs.mttRelax_le_step
#print axioms CategoricalEcologyProofs.mttRelax_mono
#print axioms CategoricalEcologyProofs.mttIter_mono_cost
#print axioms CategoricalEcologyProofs.mttIter_mono_init
#print axioms CategoricalEcologyProofs.mttIter_antitone_steps
#print axioms CategoricalEcologyProofs.mttFixedPoint_triangle
#print axioms CategoricalEcologyProofs.mttFixedPoint_le_mttIter
#print axioms CategoricalEcologyProofs.mttBellmanFP_nonneg_of_pos_offdiag
#print axioms CategoricalEcologyProofs.mttBellmanFP_mono_of_pos_offdiag
#print axioms CategoricalEcologyProofs.mttBellmanFP_unique_of_pos_offdiag
#print axioms CategoricalEcologyProofs.mttBellmanFP_triangle_all

-- Opinion pooling, Genest (1984) external Bayesianity, Cooke KL & AHP 1-cocycle (ExpertElicitation)
#print axioms CategoricalEcologyProofs.linearPool_nonneg
#print axioms CategoricalEcologyProofs.linearPool_normalised
#print axioms CategoricalEcologyProofs.linearPool_unanimity
#print axioms CategoricalEcologyProofs.prodPool_external_bayesianity
#print axioms CategoricalEcologyProofs.ahp_cocycle_consistent
#print axioms CategoricalEcologyProofs.ahp_cocycle_iff_ratio
#print axioms CategoricalEcologyProofs.logPool_external_bayesianity
#print axioms CategoricalEcologyProofs.cooke_kl_nonneg
#print axioms CategoricalEcologyProofs.linearPool_not_externally_bayesian

-- Blackwell monitoring dominance (EcologicalMonitoring) & Weitzman discounting (EcosystemEnergetics)
#print axioms CategoricalEcologyProofs.monitoring_garbling_refl
#print axioms CategoricalEcologyProofs.monitoring_garbling_trans
#print axioms CategoricalEcologyProofs.monitoring_edna_degradation
#print axioms CategoricalEcologyProofs.monitoring_evsi_monotone
#print axioms CategoricalEcologyProofs.monitoring_parallel_dominates_left
#print axioms CategoricalEcologyProofs.monitoring_parallel_dominates_right
#print axioms CategoricalEcologyProofs.monitoring_parallel_strict_witness
#print axioms CategoricalEcologyProofs.weitzman_discount_supermultiplicative

-- Proved Wave 5 JSON certificate checkers
#print axioms CategoricalEcologyProofs.Certificate.RawVCG.accepts_sound
#print axioms CategoricalEcologyProofs.Certificate.RawShapleyCore.accepts_sound
#print axioms CategoricalEcologyProofs.Certificate.RawFaithPD.accepts_sound
#print axioms CategoricalEcologyProofs.Certificate.RawMTTMonotonicity.accepts_sound
#print axioms CategoricalEcologyProofs.Certificate.RawPoolingBayesianity.accepts_sound
#print axioms CategoricalEcologyProofs.Certificate.RawBlackwellMonitoring.accepts_sound

```@meta
CurrentModule = CategoricalEcology
```

# CategoricalEcology.jl

`CategoricalEcology.jl` is the unified applied-category-theory companion package for Waves
1–3 of the `ecorecipes` Julia 1.13 ecological modelling ecosystem.

## Getting started

New to compositional ecological modelling? Start with the worked tutorial
[Gluing habitat patches: modular landscape connectivity with open resistor networks](tutorials/01_gluing_habitat_patches.md),
which builds two 2D habitat patches, glues them along shared boundary ports, verifies that
reducing then gluing equals gluing then reducing, and compares management scenarios using a
reusable patch summary.

Every Wave 1–3 domain package stays strictly **Catlab-free, GATlab-free, ACSets-free, and
proof-free** (ADR 0009). Loading `CategoricalEcology.jl` alongside any subset of the domain
packages activates zero-overwrite weak-dependency extensions unifying them under:

1. **Structured & Decorated Cospans** (`OpenResistorCospan`, `OpenReserveCospan`,
   `OpenStockFlowCospan`, `OpenWatershedCospan`, `OpenFireCospan`, `OpenBipartiteCospan`,
   `OpenTransferCospan`, `OpenPetriCospan`, `OpenKnowledgeGraphCospan`).
2. **Lawvere ``[0, \infty]``-Enriched Categories** (`LawvereCategory`, `tropical_closure`,
   Leinster `change_of_base`, and `enriched_magnitude`).
3. **Polymatroids, Presheaves, Coalgebras, Retention Monoids, Optics & Pipelines**
   (`PolymatroidFunctor`, `SpatialPresheaf`, `ConceptionPresheaf`, `BeliefCoalgebra`,
   `BottleneckRetentionMonoid`, `DirectionalAdaptiveFunctor`, `ProvenanceGradeLattice`,
   `MetaPoolingFunctor`, `MarkovInterventionDiagram`, `TransportabilityMorphism`,
   `SelectionTradeoffOptic`, `ShapleyAllocationFunctor`, `EcologicalPipeline`).
4. **Conception Presheaves & Conceptual Slippage (Wave 8)** (`ConceptionPresheaf`,
   `conception_presheaf`, `optimal_subpresheaf`, `conception_global_sections`,
   `ConceptualSlippageReport`, `check_conceptual_slippage`, `commitment_presheaf_audit`),
   operationalising Newman & Peres-Neto (2026, *Ecological Monographs*,
   `10.1002/ecm.70098`, Fig. 3) by casting conceptual slippage as broken naturality and
   conception-unanimous decisions as global sections.
5. **Native Open Petri Nets & Boolean-to-ODE Commuting Square (Wave 9)**
   (`SchPetriNet`, `PetriNet`, `OpenPetriCospan`, `open_petri_cospan`,
   `stoichiometry_matrix`, `check_pinvariant`, `mass_action_ode`, `to_petri_net`,
   `check_boolecube_petri_commutation`, `check_sign_functor_naturality`,
   `to_stockflow_net`), formalising the exact commuting functor square
   ``\mathbf{MassAction} \circ F_{\mathrm{Petri}}^{\mathrm{minterm}} = \mathbf{BooleCube}``
   (Gaucherel & Pommereau 2019; Baez & Pollard 2017; Wittmann et al. 2009) via
   zero-overwrite weak-dependency extension #22 (`LogicalEcologicalNetworks.jl`) without
   any external `AlgebraicPetri` dependency.
6. **Typed Ecological Knowledge Graph Cospans (Wave 11D)**
   (`OpenKnowledgeGraphCospan`, `open_knowledge_graph_cospan`, `to_ecological_graph`,
   `to_open_ecological_graph`), lifting `EcologicalKnowledgeGraphs.EcoKnowledgeGraph`
   (preserving entity labels, entity kinds, directed relation types, and attached
   `ModelProvenance` `EvidenceLedger` / `CommitmentLedger` metadata) and signed
   `EcologicalKnowledgeGraphs.BBNetModel` networks into composable Catlab
   `EcologicalGraph` ACSets via zero-overwrite weak-dependency extension #23.
7. **Exact Rational Lean 4 Certificates** (`proofs/` + `lake exe check_certificate` covering
   11 schemas and 22 fixtures across 23 simultaneous weak-dependency extensions, with
   16/16 ShadowBench SA-PASS claims).

```@meta
CurrentModule = CategoricalEcology
```

# CategoricalEcology.jl

`CategoricalEcology.jl` is the unified applied-category-theory companion package for Waves
1–3 of the `ecorecipes` Julia 1.13 ecological modelling ecosystem.

Every Wave 1–3 domain package stays strictly **Catlab-free, GATlab-free, ACSets-free, and
proof-free** (ADR 0009). Loading `CategoricalEcology.jl` alongside any subset of the domain
packages activates zero-overwrite weak-dependency extensions unifying them under:

1. **Structured & Decorated Cospans** (`OpenResistorCospan`, `OpenReserveCospan`,
   `OpenStockFlowCospan`, `OpenWatershedCospan`, `OpenFireCospan`, `OpenBipartiteCospan`,
   `OpenTransferCospan`).
2. **Lawvere ``[0, \infty]``-Enriched Categories** (`LawvereCategory`, `tropical_closure`,
   Leinster `change_of_base`, and `enriched_magnitude`).
3. **Polymatroids, Presheaves, Coalgebras, Retention Monoids, Optics & Pipelines**
   (`PolymatroidFunctor`, `SpatialPresheaf`, `BeliefCoalgebra`, `BottleneckRetentionMonoid`,
   `DirectionalAdaptiveFunctor`, `ProvenanceGradeLattice`, `MetaPoolingFunctor`,
   `MarkovInterventionDiagram`, `TransportabilityMorphism`, `SelectionTradeoffOptic`,
   `ShapleyAllocationFunctor`, `EcologicalPipeline`).
4. **Exact Rational Lean 4 Certificates** (`proofs/` + `lake exe check_certificate` covering
   9 schemas and 18 fixtures across 21 simultaneous weak-dependency extensions).

```@meta
CurrentModule = CategoricalEcology
```

# Structured & Decorated Ecological Cospans

All nine open ecological network types inherit from [`AbstractOpenEcologicalSystem`](@ref)
and share the Catlab interface `dom`, `codom`, `apex`, `legs`, `feet`, `ports`, `compose`
(also via qualified `Catlab.Theories.⋅`), `otimes` (`⊗`), and `oapply`:

- [`OpenResistorCospan`](@ref): Baez–Fong open resistor networks backed by
  [`EcologicalGraph`](@ref) with exact Schur-complement [`kron_reduce`](@ref) and Catlab
  `@relation` undirected wiring diagram composition (`oapply`).
- [`OpenReserveCospan`](@ref): Spatial conservation planning regions with boundary-length
  gluing and lax monoidal [`pareto_minkowski_sum`](@ref).
- [`OpenStockFlowCospan`](@ref): Baez et al. (2023) open stock-and-flow diagrams backed
  by [`StockFlowNet`](@ref), stoichiometric mass conservation [`is_mass_conserving`](@ref),
  and `SubStoch` [`leontief_morphism`](@ref).
- [`OpenWatershedCospan`](@ref): Dendritic drainage DAG cospans from
  `LandscapeDisturbance.StreamNetwork`.
- [`OpenFireCospan`](@ref): Asymmetric anisotropic minimum-travel-time wildfire cospans
  from `LandscapeDisturbance.FireLandscape`.
- [`OpenBipartiteCospan`](@ref): Weighted bipartite ecological interaction cospans from
  `BipartiteEcologicalNetworks.BipartiteNetwork` and `WeightedBipartiteNetwork`, supporting
  bipartite-preserving gluing, Barber null-model balance auditing
  ([`barber_modularity_audit`](@ref)), and mutualistic feasibility cones
  ([`mutualistic_feasibility_cone`](@ref)).
- [`OpenTransferCospan`](@ref): Cross-taxon proxy transfer cospans from
  `EcologicalMetaAnalysis.ProxyTransferModel` via [`meta_transfer_cospan`](@ref), composing
  directional bias shift intervals by Minkowski addition and variance inflation
  multiplicatively.
- [`OpenPetriCospan`](@ref): Native Catlab/ACSets Baez–Pollard open Petri net cospans
  backed by [`PetriNet`](@ref) (zero external `AlgebraicPetri` dependency), supporting
  [`stoichiometry_matrix`](@ref), exact [`check_pinvariant`](@ref), exact rational
  [`mass_action_ode`](@ref), Catlab `@relation` `oapply`, and `LogicalEcologicalNetworks.jl`
  lifting via [`to_petri_net`](@ref), [`check_boolecube_petri_commutation`](@ref),
  [`check_sign_functor_naturality`](@ref), and [`to_stockflow_net`](@ref).
- [`OpenKnowledgeGraphCospan`](@ref): Composable ecological knowledge graph and signed
  `bbnet` cospans backed by [`EcologicalGraph`](@ref) (`SchEcologicalGraph`), lifted from
  `EcologicalKnowledgeGraphs.EcoKnowledgeGraph` and `EcologicalKnowledgeGraphs.BBNetModel`
  via [`open_knowledge_graph_cospan`](@ref), [`to_ecological_graph`](@ref), and
  [`to_open_ecological_graph`](@ref) while preserving entity labels, entity kinds, directed
  relation types, signed weights, and attached `ModelProvenance` ledgers across `compose`,
  `otimes`, and Catlab `@relation` `oapply`.

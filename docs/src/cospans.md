```@meta
CurrentModule = CategoricalEcology
```

# Structured & Decorated Ecological Cospans

All five open ecological network types inherit from [`AbstractOpenEcologicalSystem`](@ref)
and share the Catlab interface `dom`, `codom`, `apex`, `legs`, `feet`, `ports`, `compose`
(`⋅`), `otimes` (`⊗`), and `oapply`:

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

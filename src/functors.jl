#=
Unified categorical functors across Waves 1–3:
- Submodular polymatroids (`BiodiversityMetrics.PhyloTree` -> Faith's PD)
- Spatial presheaves (`EcologicalDistributionModels.EnvironmentalGrid`)
- Belief coalgebras & parametric Bellman lenses (`AdaptiveManagement.EcologicalPOMDP` / `MDP`)
- Compositional coarsening-bound & provenance pipelines across all waves
=#

# ----------------------------------------------------------------------------
# 1. Submodular Polymatroid Functor (Faith's PD, BiodiversityMetrics)
# ----------------------------------------------------------------------------

"""
    PolymatroidFunctor{T<:Real}

A finite monotone submodular rank functor `rk : P(X) → ℝ≥0` represented by ground elements
`elements::Vector{Symbol}`, edge/atom weights `weights::Vector{T}`, and incidence sets
`support::Vector{Vector{Int}}` so that `rk(S) = ∑_{e ∈ ⋃_{i ∈ S} support[i]} weights[e]`.

Models Faith's Phylogenetic Diversity (`BiodiversityMetrics.PhyloTree`), guaranteeing
exact polymatroid monotonicity and submodularity (proved in Lean 4 in `Finite/FaithPD.lean`).
"""
struct PolymatroidFunctor{T<:Real}
    elements::Vector{Symbol}
    edge_names::Vector{Symbol}
    weights::Vector{T}
    support::Vector{Vector{Int}}
    name::Symbol
    function PolymatroidFunctor{T}(elements::AbstractVector{Symbol},
                                   edge_names::AbstractVector{Symbol},
                                   weights::AbstractVector{<:Real},
                                   support::AbstractVector{<:AbstractVector{<:Integer}};
                                   name::Symbol=:polymatroid) where {T<:Real}
        length(edge_names) == length(weights) ||
            throw(ArgumentError("edge_names and weights must have identical length"))
        length(elements) == length(support) ||
            throw(ArgumentError("elements and support must have identical length"))
        w = T.(collect(weights))
        all(>=(zero(T)), w) ||
            throw(ArgumentError("polymatroid weights must be non-negative"))
        m = length(w)
        sup = Vector{Vector{Int}}(undef, length(support))
        for (i, s) in enumerate(support)
            vs = sort!(unique(Int.(collect(s))))
            all(e -> 1 <= e <= m, vs) ||
                throw(ArgumentError("support edge index out of range 1:$m"))
            sup[i] = vs
        end
        return new{T}(collect(Symbol, elements), collect(Symbol, edge_names), w, sup, name)
    end
end

function PolymatroidFunctor(elements::AbstractVector{Symbol},
                            edge_names::AbstractVector{Symbol},
                            weights::AbstractVector{T},
                            support::AbstractVector{<:AbstractVector{<:Integer}};
                            name::Symbol=:polymatroid) where {T<:Real}
    return PolymatroidFunctor{T}(elements, edge_names, weights, support; name=name)
end

"""
    polymatroid_rank(P::PolymatroidFunctor{T}, subset) -> T

Evaluate the submodular rank `rk(subset) = ∑_{e ∈ ⋃_{i ∈ subset} support[i]} weights[e]`.
`subset` may be a collection of element indices (`Integer`) or element names (`Symbol`).
"""
function polymatroid_rank(P::PolymatroidFunctor{T}, subset) where {T<:Real}
    idxs = if isempty(subset)
        Int[]
    elseif first(subset) isa Symbol
        imap = Dict(nm => i for (i, nm) in enumerate(P.elements))
        [imap[s] for s in subset]
    else
        Int.(collect(subset))
    end
    active = falses(length(P.weights))
    for i in idxs
        for e in P.support[i]
            active[e] = true
        end
    end
    tot = zero(T)
    for e in eachindex(P.weights)
        active[e] && (tot += P.weights[e])
    end
    return tot
end

"""
    check_submodularity(P::PolymatroidFunctor, A, B; atol=1e-12) -> NamedTuple

Verify exact polymatroid submodularity `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)`.
"""
function check_submodularity(P::PolymatroidFunctor{T}, A, B;
                             atol::Real=(T <: Rational || T <: Integer) ? 0 : 1e-12) where {T<:Real}
    sA = collect(A)
    sB = collect(B)
    rA = polymatroid_rank(P, sA)
    rB = polymatroid_rank(P, sB)
    rU = polymatroid_rank(P, union(sA, sB))
    rI = polymatroid_rank(P, intersect(sA, sB))
    lhs = rU + rI
    rhs = rA + rB
    return (rk_A=rA, rk_B=rB, rk_union=rU, rk_inter=rI,
            slack=(rhs - lhs), submodular=(lhs <= rhs + atol))
end

"""
    as_polymatroid(tree; kwargs...) -> PolymatroidFunctor

Lift a `BiodiversityMetrics.PhyloTree` into a [`PolymatroidFunctor`](@ref) whose rank
recovers exact `BiodiversityMetrics.faith_pd`. Requires `using BiodiversityMetrics`.
"""
function as_polymatroid(tree; kwargs...)
    ext = _require_ext(:CategoricalEcologyBiodiversityMetricsExt,
                       :as_polymatroid, :BiodiversityMetrics)
    return ext._as_polymatroid_impl(tree; kwargs...)
end

# ----------------------------------------------------------------------------
# 2. Spatial Presheaf Functor (EcologicalDistributionModels)
# ----------------------------------------------------------------------------

"""
    SpatialPresheaf

Wraps an `EcologicalDistributionModels.EnvironmentalGrid` as a contravariant presheaf on
open subgrids `O(D)ᵒᵖ`, supporting restriction morphisms and naturality checks against
spatial predictions.
"""
struct SpatialPresheaf
    grid::Any
    name::Symbol
end

"""
    as_spatial_presheaf(grid; name=:spatial_presheaf) -> SpatialPresheaf

Lift an `EcologicalDistributionModels.EnvironmentalGrid` into a [`SpatialPresheaf`](@ref).
Requires `using EcologicalDistributionModels`.
"""
function as_spatial_presheaf(grid; name::Symbol=:spatial_presheaf)
    ext = _require_ext(:CategoricalEcologyEDMExt,
                       :as_spatial_presheaf, :EcologicalDistributionModels)
    return ext._as_spatial_presheaf_impl(grid; name=name)
end

"""
    check_presheaf_naturality(ps::SpatialPresheaf, model, x_bounds, y_bounds; scale=:response, atol=1e-10)

Verify contravariant presheaf naturality of spatial prediction under sub-domain restriction:
`spatial_predict(model, restrict_grid(g, xb, yb)) == restrict(spatial_predict(model, g))`.
Requires `using EcologicalDistributionModels`.
"""
function check_presheaf_naturality(ps::SpatialPresheaf, model, x_bounds, y_bounds;
                                   kwargs...)
    ext = _require_ext(:CategoricalEcologyEDMExt,
                       :check_presheaf_naturality, :EcologicalDistributionModels)
    return ext._check_presheaf_naturality_impl(ps, model, x_bounds, y_bounds; kwargs...)
end

# ----------------------------------------------------------------------------
# 3. Belief Coalgebra & Bellman Parametric Lens (AdaptiveManagement)
# ----------------------------------------------------------------------------

"""
    BeliefCoalgebra

Wraps an `AdaptiveManagement.EcologicalMDP` or `EcologicalPOMDP` as a `D(S)`-coalgebra
with exact Bayesian disintegration and parametric stochastic Bellman backup lens.
"""
struct BeliefCoalgebra
    model::Any
    kind::Symbol
    name::Symbol
end

"""
    as_belief_coalgebra(model; name=:belief_coalgebra) -> BeliefCoalgebra

Lift an `AdaptiveManagement.EcologicalMDP` or `EcologicalPOMDP` into a
[`BeliefCoalgebra`](@ref). Requires `using AdaptiveManagement`.
"""
function as_belief_coalgebra(model; name::Symbol=:belief_coalgebra)
    ext = _require_ext(:CategoricalEcologyAdaptiveManagementExt,
                       :as_belief_coalgebra, :AdaptiveManagement)
    return ext._as_belief_coalgebra_impl(model; name=name)
end

"""
    bellman_lens(bc::BeliefCoalgebra) -> NamedTuple

Return the bidirectional stochastic Bellman lens `(forward, backward, backup, discount)`
for `bc`. Requires `using AdaptiveManagement`.
"""
function bellman_lens(bc::BeliefCoalgebra)
    ext = _require_ext(:CategoricalEcologyAdaptiveManagementExt,
                       :bellman_lens, :AdaptiveManagement)
    return ext._bellman_lens_impl(bc)
end

# ----------------------------------------------------------------------------
# 4. Domain-Specific Weakdep Stubs (Closure, Fire Cost, Pareto, Provenance)
# ----------------------------------------------------------------------------

"""
    closure_operator(dem; epsilon=0.0)

Apply the Priority-Flood Kuratowski/Moore closure operator (`LandscapeDisturbance.fill_depressions`)
and return `(closed_dem, extensive, idempotent)`. Requires `using LandscapeDisturbance`.
"""
function closure_operator(dem; kwargs...)
    ext = _require_ext(:CategoricalEcologyLandscapeDisturbanceExt,
                       :closure_operator, :LandscapeDisturbance)
    return ext._closure_operator_impl(dem; kwargs...)
end

"""
    pareto_frontier_value(cospan_or_frontier; kwargs...)

Lift an [`OpenReserveCospan`](@ref) or `ConservationPlanning.BudgetFrontier` into a
`CategoricalDecisionAnalysis.ParetoFrontValue`. Requires `using CategoricalDecisionAnalysis`.
"""
function pareto_frontier_value(x; kwargs...)
    ext = _require_ext(:CategoricalEcologyCDAExt,
                       :pareto_frontier_value, :CategoricalDecisionAnalysis)
    return ext._pareto_frontier_value_impl(x; kwargs...)
end

# ----------------------------------------------------------------------------
# 5. Cross-Scale Ecological Pipeline & Coarsening-Bound Composition
# ----------------------------------------------------------------------------

"""
    EcologicalPipeline

An auditable multi-stage ecological management pipeline chaining arbitrary Wave 1–3 stages
(`Monitoring -> SDM -> Connectivity -> Disturbance -> Reserve -> Adaptive Control -> Decision`),
aggregating `ResilienceCore.CoarseningBound`s associatively via `ResilienceCore.compose_bounds`
and merging `ResilienceCore.ModelLedger` provenance records.
"""
struct EcologicalPipeline
    name::Symbol
    stages::Vector{Symbol}
    bounds::Vector{ResilienceCore.CoarseningBound}
    ledger::ResilienceCore.ModelLedger
end

function EcologicalPipeline(name::Symbol,
                            stages::AbstractVector{Symbol},
                            bounds::AbstractVector{ResilienceCore.CoarseningBound};
                            ledgers::AbstractVector{ResilienceCore.ModelLedger}=ResilienceCore.ModelLedger[])
    bvec = collect(ResilienceCore.CoarseningBound, bounds)
    lvec = !isempty(ledgers) ? collect(ResilienceCore.ModelLedger, ledgers) :
           ResilienceCore.ModelLedger[ResilienceCore.derivation_ledger(b) for b in bvec]
    merged = if isempty(lvec)
        ResilienceCore.ModelLedger(name, ResilienceCore.DerivationEvent[],
                                   Dict{Symbol,Any}())
    else
        ev = ResilienceCore.DerivationEvent(:compose, name;
                                            inputs=[l.model_name for l in lvec],
                                            verification=:checked_runtime,
                                            note="composed EcologicalPipeline")
        ResilienceCore.merge_ledgers(name, lvec, ev)
    end
    return EcologicalPipeline(name, collect(Symbol, stages), bvec, merged)
end

"""
    compose_coarsening_bounds(bounds::AbstractVector{ResilienceCore.CoarseningBound}) -> ResilienceCore.CoarseningBound

Associatively compose a chain of `ResilienceCore.CoarseningBound`s across ecological
pipeline stages.
"""
function compose_coarsening_bounds(bounds::AbstractVector{ResilienceCore.CoarseningBound})
    isempty(bounds) && throw(ArgumentError("bounds must be non-empty"))
    return reduce(ResilienceCore.compose_bounds, bounds)
end

function compose(a::EcologicalPipeline, b::EcologicalPipeline)
    return EcologicalPipeline(Symbol(a.name, :_, b.name),
                              vcat(a.stages, b.stages),
                              vcat(a.bounds, b.bounds);
                              ledgers=[a.ledger, b.ledger])
end

"""
    total_pipeline_error(p::EcologicalPipeline) -> Float64

Return the composed upper bound on total coarsening error across all stages of `p`.
"""
function total_pipeline_error(p::EcologicalPipeline)
    isempty(p.bounds) && return 0.0
    return compose_coarsening_bounds(p.bounds).error_bound
end

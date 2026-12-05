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
struct PolymatroidFunctor{T <: Real}
    elements::Vector{Symbol}
    edge_names::Vector{Symbol}
    weights::Vector{T}
    support::Vector{Vector{Int}}
    name::Symbol
    function PolymatroidFunctor{T}(
            elements::AbstractVector{Symbol},
            edge_names::AbstractVector{Symbol},
            weights::AbstractVector{<:Real},
            support::AbstractVector{<:AbstractVector{<:Integer}};
            name::Symbol = :polymatroid
        ) where {T <: Real}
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

function PolymatroidFunctor(
        elements::AbstractVector{Symbol},
        edge_names::AbstractVector{Symbol},
        weights::AbstractVector{T},
        support::AbstractVector{<:AbstractVector{<:Integer}};
        name::Symbol = :polymatroid
    ) where {T <: Real}
    return PolymatroidFunctor{T}(elements, edge_names, weights, support; name = name)
end

"""
    polymatroid_rank(P::PolymatroidFunctor{T}, subset) -> T

Evaluate the submodular rank `rk(subset) = ∑_{e ∈ ⋃_{i ∈ subset} support[i]} weights[e]`.
`subset` may be a collection of element indices (`Integer`) or element names (`Symbol`).
"""
function polymatroid_rank(P::PolymatroidFunctor{T}, subset) where {T <: Real}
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

Verify exact polymatroid submodularity `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)`, returning
`(rk_A, rk_B, rk_union, rk_inter, slack, submodular, all_pass)`.
"""
function check_submodularity(
        P::PolymatroidFunctor{T}, A, B;
        atol::Real = (T <: Rational || T <: Integer) ? 0 : 1.0e-12
    ) where {T <: Real}
    sA = collect(A)
    sB = collect(B)
    rA = polymatroid_rank(P, sA)
    rB = polymatroid_rank(P, sB)
    rU = polymatroid_rank(P, union(sA, sB))
    rI = polymatroid_rank(P, intersect(sA, sB))
    lhs = rU + rI
    rhs = rA + rB
    sub_ok = Bool(lhs <= rhs + atol)
    return (
        rk_A = rA, rk_B = rB, rk_union = rU, rk_inter = rI,
        slack = (rhs - lhs), submodular = sub_ok, all_pass = sub_ok,
    )
end

"""
    as_polymatroid(tree; kwargs...) -> PolymatroidFunctor

Lift a `BiodiversityMetrics.PhyloTree` into a [`PolymatroidFunctor`](@ref) whose rank
recovers exact `BiodiversityMetrics.faith_pd`. Requires `using BiodiversityMetrics`.
"""
function as_polymatroid(tree; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyBiodiversityMetricsExt,
        :as_polymatroid, :BiodiversityMetrics
    )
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
function as_spatial_presheaf(grid; name::Symbol = :spatial_presheaf)
    ext = _require_ext(
        :CategoricalEcologyEDMExt,
        :as_spatial_presheaf, :EcologicalDistributionModels
    )
    return ext._as_spatial_presheaf_impl(grid; name = name)
end

function _resolve_presheaf_scale(
        scale::Union{Nothing, Symbol},
        type::Union{Nothing, Symbol}
    )
    if scale !== nothing && type !== nothing && scale !== type
        throw(ArgumentError("conflicting keyword arguments: scale=:$scale and type=:$type"))
    end
    return scale !== nothing ? scale : (type !== nothing ? type : :response)
end

"""
    check_presheaf_naturality(ps::SpatialPresheaf, model, x_bounds, y_bounds;
                              scale=nothing, type=nothing, atol=1e-10) -> NamedTuple

Verify contravariant presheaf naturality of spatial prediction under sub-domain restriction:
`spatial_predict(model, restrict_grid(g, xb, yb)) == restrict(spatial_predict(model, g))`.
Accepts canonical prediction scale keyword `scale` (defaulting to `:response`) as well as
the backward-compatible alias `type`; passing conflicting values for `scale` and `type`
throws `ArgumentError`. Returns `(natural, all_pass, max_diff, restricted_grid,
pred_restricted, pred_sliced)`. Requires `using EcologicalDistributionModels`.
"""
function check_presheaf_naturality(
        ps::SpatialPresheaf, model, x_bounds, y_bounds;
        scale::Union{Nothing, Symbol} = nothing,
        type::Union{Nothing, Symbol} = nothing,
        atol::Real = 1.0e-10
    )
    ext = _require_ext(
        :CategoricalEcologyEDMExt,
        :check_presheaf_naturality, :EcologicalDistributionModels
    )
    return ext._check_presheaf_naturality_impl(
        ps, model, x_bounds, y_bounds;
        scale = scale, type = type, atol = atol
    )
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
function as_belief_coalgebra(model; name::Symbol = :belief_coalgebra)
    ext = _require_ext(
        :CategoricalEcologyAdaptiveManagementExt,
        :as_belief_coalgebra, :AdaptiveManagement
    )
    return ext._as_belief_coalgebra_impl(model; name = name)
end

"""
    bellman_lens(bc::BeliefCoalgebra) -> NamedTuple

Return the bidirectional stochastic Bellman lens `(forward, backward, backup, discount)`
for `bc`. Requires `using AdaptiveManagement`.
"""
function bellman_lens(bc::BeliefCoalgebra)
    ext = _require_ext(
        :CategoricalEcologyAdaptiveManagementExt,
        :bellman_lens, :AdaptiveManagement
    )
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
    ext = _require_ext(
        :CategoricalEcologyLandscapeDisturbanceExt,
        :closure_operator, :LandscapeDisturbance
    )
    return ext._closure_operator_impl(dem; kwargs...)
end

"""
    pareto_frontier_value(cospan_or_frontier; kwargs...)

Lift an [`OpenReserveCospan`](@ref) or `ConservationPlanning.BudgetFrontier` into a
`CategoricalDecisionAnalysis.ParetoFrontValue`. Requires `using CategoricalDecisionAnalysis`.
"""
function pareto_frontier_value(x; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyCDAExt,
        :pareto_frontier_value, :CategoricalDecisionAnalysis
    )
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

function EcologicalPipeline(
        name::Symbol,
        stages::AbstractVector{Symbol},
        bounds::AbstractVector{ResilienceCore.CoarseningBound};
        ledgers::AbstractVector{ResilienceCore.ModelLedger} = ResilienceCore.ModelLedger[]
    )
    bvec = collect(ResilienceCore.CoarseningBound, bounds)
    lvec = !isempty(ledgers) ? collect(ResilienceCore.ModelLedger, ledgers) :
        ResilienceCore.ModelLedger[ResilienceCore.derivation_ledger(b) for b in bvec]
    merged = if isempty(lvec)
        ResilienceCore.ModelLedger(
            name, ResilienceCore.DerivationEvent[],
            Dict{Symbol, Any}()
        )
    else
        ev = ResilienceCore.DerivationEvent(
            :compose, name;
            inputs = [l.model_name for l in lvec],
            verification = :checked_runtime,
            note = "composed EcologicalPipeline"
        )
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
    return EcologicalPipeline(
        Symbol(a.name, :_, b.name),
        vcat(a.stages, b.stages),
        vcat(a.bounds, b.bounds);
        ledgers = [a.ledger, b.ledger]
    )
end

"""
    total_pipeline_error(p::EcologicalPipeline) -> Float64

Return the composed upper bound on total coarsening error across all stages of `p`.
"""
function total_pipeline_error(p::EcologicalPipeline)
    isempty(p.bounds) && return 0.0
    return compose_coarsening_bounds(p.bounds).error_bound
end

# ----------------------------------------------------------------------------
# 6. BottleneckRetentionMonoid & DirectionalAdaptiveFunctor (EffectivePopulationSize)
# ----------------------------------------------------------------------------

"""
    BottleneckRetentionMonoid{T<:Real}

Monoidal homomorphism from per-generation effective population size sequences
`ne_values::Vector{T}` (with `ploidy ≥ 1` and every `N_e(t) > 1 / ploidy`) to exact
cumulative neutral variance retention `Q_T = ∏_t (1 - 1 / (ploidy * N_e(t)))`.

Supports free-monoid identity `munit(BottleneckRetentionMonoid; ploidy)`, trajectory
concatenation `compose` (also via qualified `Catlab.Theories.⋅`) obeying
`Q(xs ++ ys) = Q(xs) * Q(ys)`, exact harmonic mean [`harmonic_effective_size`](@ref), exact
equivalent constant effective size [`exact_effective_size`](@ref), and AM-GM bottleneck
bound verification [`check_bottleneck_bound`](@ref) (`N_e^(T),exact ≤ N_e^(T),harmonic`,
proved in Lean 4 in `Finite/EffectivePopulationSize.lean`).
"""
struct BottleneckRetentionMonoid{T <: Real}
    ne_values::Vector{T}
    ploidy::Int
    name::Symbol
    function BottleneckRetentionMonoid{T}(
            ne_values::AbstractVector{<:Real};
            ploidy::Integer = 2,
            name::Symbol = :bottleneck
        ) where {T <: Real}
        p = Int(ploidy)
        p >= 1 || throw(ArgumentError("ploidy must be >= 1, got $p"))
        vals = T[T(x) for x in ne_values]
        for (t, v) in enumerate(vals)
            ok = if T <: Rational || T <: Integer
                Rational{BigInt}(v) > Rational{BigInt}(1, p)
            else
                isfinite(Float64(v)) && Float64(v) > 1.0 / p
            end
            ok ||
                throw(ArgumentError("ne_values[$t] = $v must exceed 1 / ploidy = $(1 // p)"))
        end
        return new{T}(vals, p, name)
    end
end

function BottleneckRetentionMonoid(
        ne_values::AbstractVector{T};
        ploidy::Integer = 2,
        name::Symbol = :bottleneck
    ) where {T <: Real}
    return BottleneckRetentionMonoid{T}(ne_values; ploidy = ploidy, name = name)
end

Base.length(m::BottleneckRetentionMonoid) = length(m.ne_values)
Base.isempty(m::BottleneckRetentionMonoid) = isempty(m.ne_values)

function munit(::Type{BottleneckRetentionMonoid{T}}; ploidy::Integer = 2) where {T <: Real}
    return BottleneckRetentionMonoid{T}(T[]; ploidy = ploidy, name = :munit_bottleneck)
end

function munit(::Type{BottleneckRetentionMonoid}; ploidy::Integer = 2)
    return munit(BottleneckRetentionMonoid{Float64}; ploidy = ploidy)
end

function compose(
        a::BottleneckRetentionMonoid{T1},
        b::BottleneckRetentionMonoid{T2}
    ) where {T1 <: Real, T2 <: Real}
    a.ploidy == b.ploidy ||
        throw(
        CospanInterfaceError(
            :compose,
            "ploidy mismatch: $(a.ploidy) != $(b.ploidy)"
        )
    )
    T = promote_type(T1, T2)
    return BottleneckRetentionMonoid{T}(
        vcat(T.(a.ne_values), T.(b.ne_values));
        ploidy = a.ploidy,
        name = Symbol(a.name, :_, b.name)
    )
end

(⋅)(a::BottleneckRetentionMonoid, b::BottleneckRetentionMonoid) = compose(a, b)

"""
    cumulative_retention(m::BottleneckRetentionMonoid)

Evaluate exact cumulative neutral genetic variance retention
`Q_T = ∏_t (1 - 1 / (ploidy * N_e(t)))` (returns `1` for an empty sequence). Preserves exact
`Rational{BigInt}` arithmetic when `m.ne_values` contains integers or rationals.
"""
function cumulative_retention(m::BottleneckRetentionMonoid{T}) where {T <: Real}
    if T <: Rational || T <: Integer
        p = BigInt(m.ploidy)
        acc = one(Rational{BigInt})
        for n in m.ne_values
            q = Rational{BigInt}(n)
            acc *= one(Rational{BigInt}) - one(Rational{BigInt}) / (p * q)
        end
        return acc
    else
        p = Float64(m.ploidy)
        acc = 1.0
        for n in m.ne_values
            acc *= 1.0 - 1.0 / (p * Float64(n))
        end
        return acc
    end
end

"""
    harmonic_effective_size(m::BottleneckRetentionMonoid)

Compute the classical harmonic-mean effective population size
`N_harm = T / ∑_t (1 / N_e(t))`. Preserves exact `Rational{BigInt}` arithmetic when
`m.ne_values` contains integers or rationals.
"""
function harmonic_effective_size(m::BottleneckRetentionMonoid{T}) where {T <: Real}
    isempty(m.ne_values) &&
        throw(ArgumentError("harmonic_effective_size requires a non-empty trajectory"))
    if T <: Rational || T <: Integer
        inv_sum = sum(one(Rational{BigInt}) / Rational{BigInt}(n) for n in m.ne_values)
        return Rational{BigInt}(length(m.ne_values)) / inv_sum
    else
        inv_sum = sum(1.0 / Float64(n) for n in m.ne_values)
        return length(m.ne_values) / inv_sum
    end
end

"""
    exact_effective_size(m::BottleneckRetentionMonoid) -> Float64

Compute the exact multi-generation equivalent constant effective size
`N_e^(T),exact = 1 / (ploidy * (1 - Q_T^(1/T)))`.
"""
function exact_effective_size(m::BottleneckRetentionMonoid)
    isempty(m.ne_values) &&
        throw(ArgumentError("exact_effective_size requires a non-empty trajectory"))
    T = length(m.ne_values)
    q = Float64(cumulative_retention(m))
    per_gen = q^(1.0 / T)
    return per_gen >= 1.0 ? Inf : 1.0 / (m.ploidy * (1.0 - per_gen))
end

"""
    check_bottleneck_bound(m::BottleneckRetentionMonoid; atol=...) -> NamedTuple

Verify the exact bottleneck AM-GM inequality `Q_T ≤ (1 - 1 / (ploidy * N_harm))^T` and its
equivalent effective-size ordering `N_e^(T),exact ≤ N_e^(T),harmonic`, returning
`(exact_retention, harmonic_ne, harmonic_retention_pow, exact_ne, retention_bound_holds,
ne_bound_holds, all_pass)`.
"""
function check_bottleneck_bound(
        m::BottleneckRetentionMonoid{T};
        atol::Real = (T <: Rational || T <: Integer) ? 0 : 1.0e-12
    ) where {T <: Real}
    isempty(m.ne_values) &&
        throw(ArgumentError("check_bottleneck_bound requires a non-empty trajectory"))
    Q_T = cumulative_retention(m)
    ne_harm = harmonic_effective_size(m)
    len = length(m.ne_values)
    harm_pow = if T <: Rational || T <: Integer
        p = BigInt(m.ploidy)
        (one(Rational{BigInt}) - one(Rational{BigInt}) / (p * ne_harm))^len
    else
        (1.0 - 1.0 / (Float64(m.ploidy) * ne_harm))^len
    end
    ne_exact = exact_effective_size(m)
    ret_ok = Bool(Q_T <= harm_pow + atol)
    ne_ok = Bool(ne_exact <= Float64(ne_harm) + 1.0e-10)
    return (
        exact_retention = Q_T, harmonic_ne = ne_harm, harmonic_retention_pow = harm_pow,
        exact_ne = ne_exact, retention_bound_holds = ret_ok, ne_bound_holds = ne_ok,
        all_pass = (ret_ok && ne_ok),
    )
end

"""
    bottleneck_monoid(ne_values::AbstractVector{<:Real}; ploidy=2, name=:bottleneck) -> BottleneckRetentionMonoid
    bottleneck_monoid(x; kwargs...) -> BottleneckRetentionMonoid

Construct a [`BottleneckRetentionMonoid`](@ref) directly from a vector of per-generation
effective sizes, or lift an `EffectivePopulationSize.BottleneckAnalysisResult` or
`StructuredPopulationSpec` (requires `using EffectivePopulationSize`).
"""
function bottleneck_monoid(
        ne_values::AbstractVector{<:Real};
        ploidy::Integer = 2, name::Symbol = :bottleneck
    )
    return BottleneckRetentionMonoid(ne_values; ploidy = ploidy, name = name)
end

function bottleneck_monoid(x; kwargs...)
    for (ext_name, pred) in (
            (:CategoricalEcologyEffectiveSizeExt, :_handles_bottleneck),
            (:CategoricalEcologyAssistedAdaptationExt, :_handles_bottleneck),
        )
        ext = Base.get_extension(CategoricalEcology, ext_name)
        if ext !== nothing && getfield(ext, pred)(x)
            return ext._bottleneck_monoid_impl(x; kwargs...)
        end
    end
    throw(
        MissingEcologyExtensionError(
            :bottleneck_monoid,
            :EffectivePopulationSize_or_AssistedAdaptationDesign
        )
    )
end

"""
    DirectionalAdaptiveFunctor{T<:Real}

Quadratic-form functor representing environment-specific directional additive genetic
variance `A(E) = βᵀ G β` for a symmetric positive-semidefinite additive genetic covariance
matrix `G::Matrix{T}` and phenotypic selection gradient `selection_gradient::Vector{T}`.

Matches the Lean 4 formalisation in `Finite/EffectivePopulationSize.lean`
(`adaptiveVariance_nonneg`, `adaptiveVariance_scale`, `adaptiveVariance_mono_loewner`,
`adaptiveVariance_scalar_drift`).
"""
struct DirectionalAdaptiveFunctor{T <: Real}
    G::Matrix{T}
    selection_gradient::Vector{T}
    trait_names::Vector{Symbol}
    environment::Symbol
    name::Symbol
    function DirectionalAdaptiveFunctor{T}(
            G::AbstractMatrix{<:Real},
            selection_gradient::AbstractVector{<:Real};
            trait_names::Union{
                Nothing,
                AbstractVector{Symbol},
            } = nothing,
            environment::Symbol = :default,
            name::Symbol = :adaptive_functor,
            atol::Real = 1.0e-9
        ) where {T <: Real}
        k, k2 = size(G)
        (k >= 1 && k == k2) ||
            throw(ArgumentError("G must be a non-empty square matrix, got ($k, $k2)"))
        length(selection_gradient) == k ||
            throw(ArgumentError("selection_gradient length $(length(selection_gradient)) != $k"))
        Gm = Matrix{T}(G)
        Gf = Float64.(Gm)
        maximum(abs.(Gf .- transpose(Gf))) <= Float64(atol) ||
            throw(ArgumentError("G must be symmetric within tolerance $atol"))
        lam_min = eigmin(Symmetric(0.5 .* (Gf .+ transpose(Gf))))
        lam_min >= -Float64(atol) ||
            throw(ArgumentError("G must be positive semidefinite (min eigenvalue $lam_min)"))
        beta = T[T(x) for x in selection_gradient]
        tnames = trait_names === nothing ? [Symbol("trait_$i") for i in 1:k] :
            collect(Symbol, trait_names)
        length(tnames) == k ||
            throw(ArgumentError("trait_names length $(length(tnames)) != $k"))
        return new{T}(Gm, beta, tnames, environment, name)
    end
end

function DirectionalAdaptiveFunctor(
        G::AbstractMatrix{T},
        selection_gradient::AbstractVector{<:Real};
        kwargs...
    ) where {T <: Real}
    return DirectionalAdaptiveFunctor{T}(G, selection_gradient; kwargs...)
end

"""
    directional_adaptive_variance(F::DirectionalAdaptiveFunctor; beta=F.selection_gradient)
    directional_adaptive_variance(G::AbstractMatrix{<:Real}, beta::AbstractVector{<:Real})

Evaluate the directional adaptive genetic variance quadratic form `A(E) = βᵀ G β`. Preserves
exact `Rational{BigInt}` arithmetic when inputs are integers or rationals.
"""
function directional_adaptive_variance(
        G::AbstractMatrix{T1},
        beta::AbstractVector{T2}
    ) where {T1 <: Real, T2 <: Real}
    k, k2 = size(G)
    k == k2 || throw(ArgumentError("G must be square, got ($k, $k2)"))
    length(beta) == k || throw(ArgumentError("beta length $(length(beta)) != $k"))
    S = (T1 <: Rational || T1 <: Integer) && (T2 <: Rational || T2 <: Integer) ?
        Rational{BigInt} : Float64
    acc = zero(S)
    for i in 1:k, j in 1:k
        acc += S(beta[i]) * S(G[i, j]) * S(beta[j])
    end
    return acc
end

function directional_adaptive_variance(
        F::DirectionalAdaptiveFunctor;
        beta::AbstractVector{<:Real} = F.selection_gradient
    )
    return directional_adaptive_variance(F.G, beta)
end

"""
    check_loewner_drift(F_before::DirectionalAdaptiveFunctor,
                        F_after::DirectionalAdaptiveFunctor; atol=1e-9) -> NamedTuple

Verify Loewner-order covariance drift shrinkage `G_after ⪯ G_before` (`G_before - G_after`
is positive semidefinite) and directional adaptive-variance monotonicity
`A(G_after, β) ≤ A(G_before, β)`, also checking whether drift is isotropic scalar shrinkage
`G_after ≈ r * G_before`. Returns `(adaptive_variance_before, adaptive_variance_after,
retention_ratio, min_diff_eigenvalue, loewner_psd, adaptive_monotone, is_scalar_drift,
all_pass)` where `all_pass = loewner_psd && adaptive_monotone`.
"""
function check_loewner_drift(
        F_before::DirectionalAdaptiveFunctor,
        F_after::DirectionalAdaptiveFunctor;
        atol::Real = 1.0e-9
    )
    size(F_before.G) == size(F_after.G) ||
        throw(ArgumentError("covariance matrices must have matching dimensions"))
    D = Float64.(F_before.G) .- Float64.(F_after.G)
    lam_min = eigmin(Symmetric(0.5 .* (D .+ transpose(D))))
    loewner_ok = Bool(lam_min >= -Float64(atol))
    a_before = directional_adaptive_variance(F_before)
    a_after = directional_adaptive_variance(F_after; beta = F_before.selection_gradient)
    ratio = Float64(a_before) > 0.0 ? Float64(a_after) / Float64(a_before) : NaN
    mono_ok = Bool(Float64(a_after) <= Float64(a_before) + Float64(atol))
    is_scalar = isfinite(ratio) &&
        maximum(abs.(Float64.(F_after.G) .- ratio .* Float64.(F_before.G))) <=
        Float64(atol)
    return (
        adaptive_variance_before = a_before, adaptive_variance_after = a_after,
        retention_ratio = ratio, min_diff_eigenvalue = Float64(lam_min),
        loewner_psd = loewner_ok, adaptive_monotone = mono_ok,
        is_scalar_drift = is_scalar, all_pass = (loewner_ok && mono_ok),
    )
end

"""
    as_adaptive_functor(G::AbstractMatrix{<:Real}, beta::AbstractVector{<:Real}; kwargs...) -> DirectionalAdaptiveFunctor
    as_adaptive_functor(spec; kwargs...) -> DirectionalAdaptiveFunctor

Construct a [`DirectionalAdaptiveFunctor`](@ref) directly from `(G, beta)`, or lift an
`EffectivePopulationSize.GeneticCovarianceSpec` (requires `using EffectivePopulationSize`).
"""
function as_adaptive_functor(
        G::AbstractMatrix{<:Real},
        beta::AbstractVector{<:Real}; kwargs...
    )
    return DirectionalAdaptiveFunctor(G, beta; kwargs...)
end

function as_adaptive_functor(spec; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyEffectiveSizeExt,
        :as_adaptive_functor, :EffectivePopulationSize
    )
    return ext._as_adaptive_functor_impl(spec; kwargs...)
end

# ----------------------------------------------------------------------------
# 7. Provenance Grade Meet-Semilattice (ModelProvenance)
# ----------------------------------------------------------------------------

const _EVIDENCE_GRADE_ORDER = (
    :knowledge_gap, :expert_elicitation, :proxy_taxon, :meta_analysis, :empirical,
)

function _evidence_grade_rank(g::Symbol)::Int
    g === :knowledge_gap && return 0
    g === :expert_elicitation && return 1
    g === :proxy_taxon && return 2
    g === :meta_analysis && return 3
    g === :empirical && return 4
    throw(
        ArgumentError(
            "invalid evidence grade :$g; expected one of $_EVIDENCE_GRADE_ORDER"
        )
    )
end

function _evidence_grade_from_rank(r::Int)::Symbol
    r == 0 && return :knowledge_gap
    r == 1 && return :expert_elicitation
    r == 2 && return :proxy_taxon
    r == 3 && return :meta_analysis
    r == 4 && return :empirical
    throw(ArgumentError("evidence grade rank out of range 0:4, got $r"))
end

"""
    meet_evidence_grade(g1::Symbol, g2::Symbol) -> Symbol
    meet_evidence_grade(grades::AbstractVector{Symbol}) -> Symbol

Compute the bounded meet-semilattice greatest lower bound (`g1 ∧ g2`) on the total
provenance order `:empirical ≥ :meta_analysis ≥ :proxy_taxon ≥ :expert_elicitation ≥
:knowledge_gap`.

Composing two model components can never upgrade a weaker grade (and `:knowledge_gap` is
absorbing: `meet_evidence_grade(g, :knowledge_gap) === :knowledge_gap`). The identity
element for an empty parameter set is `:empirical`. Proved in Lean 4 in
`Finite/Wave7Categorical.lean`.
"""
function meet_evidence_grade(g1::Symbol, g2::Symbol)::Symbol
    return _evidence_grade_from_rank(min(_evidence_grade_rank(g1), _evidence_grade_rank(g2)))
end

function meet_evidence_grade(grades::AbstractVector{Symbol})::Symbol
    r = 4
    for g in grades
        rg = _evidence_grade_rank(g)
        rg < r && (r = rg)
    end
    return _evidence_grade_from_rank(r)
end

"""
    ProvenanceGradeLattice

Bounded meet-semilattice representation of model parameter evidence grades under
`:empirical ≥ :meta_analysis ≥ :proxy_taxon ≥ :expert_elicitation ≥ :knowledge_gap`.

Supports free monoidal composition via `compose` (also via qualified `Catlab.Theories.⋅`)
with identity `munit(ProvenanceGradeLattice)` (`composite_grade == :empirical`), such that
`(a ⋅ b).composite_grade == meet_evidence_grade(a.composite_grade, b.composite_grade)`.
Lifts `ModelProvenance.EvidenceLedger` and `Vector{ModelProvenance.LiteratureParameter}`
when `using ModelProvenance` is loaded.
"""
struct ProvenanceGradeLattice
    grades::Vector{Symbol}
    composite_grade::Symbol
    parameter_names::Vector{Symbol}
    name::Symbol
    function ProvenanceGradeLattice(
            grades::AbstractVector{Symbol};
            parameter_names::Union{Nothing, AbstractVector{Symbol}} = nothing,
            name::Symbol = :provenance_lattice
        )
        gvec = Symbol[g for g in grades]
        comp = meet_evidence_grade(gvec)
        pnames = if parameter_names === nothing
            [Symbol("param_$i") for i in eachindex(gvec)]
        else
            length(parameter_names) == length(gvec) ||
                throw(
                ArgumentError(
                    "parameter_names length $(length(parameter_names)) != $(length(gvec))"
                )
            )
            Symbol[Symbol(p) for p in parameter_names]
        end
        return new(gvec, comp, pnames, name)
    end
end

function ProvenanceGradeLattice(; name::Symbol = :provenance_lattice)
    return ProvenanceGradeLattice(
        collect(Symbol, reverse(_EVIDENCE_GRADE_ORDER));
        parameter_names = collect(Symbol, reverse(_EVIDENCE_GRADE_ORDER)),
        name = name
    )
end

Base.length(L::ProvenanceGradeLattice) = length(L.grades)
Base.isempty(L::ProvenanceGradeLattice) = isempty(L.grades)

function munit(::Type{ProvenanceGradeLattice})
    return ProvenanceGradeLattice(Symbol[]; parameter_names = Symbol[], name = :munit_provenance)
end

function compose(a::ProvenanceGradeLattice, b::ProvenanceGradeLattice)
    return ProvenanceGradeLattice(
        vcat(a.grades, b.grades);
        parameter_names = vcat(a.parameter_names, b.parameter_names),
        name = Symbol(a.name, :_, b.name)
    )
end

(⋅)(a::ProvenanceGradeLattice, b::ProvenanceGradeLattice) = compose(a, b)

"""
    provenance_enriched_pipeline(pipeline::EcologicalPipeline, lat::ProvenanceGradeLattice) -> NamedTuple
    provenance_enriched_pipeline(pipeline::EcologicalPipeline, ledger; kwargs...) -> NamedTuple

Enrich an [`EcologicalPipeline`](@ref) with a [`ProvenanceGradeLattice`](@ref) or a
`ModelProvenance.EvidenceLedger` (requires `using ModelProvenance`), recording a
provenance-audit `ResilienceCore.DerivationEvent` into the pipeline's `ModelLedger` and
returning `(pipeline, lattice, composite_grade, total_error, n_parameters,
n_knowledge_gaps, has_knowledge_gap, non_empirical_share)`.
"""
function provenance_enriched_pipeline(
        pipeline::EcologicalPipeline,
        lat::ProvenanceGradeLattice
    )
    n_p = length(lat.grades)
    n_gaps = count(==(:knowledge_gap), lat.grades)
    n_non_emp = count(!=(:empirical), lat.grades)
    share = n_p == 0 ? 0.0 : Float64(n_non_emp) / Float64(n_p)
    ev = ResilienceCore.DerivationEvent(
        :provenance_audit, pipeline.name;
        inputs = [pipeline.ledger.model_name, lat.name],
        verification = :checked_runtime,
        note = "composite_grade=:$(lat.composite_grade), n_parameters=$n_p, n_knowledge_gaps=$n_gaps"
    )
    prov_ledger = ResilienceCore.ModelLedger(
        lat.name,
        ResilienceCore.DerivationEvent[ev],
        Dict{Symbol, Any}(
            :composite_grade => lat.composite_grade,
            :n_parameters => n_p,
            :n_knowledge_gaps => n_gaps,
            :non_empirical_share => share
        )
    )
    merged = ResilienceCore.merge_ledgers(
        pipeline.name,
        ResilienceCore.ModelLedger[pipeline.ledger, prov_ledger],
        ev
    )
    enriched = EcologicalPipeline(pipeline.name, copy(pipeline.stages), copy(pipeline.bounds), merged)
    return (
        pipeline = enriched,
        lattice = lat,
        composite_grade = lat.composite_grade,
        total_error = total_pipeline_error(enriched),
        n_parameters = n_p,
        n_knowledge_gaps = n_gaps,
        has_knowledge_gap = (n_gaps > 0),
        non_empirical_share = share,
    )
end

function provenance_enriched_pipeline(pipeline::EcologicalPipeline, ledger; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyModelProvenanceExt,
        :provenance_enriched_pipeline, :ModelProvenance
    )
    return ext._provenance_enriched_pipeline_impl(pipeline, ledger; kwargs...)
end

"""
    check_provenance_monotonicity(lattices::AbstractVector{ProvenanceGradeLattice}) -> NamedTuple
    check_provenance_monotonicity(grade_groups::AbstractVector{<:AbstractVector{Symbol}}) -> NamedTuple
    check_provenance_monotonicity(ledgers) -> NamedTuple

Verify bounded meet-semilattice provenance monotonicity across a sequence of component
[`ProvenanceGradeLattice`](@ref)s, grade vectors, or `ModelProvenance.EvidenceLedger`s
(requires `using ModelProvenance`): composing components never upgrades any evidence grade
(`prefix_grades` is monotonically non-increasing) and any `:knowledge_gap` is absorbing.

Returns `(component_grades, prefix_grades, composite_grade, monotonic_downward,
gap_absorbing, bounded, all_pass)`.
"""
function check_provenance_monotonicity(lattices::AbstractVector{ProvenanceGradeLattice})
    k = length(lattices)
    comp_grades = Symbol[L.composite_grade for L in lattices]
    prefix = Vector{Symbol}(undef, k)
    cur = :empirical
    for i in 1:k
        cur = meet_evidence_grade(cur, comp_grades[i])
        prefix[i] = cur
    end
    comp_all = cur
    comp_rank = _evidence_grade_rank(comp_all)
    mono_down = all(_evidence_grade_rank(comp_grades[i]) >= comp_rank for i in 1:k) &&
        all(
        _evidence_grade_rank(prefix[i]) >= _evidence_grade_rank(prefix[i + 1])
            for i in 1:(k - 1)
    )
    any_gap = any(L -> :knowledge_gap in L.grades || L.composite_grade === :knowledge_gap, lattices)
    gap_abs = !any_gap || (comp_all === :knowledge_gap)
    bnd = 0 <= comp_rank <= 4
    return (
        component_grades = comp_grades,
        prefix_grades = prefix,
        composite_grade = comp_all,
        monotonic_downward = mono_down,
        gap_absorbing = gap_abs,
        bounded = bnd,
        all_pass = (mono_down && gap_abs && bnd),
    )
end

function check_provenance_monotonicity(grade_groups::AbstractVector{<:AbstractVector{Symbol}})
    lats = ProvenanceGradeLattice[
        ProvenanceGradeLattice(g; name = Symbol("stage_$i"))
            for (i, g) in enumerate(grade_groups)
    ]
    return check_provenance_monotonicity(lats)
end

function check_provenance_monotonicity(ledgers)
    ext = _require_ext(
        :CategoricalEcologyModelProvenanceExt,
        :check_provenance_monotonicity, :ModelProvenance
    )
    return ext._check_provenance_monotonicity_impl(ledgers)
end

# ----------------------------------------------------------------------------
# 8. Inverse-Variance Meta-Pooling Barycentre Functor (EcologicalMetaAnalysis)
# ----------------------------------------------------------------------------

"""
    MetaPoolingFunctor{T <: Union{AbstractFloat, Rational}}

Represents fixed- or random-effects inverse-variance meta-analytic pooling as a convex
barycentre contraction in the Lawvere metric space `(ℝ, |·|)`:
- effective study variances `variances[i] = sampling_variances[i] + tau2 > 0`,
- convex normalized weights `weights[i] = (1 / variances[i]) / ∑_j (1 / variances[j])`,
- pooled barycentre `pooled_mean = ∑_i weights[i] * effects[i] ∈ [min y_i, max y_i]`,
- contracted pooled variance `pooled_variance = 1 / ∑_i (1 / variances[i]) ≤ variances[i]`.

Preserves exact `Rational{BigInt}` arithmetic when constructed from integers or rationals.
Pairs with `EcologicalMetaAnalysis.MetaAnalysisResult` via [`meta_pooling_morphism`](@ref)
and with Lean 4 proofs in `Finite/Wave7Categorical.lean`.
"""
struct MetaPoolingFunctor{T <: Union{AbstractFloat, Rational}}
    study_names::Vector{Symbol}
    effects::Vector{T}
    sampling_variances::Vector{T}
    variances::Vector{T}
    tau2::T
    weights::Vector{T}
    pooled_mean::T
    pooled_variance::T
    method::Symbol
    name::Symbol
    function MetaPoolingFunctor{T}(
            effects::AbstractVector{<:Real},
            sampling_variances::AbstractVector{<:Real};
            tau2::Real = zero(T),
            study_names::Union{Nothing, AbstractVector{Symbol}} = nothing,
            method::Symbol = :FE,
            name::Symbol = :meta_pooling
        ) where {T <: Union{AbstractFloat, Rational}}
        k = length(effects)
        k >= 1 || throw(ArgumentError("effects must be non-empty"))
        length(sampling_variances) == k ||
            throw(
            ArgumentError(
                "sampling_variances length $(length(sampling_variances)) != $k"
            )
        )
        ys = T[T(x) for x in effects]
        vs = T[T(x) for x in sampling_variances]
        t2 = T(tau2)
        if T <: AbstractFloat
            all(isfinite, ys) || throw(ArgumentError("effects must be finite"))
            all(isfinite, vs) || throw(ArgumentError("sampling_variances must be finite"))
            isfinite(t2) || throw(ArgumentError("tau2 must be finite"))
        end
        all(>(zero(T)), vs) ||
            throw(ArgumentError("sampling_variances must be strictly positive"))
        t2 >= zero(T) || throw(ArgumentError("tau2 must be non-negative, got $t2"))
        veff = T[v + t2 for v in vs]
        precs = T[one(T) / ve for ve in veff]
        tot_prec = sum(precs)
        ws = T[p / tot_prec for p in precs]
        mu = sum(ws[i] * ys[i] for i in 1:k)
        pvar = one(T) / tot_prec
        snames = if study_names === nothing
            [Symbol("study_$i") for i in 1:k]
        else
            length(study_names) == k ||
                throw(
                ArgumentError(
                    "study_names length $(length(study_names)) != $k"
                )
            )
            Symbol[Symbol(s) for s in study_names]
        end
        return new{T}(snames, ys, vs, veff, t2, ws, mu, pvar, method, name)
    end
end

function MetaPoolingFunctor(
        effects::AbstractVector{T1},
        sampling_variances::AbstractVector{T2};
        tau2::Real = zero(promote_type(T1, T2)),
        study_names::Union{Nothing, AbstractVector{Symbol}} = nothing,
        method::Symbol = :FE,
        name::Symbol = :meta_pooling
    ) where {T1 <: Real, T2 <: Real}
    is_exact = (T1 <: Rational || T1 <: Integer) &&
        (T2 <: Rational || T2 <: Integer) &&
        (tau2 isa Rational || tau2 isa Integer)
    if is_exact
        return MetaPoolingFunctor{Rational{BigInt}}(
            effects, sampling_variances;
            tau2 = Rational{BigInt}(tau2),
            study_names = study_names,
            method = method,
            name = name
        )
    else
        return MetaPoolingFunctor{Float64}(
            effects, sampling_variances;
            tau2 = Float64(tau2),
            study_names = study_names,
            method = method,
            name = name
        )
    end
end

Base.length(F::MetaPoolingFunctor) = length(F.effects)

"""
    meta_pooling_morphism(effects, sampling_variances; tau2=0, study_names=nothing,
                          method=:FE, name=:meta_pooling) -> MetaPoolingFunctor
    meta_pooling_morphism(res; kwargs...) -> MetaPoolingFunctor

Construct a [`MetaPoolingFunctor`](@ref) viewing fixed- or random-effects inverse-variance
pooling as a convex barycentre contraction, or lift an
`EcologicalMetaAnalysis.MetaAnalysisResult` (requires `using EcologicalMetaAnalysis`).
"""
function meta_pooling_morphism(
        effects::AbstractVector{<:Real},
        sampling_variances::AbstractVector{<:Real};
        kwargs...
    )
    return MetaPoolingFunctor(effects, sampling_variances; kwargs...)
end

function meta_pooling_morphism(res; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyMetaAnalysisExt,
        :meta_pooling_morphism, :EcologicalMetaAnalysis
    )
    return ext._meta_pooling_morphism_impl(res; kwargs...)
end

"""
    check_pooling_convexity(F::MetaPoolingFunctor; atol=...) -> NamedTuple
    check_pooling_convexity(res; atol=1e-10) -> NamedTuple

Verify the inverse-variance barycentre convexity and contraction laws for a
[`MetaPoolingFunctor`](@ref) or `EcologicalMetaAnalysis.MetaAnalysisResult` (requires
`using EcologicalMetaAnalysis`):
1. `weights_nonneg`: every study weight `w_i ≥ 0`,
2. `weights_sum_one`: `∑ w_i = 1`,
3. `in_convex_hull`: `min_i y_i ≤ μ̂ ≤ max_i y_i`,
4. `variance_contracts`: `V_pool ≤ v_i + τ²` for every study `i`,
5. `barycentre_contracts`: `max_i |y_i - μ̂| ≤ max_{i,j} |y_i - y_j|` (Lawvere metric
   contraction).

Returns `(pooled_mean, pooled_variance, min_effect, max_effect, min_effective_variance,
weight_sum, max_barycentre_dist, diameter, weights_nonneg, weights_sum_one,
in_convex_hull, variance_contracts, barycentre_contracts, all_pass)`.
"""
function check_pooling_convexity(
        F::MetaPoolingFunctor{T};
        atol::Real = (T <: Rational) ? zero(T) : 1.0e-10
    ) where {T <: Union{AbstractFloat, Rational}}
    y_min = minimum(F.effects)
    y_max = maximum(F.effects)
    v_min = minimum(F.variances)
    w_sum = sum(F.weights)
    w_nn = all(w -> w >= -atol, F.weights)
    w_one = Bool(abs(w_sum - one(T)) <= atol)
    in_hull = Bool((y_min - atol <= F.pooled_mean) && (F.pooled_mean <= y_max + atol))
    var_con = all(v -> F.pooled_variance <= v + atol, F.variances)
    max_bary = maximum(abs(y - F.pooled_mean) for y in F.effects)
    diam = y_max - y_min
    bary_con = Bool(max_bary <= diam + atol)
    return (
        pooled_mean = F.pooled_mean,
        pooled_variance = F.pooled_variance,
        min_effect = y_min,
        max_effect = y_max,
        min_effective_variance = v_min,
        weight_sum = w_sum,
        max_barycentre_dist = max_bary,
        diameter = diam,
        weights_nonneg = w_nn,
        weights_sum_one = w_one,
        in_convex_hull = in_hull,
        variance_contracts = var_con,
        barycentre_contracts = bary_con,
        all_pass = (w_nn && w_one && in_hull && var_con && bary_con),
    )
end

function check_pooling_convexity(res; atol::Real = 1.0e-10)
    ext = _require_ext(
        :CategoricalEcologyMetaAnalysisExt,
        :check_pooling_convexity, :EcologicalMetaAnalysis
    )
    return ext._check_pooling_convexity_impl(res; atol = atol)
end

function as_lawvere_category(
        F::MetaPoolingFunctor{T};
        include_pooled::Bool = true,
        name::Symbol = F.name
    ) where {T <: Union{AbstractFloat, Rational}}
    objs = include_pooled ? vcat(F.study_names, Symbol[:pooled]) : copy(F.study_names)
    vals = include_pooled ? vcat(F.effects, T[F.pooled_mean]) : copy(F.effects)
    n = length(vals)
    D = Matrix{T}(undef, n, n)
    for i in 1:n, j in 1:n
        D[i, j] = abs(vals[i] - vals[j])
    end
    return LawvereCategory{T}(objs, D; name = name)
end

# ----------------------------------------------------------------------------
# 9. Markov-Category Intervention Functor & Transportability (EcologicalCausalInference)
# ----------------------------------------------------------------------------

function _normalize_symbol_list(x::Symbol)::Vector{Symbol}
    return Symbol[x]
end

function _normalize_symbol_list(xs::AbstractVector{Symbol})::Vector{Symbol}
    return Symbol[x for x in xs]
end

function _build_causal_eco_graph(
        vertices::Vector{Symbol},
        directed_edges::Vector{Pair{Symbol, Symbol}}
    )
    g = EcologicalGraph{Symbol, Float64}()
    idx = Dict{Symbol, Int}()
    for (i, v) in enumerate(vertices)
        add_part!(g, :Node; nname = v)
        idx[v] = i
    end
    for (u, v) in directed_edges
        add_part!(
            g, :Edge;
            src = idx[u], tgt = idx[v],
            ename = Symbol(u, :_to_, v), weight = 1.0
        )
    end
    return g
end

function _surgery_edges(
        directed_edges::Vector{Pair{Symbol, Symbol}},
        bidirected_edges::Vector{Tuple{Symbol, Symbol}},
        xset::Set{Symbol}
    )
    m_dir = Pair{Symbol, Symbol}[e for e in directed_edges if !(last(e) in xset)]
    m_bi = Tuple{Symbol, Symbol}[
        e for e in bidirected_edges if !(e[1] in xset || e[2] in xset)
    ]
    return m_dir, m_bi
end

"""
    MarkovInterventionDiagram

Catlab-backed Markov-category intervention functor lifting a causal DAG or ADMG `G` and
treatment set `X` into both Pearl's mutilated intervention graph `G_{\\overline{X}}` and
Richardson–Robins' Single-World Intervention Graph (SWIG), paired with an
[`EcologicalGraph`](@ref) apex of `G_{\\overline{X}}`.

Constructed directly from vertices and edges or by lifting an
`EcologicalCausalInference.CausalDAG` or `ADMG` via [`markov_intervention_diagram`](@ref).
"""
struct MarkovInterventionDiagram
    name::Symbol
    vertices::Vector{Symbol}
    directed_edges::Vector{Pair{Symbol, Symbol}}
    bidirected_edges::Vector{Tuple{Symbol, Symbol}}
    treatment::Vector{Symbol}
    mutilated_directed::Vector{Pair{Symbol, Symbol}}
    mutilated_bidirected::Vector{Tuple{Symbol, Symbol}}
    swig_vertices::Vector{Symbol}
    swig_directed::Vector{Pair{Symbol, Symbol}}
    swig_bidirected::Vector{Tuple{Symbol, Symbol}}
    fixed_nodes::Dict{Symbol, Symbol}
    graph::EcologicalGraph{Symbol, Float64}
    raw_graph::Any
    raw_swig::Any
end

apex(d::MarkovInterventionDiagram) = d.graph

function as_lawvere_category(
        d::MarkovInterventionDiagram;
        mutilated::Bool = true,
        name::Symbol = d.name
    )
    nodes = copy(d.vertices)
    n = length(nodes)
    idx = Dict(v => i for (i, v) in enumerate(nodes))
    D = fill(Inf, n, n)
    for i in 1:n
        D[i, i] = 0.0
    end
    edges = mutilated ? d.mutilated_directed : d.directed_edges
    for (u, v) in edges
        D[idx[u], idx[v]] = 1.0
    end
    return tropical_closure(LawvereCategory(nodes, D; name = name))
end

"""
    markov_intervention_diagram(vertices, directed_edges, treatment;
                                bidirected_edges=Tuple{Symbol, Symbol}[],
                                name=:markov_intervention) -> MarkovInterventionDiagram
    markov_intervention_diagram(dag_or_admg, treatment; kwargs...) -> MarkovInterventionDiagram

Lift Pearl's graph surgery `G_{\\overline{X}}` and Richardson–Robins SWIG node splitting into
a [`MarkovInterventionDiagram`](@ref). Accepts raw vertices/edges directly or an
`EcologicalCausalInference.CausalDAG` / `ADMG` (requires `using EcologicalCausalInference`).
"""
function markov_intervention_diagram(
        vertices::AbstractVector{Symbol},
        directed_edges::AbstractVector{<:Pair{Symbol, Symbol}},
        treatment::Union{Symbol, AbstractVector{Symbol}};
        bidirected_edges::AbstractVector{Tuple{Symbol, Symbol}} = Tuple{Symbol, Symbol}[],
        name::Symbol = :markov_intervention,
        raw_graph = nothing,
        raw_swig = nothing
    )
    verts = Symbol[v for v in vertices]
    allunique(verts) || throw(ArgumentError("vertices must be unique"))
    vset = Set{Symbol}(verts)
    dir = Pair{Symbol, Symbol}[Pair{Symbol, Symbol}(first(e), last(e)) for e in directed_edges]
    for (u, v) in dir
        (u in vset && v in vset) ||
            throw(ArgumentError("directed edge :$u => :$v references unknown vertex"))
    end
    bi = Tuple{Symbol, Symbol}[(e[1], e[2]) for e in bidirected_edges]
    for (u, v) in bi
        (u in vset && v in vset) ||
            throw(ArgumentError("bidirected arc (:$u, :$v) references unknown vertex"))
    end
    tx = _normalize_symbol_list(treatment)
    for x in tx
        x in vset || throw(ArgumentError("treatment vertex :$x is not in graph"))
    end
    xset = Set{Symbol}(tx)
    m_dir, m_bi = _surgery_edges(dir, bi, xset)

    fixed_map = Dict{Symbol, Symbol}()
    sw_verts = copy(verts)
    for x in tx
        fname = Symbol(lowercase(string(x)), "_fixed")
        while fname in vset || fname in values(fixed_map)
            fname = Symbol(string(fname), "_")
        end
        fixed_map[x] = fname
        push!(sw_verts, fname)
    end
    sw_dir = Pair{Symbol, Symbol}[
        (first(e) in xset ? fixed_map[first(e)] : first(e)) => last(e) for e in dir
    ]
    sw_bi = copy(bi)
    g = _build_causal_eco_graph(verts, m_dir)
    return MarkovInterventionDiagram(
        name, verts, dir, bi, tx, m_dir, m_bi,
        sw_verts, sw_dir, sw_bi, fixed_map, g, raw_graph, raw_swig
    )
end

function markov_intervention_diagram(dag_or_admg, treatment; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyCausalInferenceExt,
        :markov_intervention_diagram, :EcologicalCausalInference
    )
    return ext._markov_intervention_diagram_impl(dag_or_admg, treatment; kwargs...)
end

"""
    check_do_naturality(d::MarkovInterventionDiagram; second_treatment=nothing) -> NamedTuple
    check_do_naturality(dag_or_admg, treatment; second_treatment=nothing, kwargs...) -> NamedTuple

Verify Markov-category intervention functor naturality laws for Pearl's `do(X)` graph
surgery and Richardson–Robins SWIG splitting:
1. `incoming_cut`: zero incoming directed edges and zero incident bidirected arcs on `X` in
   `G_{\\overline{X}}`,
2. `outgoing_preserved`: all outgoing directed edges from `X` survive in `G_{\\overline{X}}`,
3. `non_intervened_preserved`: all non-intervened structural mechanisms remain unchanged,
4. `idempotent`: `(G_{\\overline{X}})_{\\overline{X}} = G_{\\overline{X}}`,
5. `commutes`: sequential surgeries commute `(G_{\\overline{X_1}})_{\\overline{X_2}} =
   (G_{\\overline{X_2}})_{\\overline{X_1}} = G_{\\overline{X_1 ∪ X_2}}`,
6. `swig_consistent`: SWIG fixed halves have zero incoming edges and inherit all outgoing
   directed edges from `X`, while random halves retain incoming and bidirected edges.

Returns `(incoming_cut, outgoing_preserved, non_intervened_preserved, idempotent,
commutes, swig_consistent, all_pass)`.
"""
function check_do_naturality(
        d::MarkovInterventionDiagram;
        second_treatment::Union{Nothing, Symbol, AbstractVector{Symbol}} = nothing
    )
    xset = Set{Symbol}(d.treatment)
    dir_set = Set{Pair{Symbol, Symbol}}(d.directed_edges)
    mdir_set = Set{Pair{Symbol, Symbol}}(d.mutilated_directed)
    bi_set = Set{Tuple{Symbol, Symbol}}(d.bidirected_edges)
    mbi_set = Set{Tuple{Symbol, Symbol}}(d.mutilated_bidirected)

    inc_cut = all(e -> !(last(e) in xset), d.mutilated_directed) &&
        all(e -> !(e[1] in xset || e[2] in xset), d.mutilated_bidirected)
    out_orig = Set(e for e in dir_set if (first(e) in xset) && !(last(e) in xset))
    out_mut = Set(e for e in mdir_set if first(e) in xset)
    out_pres = (out_orig == out_mut)

    non_int_dir_orig = Set(e for e in dir_set if !(last(e) in xset))
    non_int_bi_orig = Set(e for e in bi_set if !(e[1] in xset || e[2] in xset))
    non_int_pres = (non_int_dir_orig == mdir_set) && (non_int_bi_orig == mbi_set)

    m2_dir, m2_bi = _surgery_edges(d.mutilated_directed, d.mutilated_bidirected, xset)
    idem = (Set(m2_dir) == mdir_set) && (Set(m2_bi) == mbi_set)

    comm = if second_treatment !== nothing
        yvec = _normalize_symbol_list(second_treatment)
        yset = Set{Symbol}(yvec)
        xy_d1, xy_b1 = _surgery_edges(d.mutilated_directed, d.mutilated_bidirected, yset)
        y_d, y_b = _surgery_edges(d.directed_edges, d.bidirected_edges, yset)
        yx_d2, yx_b2 = _surgery_edges(y_d, y_b, xset)
        u_d, u_b = _surgery_edges(d.directed_edges, d.bidirected_edges, union(xset, yset))
        (Set(xy_d1) == Set(yx_d2) == Set(u_d)) && (Set(xy_b1) == Set(yx_b2) == Set(u_b))
    elseif length(d.treatment) >= 2
        s1 = Set{Symbol}([d.treatment[1]])
        s2 = Set{Symbol}(d.treatment[2:end])
        a1_d, a1_b = _surgery_edges(d.directed_edges, d.bidirected_edges, s1)
        ab_d, ab_b = _surgery_edges(a1_d, a1_b, s2)
        b1_d, b1_b = _surgery_edges(d.directed_edges, d.bidirected_edges, s2)
        ba_d, ba_b = _surgery_edges(b1_d, b1_b, s1)
        (Set(ab_d) == Set(ba_d) == mdir_set) && (Set(ab_b) == Set(ba_b) == mbi_set)
    else
        true
    end

    fixed_vals = Set{Symbol}(values(d.fixed_nodes))
    sw_fixed_no_in = all(e -> !(last(e) in fixed_vals), d.swig_directed) &&
        all(e -> !(e[1] in fixed_vals || e[2] in fixed_vals), d.swig_bidirected)
    sw_dir_expected = Set{Pair{Symbol, Symbol}}(
        (first(e) in xset ? d.fixed_nodes[first(e)] : first(e)) => last(e)
            for e in d.directed_edges
    )
    sw_ok = sw_fixed_no_in &&
        (Set(d.swig_directed) == sw_dir_expected) &&
        (Set(d.swig_bidirected) == bi_set)

    return (
        incoming_cut = inc_cut,
        outgoing_preserved = out_pres,
        non_intervened_preserved = non_int_pres,
        idempotent = idem,
        commutes = comm,
        swig_consistent = sw_ok,
        all_pass = (inc_cut && out_pres && non_int_pres && idem && comm && sw_ok),
    )
end

function check_do_naturality(
        dag_or_admg,
        treatment;
        second_treatment = nothing,
        kwargs...
    )
    diag = markov_intervention_diagram(dag_or_admg, treatment; kwargs...)
    return check_do_naturality(diag; second_treatment = second_treatment)
end

"""
    TransportabilityMorphism

Categorical morphism `source → target` representing a Bareinboim–Pearl causal selection
diagram between a source experimental ecosystem and a target ecosystem, recording domain
shift indicators (`selection_nodes`), directly shifted causal mechanisms
(`shifted_mechanisms`), transportability status (`transportable`, `mode ∈ {:direct,
:reweighted, :not_transportable, :selection_shifted}`), minimal covariate `reweight_set`,
and Catlab [`EcologicalGraph`](@ref) apex.

Supports `dom`, `codom`, `apex`, and sequential ecosystem composition `compose` (`⋅`).
Constructed via [`transportability_morphism`](@ref).
"""
struct TransportabilityMorphism
    source::Symbol
    target::Symbol
    treatment::Vector{Symbol}
    outcome::Vector{Symbol}
    selection_nodes::Vector{Symbol}
    shifted_mechanisms::Vector{Symbol}
    transportable::Bool
    mode::Symbol
    reweight_set::Vector{Symbol}
    blocking_selection_nodes::Vector{Symbol}
    formula::String
    graph::EcologicalGraph{Symbol, Float64}
    raw::Any
end

dom(m::TransportabilityMorphism) = m.source
codom(m::TransportabilityMorphism) = m.target
apex(m::TransportabilityMorphism) = m.graph

function compose(a::TransportabilityMorphism, b::TransportabilityMorphism)
    a.target === b.source ||
        throw(
        CospanInterfaceError(
            :compose,
            "codom(a) = :$(a.target) != dom(b) = :$(b.source)"
        )
    )
    tr = a.transportable && b.transportable
    mode = if !tr
        :not_transportable
    elseif a.mode === :direct && b.mode === :direct
        :direct
    else
        :reweighted
    end
    sn = unique(vcat(a.selection_nodes, b.selection_nodes))
    sm = unique(vcat(a.shifted_mechanisms, b.shifted_mechanisms))
    rw = unique(vcat(a.reweight_set, b.reweight_set))
    bl = unique(vcat(a.blocking_selection_nodes, b.blocking_selection_nodes))
    tx = isempty(a.treatment) ? copy(b.treatment) : copy(a.treatment)
    out = isempty(b.outcome) ? copy(a.outcome) : copy(b.outcome)
    verts = unique(vcat(Symbol[a.source, a.target, b.target], sn, sm))
    edges = Pair{Symbol, Symbol}[a.source => a.target, b.source => b.target]
    g = _build_causal_eco_graph(verts, edges)
    formula = tr ? "$(a.formula) ; $(b.formula)" : "not transportable"
    return TransportabilityMorphism(
        a.source, b.target, tx, out, sn, sm, tr, mode, rw, bl, formula, g, nothing
    )
end

(⋅)(a::TransportabilityMorphism, b::TransportabilityMorphism) = compose(a, b)

"""
    transportability_morphism(sel_diagram; treatment=nothing, outcome=nothing,
                              target_covariates=nothing, source_name=:source_ecosystem,
                              target_name=:target_ecosystem) -> TransportabilityMorphism
    transportability_morphism(sel_diagram, treatment, outcome;
                              target_covariates=nothing, source_name=:source_ecosystem,
                              target_name=:target_ecosystem) -> TransportabilityMorphism

Lift a Bareinboim–Pearl `EcologicalCausalInference.SelectionDiagram` into a
[`TransportabilityMorphism`](@ref) between source and target ecosystem categories.
Requires `using EcologicalCausalInference`.
"""
function transportability_morphism(sel_diagram; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyCausalInferenceExt,
        :transportability_morphism, :EcologicalCausalInference
    )
    return ext._transportability_morphism_impl(sel_diagram; kwargs...)
end

function transportability_morphism(sel_diagram, treatment, outcome; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyCausalInferenceExt,
        :transportability_morphism, :EcologicalCausalInference
    )
    return ext._transportability_morphism_impl(sel_diagram, treatment, outcome; kwargs...)
end

# ----------------------------------------------------------------------------
# 10. Selection Tradeoff Optic & Ryman-Laikre Composition (AssistedAdaptationDesign)
# ----------------------------------------------------------------------------

"""
    SelectionTradeoffOptic

Parametric lens/optic representing multivariate quantitative-genetic selective breeding
with Bulmer gametic-phase disequilibrium erosion, finite-`N_e` drift retention, and
Falconer `G × E` captive-to-wild correlated response.

Tracks initial and post-selection covariance matrices (`G0`, `P0`, `final_G`), selection
index weights (`index_weights`), target vs. non-target traits (`target_traits`,
`non_target_traits`), cumulative direct and wild correlated responses, trace variance
retention `tr(final_G) / tr(G0)`, and pleiotropic load on non-target traits. Lifts
`AssistedAdaptationDesign.SelectionProgramme` and `SelectionTrajectory` via
[`selection_tradeoff_optic`](@ref), and connects to [`DirectionalAdaptiveFunctor`](@ref)
and [`BottleneckRetentionMonoid`](@ref).
"""
struct SelectionTradeoffOptic
    G0::Matrix{Float64}
    P0::Matrix{Float64}
    trait_names::Vector{Symbol}
    index_weights::Vector{Float64}
    selection_intensity::Float64
    variance_reduction_k::Float64
    n_generations::Int
    ne::Float64
    ploidy::Int
    bulmer::Bool
    r_G_wild::Union{Nothing, Matrix{Float64}}
    target_traits::Vector{Int}
    non_target_traits::Vector{Int}
    final_G::Matrix{Float64}
    cumulative_response::Vector{Float64}
    cumulative_wild_response::Vector{Float64}
    variance_retention::Float64
    pleiotropic_load::Float64
    name::Symbol
    raw::Any
end

"""
    selection_tradeoff_optic(G0, P0; index_weights=nothing, selection_intensity=1.4,
                             variance_reduction_k=0.78, n_generations=5, ne=Inf,
                             ploidy=2, bulmer=true, r_G_wild=nothing, trait_names=nothing,
                             target_traits=nothing, name=:selection_tradeoff) -> SelectionTradeoffOptic
    selection_tradeoff_optic(prog; kwargs...) -> SelectionTradeoffOptic

Construct a [`SelectionTradeoffOptic`](@ref) representing multivariate Bulmer / `G × E`
selection response as a parametric lens/optic, or lift an
`AssistedAdaptationDesign.SelectionProgramme` or `SelectionTrajectory` (requires
`using AssistedAdaptationDesign`).
"""
function selection_tradeoff_optic(
        G0::AbstractMatrix{<:Real},
        P0::AbstractMatrix{<:Real};
        index_weights::Union{Nothing, AbstractVector{<:Real}} = nothing,
        selection_intensity::Real = 1.4,
        variance_reduction_k::Real = 0.78,
        n_generations::Integer = 5,
        ne::Real = Inf,
        ploidy::Integer = 2,
        bulmer::Bool = true,
        r_G_wild::Union{Nothing, AbstractMatrix{<:Real}} = nothing,
        trait_names::Union{Nothing, AbstractVector{Symbol}} = nothing,
        target_traits::Union{Nothing, AbstractVector{<:Integer}} = nothing,
        name::Symbol = :selection_tradeoff
    )
    Gm = Matrix{Float64}(G0)
    Pm = Matrix{Float64}(P0)
    m, m2 = size(Gm)
    (m >= 1 && m == m2 && size(Pm) == (m, m)) ||
        throw(ArgumentError("G0 and P0 must be non-empty square matrices of matching size"))
    eigmin(Symmetric(0.5 .* (Gm .+ transpose(Gm)))) >= -1.0e-9 ||
        throw(ArgumentError("G0 must be positive semidefinite"))
    eigmin(Symmetric(0.5 .* (Pm .+ transpose(Pm)))) > 1.0e-12 ||
        throw(ArgumentError("P0 must be positive definite"))
    Em = Pm .- Gm
    eigmin(Symmetric(0.5 .* (Em .+ transpose(Em)))) >= -1.0e-9 ||
        throw(ArgumentError("P0 - G0 must be positive semidefinite"))
    ng = Int(n_generations)
    ng >= 1 || throw(ArgumentError("n_generations must be >= 1"))
    pl = Int(ploidy)
    pl >= 1 || throw(ArgumentError("ploidy must be >= 1"))
    nef = Float64(ne)
    (nef > 1.0 / pl) || throw(ArgumentError("ne must exceed 1 / ploidy"))
    ival = Float64(selection_intensity)
    kval = Float64(variance_reduction_k)
    (0.0 <= kval < 1.0) || throw(ArgumentError("variance_reduction_k must lie in [0, 1)"))

    b = if index_weights === nothing
        v = zeros(Float64, m)
        v[1] = 1.0
        v
    else
        length(index_weights) == m || throw(ArgumentError("index_weights length != $m"))
        Float64[Float64(x) for x in index_weights]
    end
    tnames = trait_names === nothing ? [Symbol("trait_$j") for j in 1:m] :
        collect(Symbol, trait_names)
    length(tnames) == m || throw(ArgumentError("trait_names length != $m"))
    t_idx = target_traits === nothing ? Int[1] : Int[Int(t) for t in target_traits]
    t_set = Set(t_idx)
    nt_idx = Int[j for j in 1:m if !(j in t_set)]
    rG = r_G_wild === nothing ? nothing : Matrix{Float64}(r_G_wild)
    if rG !== nothing && size(rG) != (m, m)
        throw(ArgumentError("r_G_wild size $(size(rG)) != ($m, $m)"))
    end

    # Multivariate Bulmer + finite-Ne drift recursion
    G_base = copy(Gm)
    D_bulm = zeros(Float64, m, m)
    cum_r = zeros(Float64, m)
    cum_w = zeros(Float64, m)
    drift_fac = isfinite(nef) ? (1.0 - 1.0 / (pl * nef)) : 1.0
    for _ in 1:ng
        G_t = 0.5 .* ((G_base .+ D_bulm) .+ transpose(G_base .+ D_bulm))
        P_t = 0.5 .* ((G_t .+ Em) .+ transpose(G_t .+ Em))
        var_I = max(1.0e-15, dot(b, P_t * b))
        sd_I = sqrt(var_I)
        R_t = (ival / sd_I) .* (G_t * b)
        cum_r .+= R_t
        W_t = rG === nothing ? R_t : (rG * R_t)
        cum_w .+= W_t
        if bulmer
            Gb = G_t * b
            D_bulm = 0.5 .* D_bulm .- (0.5 * kval / var_I) .* (Gb * transpose(Gb))
        end
        G_base .*= drift_fac
    end
    final_G = 0.5 .* ((G_base .+ D_bulm) .+ transpose(G_base .+ D_bulm))
    tr0 = tr(Gm)
    vret = tr0 > 0.0 ? tr(final_G) / tr0 : 1.0
    pload = sum((max(0.0, -cum_w[j]) for j in nt_idx); init = 0.0)
    return SelectionTradeoffOptic(
        Gm, Pm, tnames, b, ival, kval, ng, nef, pl, bulmer, rG, t_idx, nt_idx,
        final_G, cum_r, cum_w, vret, pload, name, nothing
    )
end

function selection_tradeoff_optic(prog; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyAssistedAdaptationExt,
        :selection_tradeoff_optic, :AssistedAdaptationDesign
    )
    return ext._selection_tradeoff_optic_impl(prog; kwargs...)
end

function as_adaptive_functor(opt::SelectionTradeoffOptic; name::Symbol = opt.name)
    return DirectionalAdaptiveFunctor(
        opt.G0, opt.index_weights;
        trait_names = opt.trait_names,
        environment = opt.name,
        name = name
    )
end

function bottleneck_monoid(opt::SelectionTradeoffOptic; name::Symbol = opt.name)
    isfinite(opt.ne) ||
        throw(ArgumentError("SelectionTradeoffOptic has infinite ne; cannot form finite bottleneck monoid"))
    return BottleneckRetentionMonoid(
        fill(opt.ne, opt.n_generations);
        ploidy = opt.ploidy,
        name = name
    )
end

"""
    compose_adaptation_bottlenecks(items; ploidy=2, name=:adaptation_bottleneck) -> BottleneckRetentionMonoid
    compose_adaptation_bottlenecks(a, b; kwargs...) -> BottleneckRetentionMonoid

Compose multi-generation Ryman–Laikre supportive-breeding / assisted-adaptation effective
population size bottlenecks into a single [`BottleneckRetentionMonoid`](@ref), preserving
exact multiplicative variance retention `Q(xs ++ ys) = Q(xs) * Q(ys)` and sub-multiplicative
upper bounds `Q(xs ++ ys) ≤ min(Q(xs), Q(ys))`.

Accepts vectors or pairs of [`BottleneckRetentionMonoid`](@ref), [`SelectionTradeoffOptic`](@ref),
`AssistedAdaptationDesign.BroodstockSplitResult`, `AssistedAdaptationDesign.AGFTrajectory`,
or `AssistedAdaptationDesign.SelectionProgramme` (requires `using AssistedAdaptationDesign`
for `AssistedAdaptationDesign` inputs).
"""
function compose_adaptation_bottlenecks(
        items::AbstractVector{<:BottleneckRetentionMonoid};
        ploidy::Integer = 2,
        name::Symbol = :adaptation_bottleneck
    )
    isempty(items) && return munit(BottleneckRetentionMonoid; ploidy = ploidy)
    out = reduce(compose, items)
    return BottleneckRetentionMonoid(out.ne_values; ploidy = out.ploidy, name = name)
end

function compose_adaptation_bottlenecks(
        items::AbstractVector{SelectionTradeoffOptic};
        ploidy::Integer = 2,
        name::Symbol = :adaptation_bottleneck
    )
    isempty(items) && return munit(BottleneckRetentionMonoid; ploidy = ploidy)
    monoids = BottleneckRetentionMonoid{Float64}[bottleneck_monoid(opt) for opt in items]
    return compose_adaptation_bottlenecks(monoids; ploidy = ploidy, name = name)
end

function compose_adaptation_bottlenecks(items::AbstractVector; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyAssistedAdaptationExt,
        :compose_adaptation_bottlenecks, :AssistedAdaptationDesign
    )
    return ext._compose_adaptation_bottlenecks_impl(items; kwargs...)
end

function compose_adaptation_bottlenecks(
        a::BottleneckRetentionMonoid,
        b::BottleneckRetentionMonoid;
        name::Symbol = Symbol(a.name, :_, b.name)
    )
    out = compose(a, b)
    return BottleneckRetentionMonoid(out.ne_values; ploidy = out.ploidy, name = name)
end

function compose_adaptation_bottlenecks(a, b; kwargs...)
    return compose_adaptation_bottlenecks([a, b]; kwargs...)
end

# ----------------------------------------------------------------------------
# 11. Shapley Variance-Allocation Functor & VOI Naturality (EcologicalSensitivity)
# ----------------------------------------------------------------------------

"""
    ShapleyAllocationFunctor{T <: Union{AbstractFloat, Rational}}

Represents correlated-input Shapley variance attribution as a normalized allocation
functor mapping model parameters to variance shares summing to `1` (`∑_i Sh_i = 1`),
even under arbitrarily strong input correlations where classical Sobol indices fail.

Preserves exact `Rational{BigInt}` arithmetic when constructed from integers or rationals.
Lifts `EcologicalSensitivity.ShapleyResult` via [`shapley_allocation_functor`](@ref).
"""
struct ShapleyAllocationFunctor{T <: Union{AbstractFloat, Rational}}
    parameters::Vector{Symbol}
    shapley::Vector{T}
    first_order::Union{Nothing, Vector{T}}
    total_order::Union{Nothing, Vector{T}}
    total_variance::T
    mode::Symbol
    name::Symbol
    raw::Any
    function ShapleyAllocationFunctor{T}(
            parameters::AbstractVector{Symbol},
            shapley::AbstractVector{<:Real};
            first_order::Union{Nothing, AbstractVector{<:Real}} = nothing,
            total_order::Union{Nothing, AbstractVector{<:Real}} = nothing,
            total_variance::Real = one(T),
            mode::Symbol = :direct,
            name::Symbol = :shapley_allocation,
            raw = nothing
        ) where {T <: Union{AbstractFloat, Rational}}
        d = length(parameters)
        d >= 1 || throw(ArgumentError("parameters must be non-empty"))
        length(shapley) == d ||
            throw(ArgumentError("shapley length $(length(shapley)) != $d"))
        sh = T[T(x) for x in shapley]
        tv = T(total_variance)
        if T <: AbstractFloat
            all(isfinite, sh) || throw(ArgumentError("shapley values must be finite"))
            isfinite(tv) || throw(ArgumentError("total_variance must be finite"))
        end
        tv >= zero(T) || throw(ArgumentError("total_variance must be non-negative, got $tv"))
        fo = first_order === nothing ? nothing :
            begin
                length(first_order) == d ||
                throw(ArgumentError("first_order length $(length(first_order)) != $d"))
                T[T(x) for x in first_order]
            end
        to = total_order === nothing ? nothing :
            begin
                length(total_order) == d ||
                throw(ArgumentError("total_order length $(length(total_order)) != $d"))
                T[T(x) for x in total_order]
            end
        return new{T}(Symbol[Symbol(p) for p in parameters], sh, fo, to, tv, mode, name, raw)
    end
end

function ShapleyAllocationFunctor(
        parameters::AbstractVector{Symbol},
        shapley::AbstractVector{T};
        total_variance::Real = one(Float64),
        kwargs...
    ) where {T <: Real}
    is_exact = (T <: Rational || T <: Integer) &&
        (total_variance isa Rational || total_variance isa Integer)
    if is_exact
        return ShapleyAllocationFunctor{Rational{BigInt}}(
            parameters, shapley;
            total_variance = Rational{BigInt}(total_variance),
            kwargs...
        )
    else
        return ShapleyAllocationFunctor{Float64}(
            parameters, shapley;
            total_variance = Float64(total_variance),
            kwargs...
        )
    end
end

Base.length(F::ShapleyAllocationFunctor) = length(F.parameters)

"""
    shapley_allocation_functor(parameters, shapley; total_variance=1.0, first_order=nothing,
                               total_order=nothing, mode=:direct,
                               name=:shapley_allocation) -> ShapleyAllocationFunctor
    shapley_allocation_functor(shapley_res; kwargs...) -> ShapleyAllocationFunctor

Construct a [`ShapleyAllocationFunctor`](@ref) directly or lift an
`EcologicalSensitivity.ShapleyResult` (requires `using EcologicalSensitivity`).
"""
function shapley_allocation_functor(
        parameters::AbstractVector{Symbol},
        shapley::AbstractVector{<:Real};
        kwargs...
    )
    return ShapleyAllocationFunctor(parameters, shapley; kwargs...)
end

function shapley_allocation_functor(shapley_res; kwargs...)
    ext = _require_ext(
        :CategoricalEcologySensitivityExt,
        :shapley_allocation_functor, :EcologicalSensitivity
    )
    return ext._shapley_allocation_functor_impl(shapley_res; kwargs...)
end

"""
    check_shapley_efficiency(F::ShapleyAllocationFunctor; atol=1e-9) -> NamedTuple
    check_shapley_efficiency(shapley_res; atol=1e-9) -> NamedTuple

Verify exact Shapley variance-allocation conservation `∑_i Sh_i = 1`, non-negativity
`Sh_i ≥ 0`, and unit-interval bounds `0 ≤ Sh_i ≤ 1` for a [`ShapleyAllocationFunctor`](@ref)
or `EcologicalSensitivity.ShapleyResult` (requires `using EcologicalSensitivity`).

Returns `(sum_shapley, efficiency_error, efficiency_holds, nonneg, bounded, all_pass)`.
"""
function check_shapley_efficiency(
        F::ShapleyAllocationFunctor{T};
        atol::Real = (T <: Rational) ? zero(T) : 1.0e-9
    ) where {T <: Union{AbstractFloat, Rational}}
    s = sum(F.shapley)
    err = abs(s - one(T))
    eff_ok = Bool(err <= atol)
    nn_ok = all(x -> x >= -atol, F.shapley)
    bnd_ok = all(x -> (-atol <= x) && (x <= one(T) + atol), F.shapley)
    return (
        sum_shapley = s,
        efficiency_error = err,
        efficiency_holds = eff_ok,
        nonneg = nn_ok,
        bounded = bnd_ok,
        all_pass = (eff_ok && nn_ok && bnd_ok),
    )
end

function check_shapley_efficiency(shapley_res; atol::Real = 1.0e-9)
    ext = _require_ext(
        :CategoricalEcologySensitivityExt,
        :check_shapley_efficiency, :EcologicalSensitivity
    )
    return ext._check_shapley_efficiency_impl(shapley_res; atol = atol)
end

function _descending_ranks(xs::AbstractVector{<:Real})::Vector{Int}
    n = length(xs)
    order = sortperm(Float64.(xs); rev = true)
    ranks = Vector{Int}(undef, n)
    for (r, idx) in enumerate(order)
        ranks[idx] = r
    end
    return ranks
end

function _kendall_tau_b(x::AbstractVector{Float64}, y::AbstractVector{Float64}, atol::Float64)::Float64
    n = length(x)
    n < 2 && return NaN
    conc = 0
    disc = 0
    tx = 0
    ty = 0
    for i in 1:(n - 1), j in (i + 1):n
        dx = x[i] - x[j]
        dy = y[i] - y[j]
        zx = abs(dx) <= atol
        zy = abs(dy) <= atol
        if zx && zy
            continue
        elseif zx
            tx += 1
        elseif zy
            ty += 1
        elseif (dx > 0.0 && dy > 0.0) || (dx < 0.0 && dy < 0.0)
            conc += 1
        else
            disc += 1
        end
    end
    denom = sqrt(Float64(conc + disc + tx) * Float64(conc + disc + ty))
    return denom == 0.0 ? 0.0 : Float64(conc - disc) / denom
end

"""
    check_sensitivity_voi_naturality(F::ShapleyAllocationFunctor, evppi; atol=1e-9) -> NamedTuple
    check_sensitivity_voi_naturality(comp; atol=1e-9) -> NamedTuple
    check_sensitivity_voi_naturality(shapley_res, evppi; atol=1e-9) -> NamedTuple

Test order-preserving naturality between Shapley variance-allocation functor ranks and
epistemic Value of Information (`EVPPI`) ranks, detecting priority inversions where a
parameter has strictly higher sensitivity share yet strictly lower epistemic EVPPI.

Accepts a [`ShapleyAllocationFunctor`](@ref) paired with an `evppi` vector, or an
`EcologicalSensitivity.ShapleyResult` / `EcologicalSensitivity.SensitivityVOIComparison`
(requires `using EcologicalSensitivity`).

Returns `(parameters, sensitivity_ranks, voi_ranks, inversions, n_inversions, kendall_tau,
natural, all_pass)`.
"""
function check_sensitivity_voi_naturality(
        F::ShapleyAllocationFunctor,
        evppi::AbstractVector{<:Real};
        atol::Real = 1.0e-9
    )
    d = length(F.parameters)
    length(evppi) == d ||
        throw(ArgumentError("evppi length $(length(evppi)) != $d"))
    sh = Float64.(F.shapley)
    ev = Float64.(evppi)
    tol = Float64(atol)
    invs = Tuple{Symbol, Symbol}[]
    for i in 1:d, j in 1:d
        i == j && continue
        if (sh[i] > sh[j] + tol) && (ev[j] > ev[i] + tol)
            push!(invs, (F.parameters[i], F.parameters[j]))
        end
    end
    nat = isempty(invs)
    tau = _kendall_tau_b(sh, ev, tol)
    return (
        parameters = copy(F.parameters),
        sensitivity_ranks = _descending_ranks(sh),
        voi_ranks = _descending_ranks(ev),
        inversions = invs,
        n_inversions = length(invs),
        kendall_tau = tau,
        natural = nat,
        all_pass = nat,
    )
end

function check_sensitivity_voi_naturality(comp; atol::Real = 1.0e-9)
    ext = _require_ext(
        :CategoricalEcologySensitivityExt,
        :check_sensitivity_voi_naturality, :EcologicalSensitivity
    )
    return ext._check_sensitivity_voi_naturality_impl(comp; atol = atol)
end

function check_sensitivity_voi_naturality(
        shapley_res,
        evppi::AbstractVector{<:Real};
        atol::Real = 1.0e-9
    )
    ext = _require_ext(
        :CategoricalEcologySensitivityExt,
        :check_sensitivity_voi_naturality, :EcologicalSensitivity
    )
    return ext._check_sensitivity_voi_naturality_impl(shapley_res, evppi; atol = atol)
end

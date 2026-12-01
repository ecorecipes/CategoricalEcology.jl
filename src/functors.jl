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

Verify exact polymatroid submodularity `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)`, returning
`(rk_A, rk_B, rk_union, rk_inter, slack, submodular, all_pass)`.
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
    sub_ok = Bool(lhs <= rhs + atol)
    return (rk_A=rA, rk_B=rB, rk_union=rU, rk_inter=rI,
            slack=(rhs - lhs), submodular=sub_ok, all_pass=sub_ok)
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

function _resolve_presheaf_scale(scale::Union{Nothing,Symbol},
                                 type::Union{Nothing,Symbol})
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
function check_presheaf_naturality(ps::SpatialPresheaf, model, x_bounds, y_bounds;
                                   scale::Union{Nothing,Symbol}=nothing,
                                   type::Union{Nothing,Symbol}=nothing,
                                   atol::Real=1e-10)
    ext = _require_ext(:CategoricalEcologyEDMExt,
                       :check_presheaf_naturality, :EcologicalDistributionModels)
    return ext._check_presheaf_naturality_impl(ps, model, x_bounds, y_bounds;
                                               scale=scale, type=type, atol=atol)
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
struct BottleneckRetentionMonoid{T<:Real}
    ne_values::Vector{T}
    ploidy::Int
    name::Symbol
    function BottleneckRetentionMonoid{T}(ne_values::AbstractVector{<:Real};
                                          ploidy::Integer=2,
                                          name::Symbol=:bottleneck) where {T<:Real}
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

function BottleneckRetentionMonoid(ne_values::AbstractVector{T};
                                   ploidy::Integer=2,
                                   name::Symbol=:bottleneck) where {T<:Real}
    return BottleneckRetentionMonoid{T}(ne_values; ploidy=ploidy, name=name)
end

Base.length(m::BottleneckRetentionMonoid) = length(m.ne_values)
Base.isempty(m::BottleneckRetentionMonoid) = isempty(m.ne_values)

function munit(::Type{BottleneckRetentionMonoid{T}}; ploidy::Integer=2) where {T<:Real}
    return BottleneckRetentionMonoid{T}(T[]; ploidy=ploidy, name=:munit_bottleneck)
end

function munit(::Type{BottleneckRetentionMonoid}; ploidy::Integer=2)
    return munit(BottleneckRetentionMonoid{Float64}; ploidy=ploidy)
end

function compose(a::BottleneckRetentionMonoid{T1},
                 b::BottleneckRetentionMonoid{T2}) where {T1<:Real,T2<:Real}
    a.ploidy == b.ploidy ||
        throw(CospanInterfaceError(:compose,
                                   "ploidy mismatch: $(a.ploidy) != $(b.ploidy)"))
    T = promote_type(T1, T2)
    return BottleneckRetentionMonoid{T}(vcat(T.(a.ne_values), T.(b.ne_values));
                                        ploidy=a.ploidy,
                                        name=Symbol(a.name, :_, b.name))
end

(⋅)(a::BottleneckRetentionMonoid, b::BottleneckRetentionMonoid) = compose(a, b)

"""
    cumulative_retention(m::BottleneckRetentionMonoid)

Evaluate exact cumulative neutral genetic variance retention
`Q_T = ∏_t (1 - 1 / (ploidy * N_e(t)))` (returns `1` for an empty sequence). Preserves exact
`Rational{BigInt}` arithmetic when `m.ne_values` contains integers or rationals.
"""
function cumulative_retention(m::BottleneckRetentionMonoid{T}) where {T<:Real}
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
function harmonic_effective_size(m::BottleneckRetentionMonoid{T}) where {T<:Real}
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
function check_bottleneck_bound(m::BottleneckRetentionMonoid{T};
                                atol::Real=(T <: Rational || T <: Integer) ? 0 : 1e-12) where {T<:Real}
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
    ne_ok = Bool(ne_exact <= Float64(ne_harm) + 1e-10)
    return (exact_retention=Q_T, harmonic_ne=ne_harm, harmonic_retention_pow=harm_pow,
            exact_ne=ne_exact, retention_bound_holds=ret_ok, ne_bound_holds=ne_ok,
            all_pass=(ret_ok && ne_ok))
end

"""
    bottleneck_monoid(ne_values::AbstractVector{<:Real}; ploidy=2, name=:bottleneck) -> BottleneckRetentionMonoid
    bottleneck_monoid(x; kwargs...) -> BottleneckRetentionMonoid

Construct a [`BottleneckRetentionMonoid`](@ref) directly from a vector of per-generation
effective sizes, or lift an `EffectivePopulationSize.BottleneckAnalysisResult` or
`StructuredPopulationSpec` (requires `using EffectivePopulationSize`).
"""
function bottleneck_monoid(ne_values::AbstractVector{<:Real};
                           ploidy::Integer=2, name::Symbol=:bottleneck)
    return BottleneckRetentionMonoid(ne_values; ploidy=ploidy, name=name)
end

function bottleneck_monoid(x; kwargs...)
    ext = _require_ext(:CategoricalEcologyEffectiveSizeExt,
                       :bottleneck_monoid, :EffectivePopulationSize)
    return ext._bottleneck_monoid_impl(x; kwargs...)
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
struct DirectionalAdaptiveFunctor{T<:Real}
    G::Matrix{T}
    selection_gradient::Vector{T}
    trait_names::Vector{Symbol}
    environment::Symbol
    name::Symbol
    function DirectionalAdaptiveFunctor{T}(G::AbstractMatrix{<:Real},
                                           selection_gradient::AbstractVector{<:Real};
                                           trait_names::Union{Nothing,
                                                              AbstractVector{Symbol}}=nothing,
                                           environment::Symbol=:default,
                                           name::Symbol=:adaptive_functor,
                                           atol::Real=1e-9) where {T<:Real}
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

function DirectionalAdaptiveFunctor(G::AbstractMatrix{T},
                                    selection_gradient::AbstractVector{<:Real};
                                    kwargs...) where {T<:Real}
    return DirectionalAdaptiveFunctor{T}(G, selection_gradient; kwargs...)
end

"""
    directional_adaptive_variance(F::DirectionalAdaptiveFunctor; beta=F.selection_gradient)
    directional_adaptive_variance(G::AbstractMatrix{<:Real}, beta::AbstractVector{<:Real})

Evaluate the directional adaptive genetic variance quadratic form `A(E) = βᵀ G β`. Preserves
exact `Rational{BigInt}` arithmetic when inputs are integers or rationals.
"""
function directional_adaptive_variance(G::AbstractMatrix{T1},
                                       beta::AbstractVector{T2}) where {T1<:Real,T2<:Real}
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

function directional_adaptive_variance(F::DirectionalAdaptiveFunctor;
                                       beta::AbstractVector{<:Real}=F.selection_gradient)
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
function check_loewner_drift(F_before::DirectionalAdaptiveFunctor,
                             F_after::DirectionalAdaptiveFunctor;
                             atol::Real=1e-9)
    size(F_before.G) == size(F_after.G) ||
        throw(ArgumentError("covariance matrices must have matching dimensions"))
    D = Float64.(F_before.G) .- Float64.(F_after.G)
    lam_min = eigmin(Symmetric(0.5 .* (D .+ transpose(D))))
    loewner_ok = Bool(lam_min >= -Float64(atol))
    a_before = directional_adaptive_variance(F_before)
    a_after = directional_adaptive_variance(F_after; beta=F_before.selection_gradient)
    ratio = Float64(a_before) > 0.0 ? Float64(a_after) / Float64(a_before) : NaN
    mono_ok = Bool(Float64(a_after) <= Float64(a_before) + Float64(atol))
    is_scalar = isfinite(ratio) &&
                maximum(abs.(Float64.(F_after.G) .- ratio .* Float64.(F_before.G))) <=
                Float64(atol)
    return (adaptive_variance_before=a_before, adaptive_variance_after=a_after,
            retention_ratio=ratio, min_diff_eigenvalue=Float64(lam_min),
            loewner_psd=loewner_ok, adaptive_monotone=mono_ok,
            is_scalar_drift=is_scalar, all_pass=(loewner_ok && mono_ok))
end

"""
    as_adaptive_functor(G::AbstractMatrix{<:Real}, beta::AbstractVector{<:Real}; kwargs...) -> DirectionalAdaptiveFunctor
    as_adaptive_functor(spec; kwargs...) -> DirectionalAdaptiveFunctor

Construct a [`DirectionalAdaptiveFunctor`](@ref) directly from `(G, beta)`, or lift an
`EffectivePopulationSize.GeneticCovarianceSpec` (requires `using EffectivePopulationSize`).
"""
function as_adaptive_functor(G::AbstractMatrix{<:Real},
                             beta::AbstractVector{<:Real}; kwargs...)
    return DirectionalAdaptiveFunctor(G, beta; kwargs...)
end

function as_adaptive_functor(spec; kwargs...)
    ext = _require_ext(:CategoricalEcologyEffectiveSizeExt,
                       :as_adaptive_functor, :EffectivePopulationSize)
    return ext._as_adaptive_functor_impl(spec; kwargs...)
end

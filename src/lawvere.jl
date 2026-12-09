#=
Lawvere [0, ∞]-enriched categories (Cost-Cat), tropical min-plus closure,
and Leinster (2021) change-of-base functors into similarity-enriched diversity.
=#

"""
    LawvereCategory{T<:Real}

A finite Lawvere `[0, ∞]`-enriched category (`Cost`-Cat): an object set `objects::Vector{Symbol}`
and a directed distance/cost matrix `dist::Matrix{T}` where `dist[i, j]` is the hom-object
`Cost(i, j)` (`dist[i, i] == 0`, `dist[i, k] ≤ dist[i, j] + dist[j, k]`).

Symmetry (`dist[i, j] == dist[j, i]`) is NOT required: anisotropic wildfire arrival times
(`LandscapeDisturbance.FireLandscape`) and dendritic river passabilities (`LandscapeConnectivity.RiverNetwork`)
are genuinely directed Lawvere categories, while least-cost resistance, effective resistance,
and phylogenetic cophenetic distances are symmetric.
"""
struct LawvereCategory{T <: Real}
    objects::Vector{Symbol}
    dist::Matrix{T}
    symmetric::Bool
    name::Symbol
    function LawvereCategory{T}(
            objects::AbstractVector{Symbol},
            dist::AbstractMatrix{<:Real};
            name::Symbol = :lawvere_cost_cat,
            atol::Real = (T <: Rational || T <: Integer) ? 0 : 1.0e-10
        ) where {T <: Real}
        n = length(objects)
        size(dist) == (n, n) ||
            throw(ArgumentError("dist must be $n × $n, got $(size(dist))"))
        D = Matrix{T}(dist)
        for i in 1:n, j in 1:n
            D[i, j] < -atol &&
                throw(ArgumentError("Lawvere cost entry ($i, $j) = $(D[i, j]) is negative"))
        end
        sym = all(
            begin
                a, b = D[i, j], D[j, i]
                (isinf(a) && isinf(b)) || abs(a - b) <= atol
            end
                for i in 1:n, j in 1:n
        )
        return new{T}(collect(Symbol, objects), D, sym, name)
    end
end

function LawvereCategory(
        objects::AbstractVector{Symbol},
        dist::AbstractMatrix{T}; kwargs...
    ) where {T <: Real}
    return LawvereCategory{T}(objects, dist; kwargs...)
end

Base.length(L::LawvereCategory) = length(L.objects)
Base.eltype(::Type{LawvereCategory{T}}) where {T} = T
Base.eltype(L::LawvereCategory{T}) where {T} = T

"""
    triangle_defect(L::LawvereCategory) -> Float64

Maximum violation `max(0, d(i, k) - (d(i, j) + d(j, k)))` of the Lawvere triangle
inequality across all finite triples `(i, j, k)`.
"""
function triangle_defect(L::LawvereCategory)
    D = L.dist
    n = length(L.objects)
    max_def = 0.0
    for i in 1:n, j in 1:n, k in 1:n
        if isfinite(D[i, j]) && isfinite(D[j, k])
            rhs = Float64(D[i, j]) + Float64(D[j, k])
            lhs = Float64(D[i, k])
            if isinf(lhs)
                return Inf
            end
            def = lhs - rhs
            def > max_def && (max_def = def)
        end
    end
    return max_def
end

"""
    check_lawvere_axioms(L::LawvereCategory; atol=1e-10) -> NamedTuple

Verify all Lawvere `[0, ∞]`-category axioms (`identity_zero`, `nonneg`, `triangle`,
`all_pass`, `max_triangle_defect`).
"""
function check_lawvere_axioms(
        L::LawvereCategory{T};
        atol::Real = (T <: Rational || T <: Integer) ? 0 : 1.0e-10
    ) where {T <: Real}
    D = L.dist
    n = length(L.objects)
    id_ok = all(abs(D[i, i]) <= atol for i in 1:n)
    nn_ok = all(D[i, j] >= -atol for i in 1:n, j in 1:n)
    def = triangle_defect(L)
    tri_ok = def <= atol
    return (
        identity_zero = id_ok, nonneg = nn_ok, triangle = tri_ok,
        all_pass = (id_ok && nn_ok && tri_ok), max_triangle_defect = def,
    )
end

"""
    tropical_compose(A::AbstractMatrix, B::AbstractMatrix) -> Matrix

Tropical `(min, +)` matrix multiplication `(A ⊙ B)[i, k] = min_j (A[i, j] + B[j, k])`.
Preserves exact `Rational` entries when inputs are finite rationals.
"""
function tropical_compose(
        A::AbstractMatrix{T1},
        B::AbstractMatrix{T2}
    ) where {T1 <: Real, T2 <: Real}
    size(A, 2) == size(B, 1) ||
        throw(ArgumentError("incompatible matrix dimensions $(size(A)) and $(size(B))"))
    m, p = size(A)
    n = size(B, 2)
    T = promote_type(T1, T2)
    C = Matrix{T}(undef, m, n)
    for i in 1:m, k in 1:n
        best = A[i, 1] + B[1, k]
        for j in 2:p
            cand = A[i, j] + B[j, k]
            if cand < best
                best = cand
            end
        end
        C[i, k] = best
    end
    return C
end

"""
    tropical_closure(L::LawvereCategory) -> LawvereCategory

Compute the free Lawvere metric closure via Floyd–Warshall tropical relaxation, producing
the shortest-path `[0, ∞]`-enriched category satisfying `triangle_defect == 0`.
"""
function tropical_closure(L::LawvereCategory{T}) where {T <: Real}
    D = copy(L.dist)
    n = length(L.objects)
    for i in 1:n
        D[i, i] = zero(T)
    end
    for k in 1:n, i in 1:n, j in 1:n
        if isfinite(D[i, k]) && isfinite(D[k, j])
            cand = D[i, k] + D[k, j]
            if cand < D[i, j]
                D[i, j] = cand
            end
        end
    end
    return LawvereCategory{T}(L.objects, D; name = Symbol(L.name, :_closed))
end

"""
    change_of_base(L::LawvereCategory; scale=1.0) -> Matrix{Float64}

Apply Leinster's monoidal change-of-base functor `exp(-d / scale): ([0, ∞], ≥, +, 0) → ([0, 1], ≤, ×, 1)`,
sending a Lawvere `[0, ∞]`-enriched category to its similarity matrix `Z[i, j] = exp(-D[i, j] / scale)`.
"""
function change_of_base(L::LawvereCategory; scale::Real = 1.0)
    scale > 0 || throw(ArgumentError("scale must be positive, got $scale"))
    s = Float64(scale)
    n = length(L.objects)
    Z = Matrix{Float64}(undef, n, n)
    for i in 1:n, j in 1:n
        d = Float64(L.dist[i, j])
        Z[i, j] = isinf(d) ? 0.0 : exp(-d / s)
    end
    return Z
end

"""
    enriched_magnitude(L::LawvereCategory; scale=1.0, atol=1e-10) -> Float64

Compute Leinster's enriched-category magnitude `|L|` at scale `scale`: the sum of entries
of the weighting vector `w` satisfying `Z * w = 1` where `Z = change_of_base(L; scale)`.
"""
function enriched_magnitude(L::LawvereCategory; scale::Real = 1.0, atol::Real = 1.0e-10)
    Z = change_of_base(L; scale = scale)
    n = size(Z, 1)
    n == 0 && return 0.0
    w = pinv(Z; atol = atol) * ones(Float64, n)
    return sum(w)
end

"""
    as_lawvere_category(x; kwargs...) -> LawvereCategory

Unified functor lifting a domain object into a [`LawvereCategory`](@ref):
- `LandscapeConnectivity.ResistanceSurface` / `OpenResistanceNetwork` / `HabitatNetwork`
- `LandscapeDisturbance.FireLandscape` (asymmetric tropical MTT travel times)
- `BiodiversityMetrics.PhyloTree` / `DissimilarityMatrix`
- `EffectivePopulationSize.StructuredPopulationSpec` (directed migration-cost Lawvere category)
- `EcologicalMetaAnalysis.MetaAnalysisResult` / [`MetaPoolingFunctor`](@ref) (study effect-size metric with pooled barycentre)
- `EcologicalCausalInference.CausalDAG` / `ADMG` / [`MarkovInterventionDiagram`](@ref) (directed causal path lengths)
- `EcologicalKnowledgeGraphs.EcoKnowledgeGraph` / `BBNetModel` (directed shortest-path hop/cost category)
- [`OpenResistorCospan`](@ref) / [`OpenFireCospan`](@ref) / [`OpenTransferCospan`](@ref) / [`OpenKnowledgeGraphCospan`](@ref)
"""
function as_lawvere_category(c::OpenResistorCospan; name::Symbol = c.name)
    return LawvereCategory(c.node_names, effective_resistance_matrix(c); name = name)
end

function as_lawvere_category(c::OpenFireCospan; name::Symbol = c.name)
    return tropical_closure(LawvereCategory(c.node_names, c.travel_times; name = name))
end

function as_lawvere_category(c::OpenTransferCospan; name::Symbol = c.name)
    n = length(c.node_names)
    D = fill(Inf, n, n)
    for i in 1:n
        D[i, i] = 0.0
    end
    for e in parts(c.graph, :Edge)
        u = subpart(c.graph, e, :src)
        v = subpart(c.graph, e, :tgt)
        w_raw = subpart(c.graph, e, :weight)
        if w_raw isa Real
            w = Float64(w_raw)
            if w < D[u, v]
                D[u, v] = w
            end
        end
    end
    return tropical_closure(LawvereCategory(c.node_names, D; name = name))
end

function as_lawvere_category(
        c::OpenKnowledgeGraphCospan;
        name::Symbol = c.name,
        edge_cost::Symbol = :unit
    )
    edge_cost in (:unit, :weight, :abs_weight) || throw(
        ArgumentError("edge_cost must be :unit, :weight, or :abs_weight, got :$edge_cost")
    )
    n = length(c.node_names)
    D = fill(Inf, n, n)
    for i in 1:n
        D[i, i] = 0.0
    end
    for e in parts(c.graph, :Edge)
        u = subpart(c.graph, e, :src)
        v = subpart(c.graph, e, :tgt)
        w_entry = subpart(c.graph, e, :weight)
        w_entry isa Real || continue
        w_raw = Float64(w_entry)
        w = if edge_cost === :unit
            1.0
        elseif edge_cost === :abs_weight
            abs(w_raw)
        else
            w_raw >= 0.0 || throw(
                ArgumentError(
                    "edge_cost = :weight requires non-negative edge weights, got $w_raw"
                )
            )
            w_raw
        end
        if w < D[u, v]
            D[u, v] = w
        end
    end
    return tropical_closure(LawvereCategory(c.node_names, D; name = name))
end

function as_lawvere_category(x; kwargs...)
    for (ext_name, pred) in
        (
            (:CategoricalEcologyLandscapeConnectivityExt, :_handles_lawvere),
            (:CategoricalEcologyLandscapeDisturbanceExt, :_handles_lawvere),
            (:CategoricalEcologyBiodiversityMetricsExt, :_handles_lawvere),
            (:CategoricalEcologyBNLearningExt, :_handles_lawvere),
            (:CategoricalEcologyElicitationExt, :_handles_lawvere),
            (:CategoricalEcologyEffectiveSizeExt, :_handles_lawvere),
            (:CategoricalEcologyMetaAnalysisExt, :_handles_lawvere),
            (:CategoricalEcologyCausalInferenceExt, :_handles_lawvere),
            (:CategoricalEcologyKnowledgeGraphsExt, :_handles_lawvere),
        )
        ext = Base.get_extension(CategoricalEcology, ext_name)
        if ext !== nothing && getfield(ext, pred)(x)
            return ext._as_lawvere_impl(x; kwargs...)
        end
    end
    throw(
        MissingEcologyExtensionError(
            :as_lawvere_category,
            :LandscapeConnectivity_or_LandscapeDisturbance_or_BiodiversityMetrics
        )
    )
end

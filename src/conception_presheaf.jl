#=
Conception presheaves, broken-naturality conceptual slippage, and global sections as
conception-unanimous decisions (Newman & Peres-Neto, 2026, Ecological Monographs,
doi:10.1002/ecm.70098, Fig. 3).
=#

function _normalize_conception_restrictions(
        conceptions::Vector{Symbol},
        restrictions
    )::Vector{Tuple{Int, Int}}
    n_c = length(conceptions)
    if restrictions === nothing
        pairs = Tuple{Int, Int}[]
        sizehint!(pairs, n_c * max(n_c - 1, 0))
        for i in 1:n_c, j in 1:n_c
            i == j && continue
            push!(pairs, (i, j))
        end
        return pairs
    end
    idx_map = Dict{Symbol, Int}()
    for (i, nm) in enumerate(conceptions)
        idx_map[nm] = i
    end
    out = Tuple{Int, Int}[]
    seen = Set{Tuple{Int, Int}}()
    for item in restrictions
        src_raw, dst_raw = if item isa Pair
            (first(item), last(item))
        elseif item isa Tuple && length(item) == 2
            (item[1], item[2])
        else
            throw(
                ArgumentError(
                    "restriction morphism must be a 2-tuple or Pair of indices/conception names; got $(typeof(item))"
                )
            )
        end
        src = if src_raw isa Integer
            Int(src_raw)
        elseif src_raw isa Symbol
            haskey(idx_map, src_raw) ||
                throw(ArgumentError("unknown source conception :$src_raw in restrictions"))
            idx_map[src_raw]
        else
            throw(ArgumentError("invalid restriction source $(repr(src_raw))"))
        end
        dst = if dst_raw isa Integer
            Int(dst_raw)
        elseif dst_raw isa Symbol
            haskey(idx_map, dst_raw) ||
                throw(ArgumentError("unknown target conception :$dst_raw in restrictions"))
            idx_map[dst_raw]
        else
            throw(ArgumentError("invalid restriction target $(repr(dst_raw))"))
        end
        (1 <= src <= n_c && 1 <= dst <= n_c) ||
            throw(
            ArgumentError(
                "restriction ($src, $dst) out of bounds for $n_c conceptions"
            )
        )
        edge = (src, dst)
        if !(edge in seen)
            push!(seen, edge)
            push!(out, edge)
        end
    end
    return out
end

function _validate_slippage_atol(atol::Real)
    if atol isa AbstractFloat
        (isfinite(atol) && atol >= 0) ||
            throw(ArgumentError("atol must be finite and non-negative; got $atol"))
    else
        atol >= 0 ||
            throw(ArgumentError("atol must be non-negative; got $atol"))
    end
    return atol
end

@inline function _within_tol(diff::T, atol::Union{Nothing, Real})::Bool where {T <: Real}
    if atol === nothing
        if T <: Union{Integer, Rational}
            return diff <= zero(T)
        else
            return Float64(diff) <= 1.0e-12
        end
    elseif T <: Union{Integer, Rational} && atol isa Union{Integer, Rational}
        return Rational{BigInt}(diff) <= Rational{BigInt}(atol)
    else
        return Float64(diff) <= Float64(atol)
    end
end

@inline function _exceeds_tol(val::T, atol::Union{Nothing, Real})::Bool where {T <: Real}
    return !_within_tol(val, atol)
end

"""
    ConceptionPresheaf{T <: Real}

Immutable presheaf-like representation of an indexed family of rival ecological value or
evaluation functors over a finite poset/category of admissible conceptual specifications
(Newman & Peres-Neto, 2026, *Ecological Monographs*, `10.1002/ecm.70098`, Fig. 3).

Preserves exact `Integer`, `Rational`, or `Rational{BigInt}` arithmetic whenever `scores`
are exact.

# Fields
- `conceptions::Vector{Symbol}`: distinct conception labels (objects of the index category).
- `actions::Vector{Symbol}`: distinct candidate management actions or conservation sites.
- `layers::Vector{Symbol}`: per-conception commitment layers (for example `:substantive`,
  `:representational`, or `:technical`).
- `scores::Matrix{T}`: `n_conceptions × n_actions` evaluation matrix where `scores[c, a]`
  is the utility or diversity score ``U_c(a)`` of action `a` under conception `c`.
- `restrictions::Vector{Tuple{Int, Int}}`: directed restriction/refinement morphisms
  `(c_src, c_dst)` between conceptions (for example taxonomic richness → Shannon → Simpson,
  or observed richness → dark-inclusive richness). Defaults to all ordered distinct pairs.
- `name::Symbol`: human-readable identifier for this conception presheaf.
"""
struct ConceptionPresheaf{T <: Real}
    conceptions::Vector{Symbol}
    actions::Vector{Symbol}
    layers::Vector{Symbol}
    scores::Matrix{T}
    restrictions::Vector{Tuple{Int, Int}}
    name::Symbol

    function ConceptionPresheaf{T}(
            conceptions::AbstractVector{Symbol},
            actions::AbstractVector{Symbol},
            scores::AbstractMatrix{<:Real};
            layers::Union{Nothing, AbstractVector{Symbol}} = nothing,
            restrictions = nothing,
            name::Symbol = :conception_presheaf
        ) where {T <: Real}
        cvec = Symbol[c for c in conceptions]
        avec = Symbol[a for a in actions]
        n_c = length(cvec)
        n_a = length(avec)
        n_c >= 1 || throw(ArgumentError("conceptions must be non-empty"))
        n_a >= 1 || throw(ArgumentError("actions must be non-empty"))
        length(unique(cvec)) == n_c ||
            throw(ArgumentError("conceptions must contain unique labels"))
        length(unique(avec)) == n_a ||
            throw(ArgumentError("actions must contain unique labels"))
        size(scores) == (n_c, n_a) ||
            throw(
            ArgumentError(
                "scores size $(size(scores)) must match (n_conceptions=$n_c, n_actions=$n_a)"
            )
        )
        lvec = if layers === nothing
            fill(:substantive, n_c)
        else
            length(layers) == n_c ||
                throw(
                ArgumentError(
                    "layers length $(length(layers)) must match n_conceptions ($n_c)"
                )
            )
            Symbol[l for l in layers]
        end
        S = Matrix{T}(undef, n_c, n_a)
        for j in 1:n_a, i in 1:n_c
            val = T(scores[i, j])
            if T <: AbstractFloat
                isfinite(val) ||
                    throw(ArgumentError("scores[$i, $j] must be finite; got $val"))
            end
            S[i, j] = val
        end
        rvec = _normalize_conception_restrictions(cvec, restrictions)
        return new{T}(cvec, avec, lvec, S, rvec, name)
    end
end

function ConceptionPresheaf(
        conceptions::AbstractVector{Symbol},
        actions::AbstractVector{Symbol},
        scores::AbstractMatrix{T};
        layers::Union{Nothing, AbstractVector{Symbol}} = nothing,
        restrictions = nothing,
        name::Symbol = :conception_presheaf
    ) where {T <: Real}
    S_el = isconcretetype(T) ? T : promote_type(typeof.(vec(scores))...)
    return ConceptionPresheaf{S_el}(
        conceptions, actions, scores;
        layers = layers, restrictions = restrictions, name = name
    )
end

Base.size(P::ConceptionPresheaf) = size(P.scores)
Base.length(P::ConceptionPresheaf) = length(P.conceptions)

function Base.show(io::IO, P::ConceptionPresheaf{T}) where {T}
    print(
        io,
        "ConceptionPresheaf{",
        T,
        "}(:",
        P.name,
        ", ",
        length(P.conceptions),
        " conceptions × ",
        length(P.actions),
        " actions, ",
        length(P.restrictions),
        " restriction(s))"
    )
    return nothing
end

"""
    conception_presheaf(conceptions, actions, scores;
                        layers = nothing, restrictions = nothing,
                        name = :conception_presheaf) -> ConceptionPresheaf
    conception_presheaf(x; kwargs...) -> ConceptionPresheaf

Construct a [`ConceptionPresheaf`](@ref) directly from conception labels, action labels, and
a `n_conceptions × n_actions` score matrix (preserving exact `Integer`/`Rational` types when
supplied), or lift a pluralistic biodiversity assessment such as
`BiodiversityMetrics.BiodiversityDashboard` or
`Vector{BiodiversityMetrics.SpeciesContributionProfile}` (requires
`using BiodiversityMetrics`).
"""
function conception_presheaf(
        conceptions::AbstractVector{Symbol},
        actions::AbstractVector{Symbol},
        scores::AbstractMatrix{<:Real};
        layers::Union{Nothing, AbstractVector{Symbol}} = nothing,
        restrictions = nothing,
        name::Symbol = :conception_presheaf
    )
    return ConceptionPresheaf(
        conceptions, actions, scores;
        layers = layers, restrictions = restrictions, name = name
    )
end

function conception_presheaf(x; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyBiodiversityMetricsExt,
        :conception_presheaf, :BiodiversityMetrics
    )
    return ext._conception_presheaf_impl(x; kwargs...)
end

function _optimal_action_indices(
        P::ConceptionPresheaf{T},
        atol::Union{Nothing, Real}
    )::Tuple{Vector{Vector{Int}}, Vector{T}} where {T <: Real}
    atol === nothing || _validate_slippage_atol(atol)
    n_c, n_a = size(P.scores)
    opt_idxs = Vector{Vector{Int}}(undef, n_c)
    max_vals = Vector{T}(undef, n_c)
    for c in 1:n_c
        best = P.scores[c, 1]
        for a in 2:n_a
            v = P.scores[c, a]
            v > best && (best = v)
        end
        max_vals[c] = best
        idxs = Int[]
        for a in 1:n_a
            diff = best - P.scores[c, a]
            if _within_tol(diff, atol)
                push!(idxs, a)
            end
        end
        opt_idxs[c] = idxs
    end
    return opt_idxs, max_vals
end

"""
    optimal_subpresheaf(P::ConceptionPresheaf; atol = nothing) -> Vector{Vector{Symbol}}

Compute the optimal-action subpresheaf of `P`: for each conception ``c``, return the vector
of actions attaining ``\\arg\\max_a U_c(a)`` (within `atol`, defaulting to exact `0` for
`Integer`/`Rational` scores and `1e-12` for floating-point scores).
"""
function optimal_subpresheaf(
        P::ConceptionPresheaf;
        atol::Union{Nothing, Real} = nothing
    )::Vector{Vector{Symbol}}
    opt_idxs, _ = _optimal_action_indices(P, atol)
    out = Vector{Vector{Symbol}}(undef, length(opt_idxs))
    for c in eachindex(opt_idxs)
        idxs = opt_idxs[c]
        syms = Vector{Symbol}(undef, length(idxs))
        for k in eachindex(idxs)
            syms[k] = P.actions[idxs[k]]
        end
        out[c] = syms
    end
    return out
end

"""
    conception_global_sections(P::ConceptionPresheaf; atol = nothing) -> Vector{Symbol}

Return the **global sections** ``\\bigcap_{c \\in \\mathcal{C}} \\arg\\max_a U_c(a)`` of the
optimal-action subpresheaf of `P`: actions simultaneously optimal across every conception in
`P` (conception-unanimous decisions, preserving `P.actions` ordering).

An empty result diagnoses irreducible normative/conceptual contestation (such as Newman &
Peres-Neto's conservation trolley problem) where no single action achieves zero regret under
all admissible conceptions.
"""
function conception_global_sections(
        P::ConceptionPresheaf;
        atol::Union{Nothing, Real} = nothing
    )::Vector{Symbol}
    opt_idxs, _ = _optimal_action_indices(P, atol)
    n_a = length(P.actions)
    gs = Symbol[]
    for a in 1:n_a
        unanimous = true
        for c in eachindex(opt_idxs)
            if !(a in opt_idxs[c])
                unanimous = false
                break
            end
        end
        unanimous && push!(gs, P.actions[a])
    end
    return gs
end

"""
    ConceptualSlippageReport{T <: Real}

Diagnostic report returned by [`check_conceptual_slippage`](@ref) quantifying broken
naturality (conceptual slippage) across the restriction morphisms of a
[`ConceptionPresheaf`](@ref).

# Fields
- `conceptions::Vector{Symbol}`: conception labels evaluated.
- `actions::Vector{Symbol}`: action labels evaluated.
- `restrictions::Vector{Tuple{Int, Int}}`: directed restriction morphisms `(c_src, c_dst)`
  audited for slippage.
- `optimal_actions::Vector{Vector{Symbol}}`: per-conception optimal subpresheaf
  ``\\arg\\max_a U_c(a)``.
- `global_sections::Vector{Symbol}`: conception-unanimous actions
  ``\\bigcap_c \\arg\\max_a U_c(a)``.
- `slippage_matrix::Matrix{T}`: `n_conceptions × n_conceptions` matrix whose `(i, j)` entry
  is the exact conceptual slippage defect
  ``\\Delta_{i \\to j} = \\max_{a^* \\in \\arg\\max U_i} (\\max_a U_j(a) - U_j(a^*)) \\ge 0``.
- `max_slippage::T`: maximum conceptual slippage across all audited `restrictions`.
- `slipping_pairs::Vector{Tuple{Symbol, Symbol}}`: all restriction pairs
  `(conceptions[src], conceptions[dst])` whose slippage strictly exceeds `atol`.
- `all_pass::Bool`: `true` if and only if `max_slippage <= atol` (zero conceptual slippage
  across all audited restriction morphisms).
"""
struct ConceptualSlippageReport{T <: Real}
    conceptions::Vector{Symbol}
    actions::Vector{Symbol}
    restrictions::Vector{Tuple{Int, Int}}
    optimal_actions::Vector{Vector{Symbol}}
    global_sections::Vector{Symbol}
    slippage_matrix::Matrix{T}
    max_slippage::T
    slipping_pairs::Vector{Tuple{Symbol, Symbol}}
    all_pass::Bool
end

function Base.show(io::IO, r::ConceptualSlippageReport{T}) where {T}
    print(
        io,
        "ConceptualSlippageReport{",
        T,
        "}(all_pass=",
        r.all_pass,
        ", max_slippage=",
        r.max_slippage,
        ", global_sections=",
        r.global_sections,
        ", n_slipping=",
        length(r.slipping_pairs),
        ")"
    )
    return nothing
end

"""
    check_conceptual_slippage(P::ConceptionPresheaf; atol = nothing) -> ConceptualSlippageReport
    check_conceptual_slippage(P::ConceptionPresheaf, transform::AbstractMatrix{<:Real};
                              atol = nothing, action_names = nothing) -> ConceptualSlippageReport

Evaluate exact broken-naturality **conceptual slippage** defects across a
[`ConceptionPresheaf`](@ref) `P` (Newman & Peres-Neto, 2026, *Ecological Monographs*,
Fig. 3).

For every pair of conceptions ``(c_1, c_2)``, computes the worst-case optimality regret
incurred when selecting an optimal action under ``c_1`` and evaluating it under ``c_2``:

```math
\\Delta_{c_1 \\to c_2} =
\\max_{a^* \\in \\arg\\max_a U_{c_1}(a)}
\\left( \\max_a U_{c_2}(a) - U_{c_2}(a^*) \\right) \\ge 0.
```

The single-argument form audits `P` directly across `P.restrictions`. The two-argument form
first pulls back scores along a linear/stochastic action-transformation or coarsening matrix
`transform` of size `n_actions_src × n_actions_dst` (`scores_transformed = P.scores *
transform`, preserving exact `Rational{BigInt}` arithmetic when both `P.scores` and
`transform` are exact) and audits conceptual slippage in the transformed decision space.

Defaults `atol` to exact `0` for `Integer`/`Rational` scores and `1e-12` for floating-point
scores. Sets `all_pass = (max_slippage <= atol)` in keeping with all `check_*` law-checkers
in `CategoricalEcology.jl`.
"""
function check_conceptual_slippage(
        P::ConceptionPresheaf{T};
        atol::Union{Nothing, Real} = nothing
    )::ConceptualSlippageReport{T} where {T <: Real}
    opt_idxs, max_vals = _optimal_action_indices(P, atol)
    n_c, n_a = size(P.scores)
    opt_syms = Vector{Vector{Symbol}}(undef, n_c)
    for c in 1:n_c
        idxs = opt_idxs[c]
        syms = Vector{Symbol}(undef, length(idxs))
        for k in eachindex(idxs)
            syms[k] = P.actions[idxs[k]]
        end
        opt_syms[c] = syms
    end

    slip = Matrix{T}(undef, n_c, n_c)
    for j in 1:n_c
        mj = max_vals[j]
        for i in 1:n_c
            worst = zero(T)
            for a in opt_idxs[i]
                d = mj - P.scores[j, a]
                d > worst && (worst = d)
            end
            slip[i, j] = worst
        end
    end

    max_slip = zero(T)
    slipping = Tuple{Symbol, Symbol}[]
    for (src, dst) in P.restrictions
        d = slip[src, dst]
        d > max_slip && (max_slip = d)
        if _exceeds_tol(d, atol)
            push!(slipping, (P.conceptions[src], P.conceptions[dst]))
        end
    end

    gs = Symbol[]
    for a in 1:n_a
        unanimous = true
        for c in 1:n_c
            if !(a in opt_idxs[c])
                unanimous = false
                break
            end
        end
        unanimous && push!(gs, P.actions[a])
    end

    all_ok = _within_tol(max_slip, atol)
    return ConceptualSlippageReport{T}(
        copy(P.conceptions),
        copy(P.actions),
        copy(P.restrictions),
        opt_syms,
        gs,
        slip,
        max_slip,
        slipping,
        all_ok
    )
end

function check_conceptual_slippage(
        P::ConceptionPresheaf{T1},
        transform::AbstractMatrix{T2};
        atol::Union{Nothing, Real} = nothing,
        action_names::Union{Nothing, AbstractVector{Symbol}} = nothing
    ) where {T1 <: Real, T2 <: Real}
    n_src, n_dst = size(transform)
    n_src == length(P.actions) ||
        throw(
        ArgumentError(
            "transform row count ($n_src) must match length(P.actions) ($(length(P.actions)))"
        )
    )
    n_dst >= 1 ||
        throw(ArgumentError("transform must have at least one target action column"))

    new_actions = if action_names !== nothing
        length(action_names) == n_dst ||
            throw(
            ArgumentError(
                "action_names length ($(length(action_names))) must match transform column count ($n_dst)"
            )
        )
        Symbol[a for a in action_names]
    elseif n_dst == length(P.actions)
        copy(P.actions)
    else
        Symbol[Symbol("action_$j") for j in 1:n_dst]
    end

    n_c = length(P.conceptions)
    if (T1 <: Union{Integer, Rational}) && (T2 <: Union{Integer, Rational})
        S_T = Matrix{Rational{BigInt}}(undef, n_c, n_dst)
        for j in 1:n_dst, i in 1:n_c
            acc = zero(Rational{BigInt})
            for k in 1:n_src
                acc += Rational{BigInt}(P.scores[i, k]) * Rational{BigInt}(transform[k, j])
            end
            S_T[i, j] = acc
        end
        P_T = ConceptionPresheaf{Rational{BigInt}}(
            P.conceptions, new_actions, S_T;
            layers = P.layers, restrictions = P.restrictions, name = P.name
        )
        return check_conceptual_slippage(P_T; atol = atol)
    else
        T_mat = Matrix{Float64}(undef, n_src, n_dst)
        for j in 1:n_dst, i in 1:n_src
            v = Float64(transform[i, j])
            isfinite(v) ||
                throw(ArgumentError("transform[$i, $j] must be finite; got $v"))
            T_mat[i, j] = v
        end
        S_T = Matrix{Float64}(undef, n_c, n_dst)
        for j in 1:n_dst, i in 1:n_c
            acc = 0.0
            for k in 1:n_src
                acc += Float64(P.scores[i, k]) * T_mat[k, j]
            end
            S_T[i, j] = acc
        end
        P_T = ConceptionPresheaf{Float64}(
            P.conceptions, new_actions, S_T;
            layers = P.layers, restrictions = P.restrictions, name = P.name
        )
        return check_conceptual_slippage(P_T; atol = atol)
    end
end

"""
    commitment_presheaf_audit(ledger, P::ConceptionPresheaf;
                              atol = nothing, dimension_flags = nothing) -> NamedTuple

Audit a `ModelProvenance.CommitmentLedger` against a [`ConceptionPresheaf`](@ref) `P`,
linking Newman & Peres-Neto's (2026) Box 4 normative disclosure to formal broken-naturality
slippage diagnostics ([`check_conceptual_slippage`](@ref)).

Returns a `NamedTuple` containing `model_name`, `presheaf_name`, `slippage_report`,
`annotated_ledger` (a non-mutating copy of `ledger` annotated with consequentiality flags),
`ledger_summary`, `contestation_regime`, `global_sections`, `max_slippage`,
`slipping_pairs`, `n_consequential`, `n_normative_commitments`, `n_technical_commitments`,
and `all_pass`.

Requires `using ModelProvenance`.
"""
function commitment_presheaf_audit(
        ledger,
        P::ConceptionPresheaf;
        atol::Union{Nothing, Real} = nothing,
        dimension_flags = nothing
    )
    ext = _require_ext(
        :CategoricalEcologyModelProvenanceExt,
        :commitment_presheaf_audit, :ModelProvenance
    )
    return ext._commitment_presheaf_audit_impl(
        ledger, P; atol = atol, dimension_flags = dimension_flags
    )
end

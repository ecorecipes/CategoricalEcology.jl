module CategoricalEcologyBiodiversityMetricsExt

using CategoricalEcology
using CategoricalEcology: ConceptionPresheaf, LawvereCategory, PolymatroidFunctor
import BiodiversityMetrics as BM

function _as_polymatroid_impl(tree::BM.PhyloTree; name::Symbol = :faith_pd)
    # Collect all non-root edges indexed 1..m (each non-root node v represents edge parent[v] -> v)
    node_to_edge = Dict{Int, Int}()
    edge_names = Symbol[]
    weights = Float64[]
    for v in eachindex(tree.parent)
        if tree.parent[v] > 0
            push!(edge_names, Symbol(:edge_, tree.parent[v], :_, v))
            push!(weights, tree.edge_length[v])
            node_to_edge[v] = length(weights)
        end
    end
    support = Vector{Vector{Int}}(undef, length(tree.tips))
    for (ti, tip_node) in enumerate(tree.tip_indices)
        anc = Int[]
        cur = tip_node
        while cur > 0 && tree.parent[cur] > 0
            push!(anc, node_to_edge[cur])
            cur = tree.parent[cur]
        end
        sort!(anc)
        support[ti] = anc
    end
    return PolymatroidFunctor(tree.tips, edge_names, weights, support; name = name)
end

_handles_lawvere(x) = x isa BM.PhyloTree || x isa BM.DissimilarityMatrix

function _as_lawvere_impl(tree::BM.PhyloTree; name::Symbol = :phylo_cophenetic)
    D = BM.cophenetic_matrix(tree)
    return LawvereCategory(D.labels, D.values; name = name)
end

function _as_lawvere_impl(dm::BM.DissimilarityMatrix; name::Symbol = dm.metric)
    return LawvereCategory(dm.labels, dm.values; name = name)
end

function _hill_conception_name(q::Float64)::Symbol
    if q == 0.0
        return :taxonomic_richness
    elseif abs(q - 1.0) < 1.0e-10
        return :taxonomic_shannon
    elseif q == 2.0
        return :taxonomic_simpson
    else
        q_str = replace(string(q), "." => "_")
        return Symbol("taxonomic_hill_q_", q_str)
    end
end

function _unique_conception_sym(seen::Set{Symbol}, base::Symbol)::Symbol
    if !(base in seen)
        push!(seen, base)
        return base
    end
    k = 2
    cand = Symbol(base, :_, k)
    while cand in seen
        k += 1
        cand = Symbol(base, :_, k)
    end
    push!(seen, cand)
    return cand
end

function _conception_presheaf_impl(
        dash::BM.BiodiversityDashboard;
        include_dark::Bool = true,
        include_functional::Bool = true,
        include_phylogenetic::Bool = true,
        restrictions = nothing,
        name::Symbol = :biodiversity_conceptions
    )::ConceptionPresheaf{Float64}
    n_sites = length(dash.site_names)
    n_sites >= 1 || throw(ArgumentError("BiodiversityDashboard has no sites"))
    cnames = Symbol[]
    clayers = Symbol[]
    rows = Vector{Float64}[]
    seen = Set{Symbol}()

    tax_indices = Int[]
    tax_qs = Float64[]
    for (j, q) in enumerate(dash.q_orders)
        nm = _unique_conception_sym(seen, _hill_conception_name(Float64(q)))
        push!(cnames, nm)
        push!(clayers, :representational)
        push!(rows, Float64[dash.site_hill[s, j] for s in 1:n_sites])
        push!(tax_indices, length(cnames))
        push!(tax_qs, Float64(q))
    end

    facet_indices = Int[]
    if include_functional && dash.functional !== nothing
        if all(isfinite, dash.functional.fdis)
            push!(cnames, _unique_conception_sym(seen, :functional_fdis))
            push!(clayers, :substantive)
            push!(rows, Float64[dash.functional.fdis[s] for s in 1:n_sites])
            push!(facet_indices, length(cnames))
        end
        if all(isfinite, dash.functional.rao_q)
            push!(cnames, _unique_conception_sym(seen, :functional_rao_q))
            push!(clayers, :substantive)
            push!(rows, Float64[dash.functional.rao_q[s] for s in 1:n_sites])
            push!(facet_indices, length(cnames))
        end
    end

    if include_phylogenetic && dash.phylogenetic_pd !== nothing &&
            all(isfinite, dash.phylogenetic_pd)
        push!(cnames, _unique_conception_sym(seen, :phylogenetic_pd))
        push!(clayers, :substantive)
        push!(rows, Float64[dash.phylogenetic_pd[s] for s in 1:n_sites])
        push!(facet_indices, length(cnames))
    end

    if include_dark && dash.dark_diversity !== nothing
        dd = dash.dark_diversity
        dark_incl = Float64[
            Float64(dd.observed_richness[s]) + Float64(dd.dark_richness[s])
                for s in 1:n_sites
        ]
        if all(isfinite, dark_incl)
            push!(cnames, _unique_conception_sym(seen, :dark_inclusive_richness))
            push!(clayers, :substantive)
            push!(rows, dark_incl)
            push!(facet_indices, length(cnames))
        end
    end

    n_c = length(cnames)
    scores = Matrix{Float64}(undef, n_c, n_sites)
    for i in 1:n_c, s in 1:n_sites
        scores[i, s] = rows[i][s]
    end

    r_arg = if restrictions === :all
        nothing
    elseif restrictions === nothing
        edges = Tuple{Int, Int}[]
        perm = sortperm(tax_qs)
        for k in 1:(length(perm) - 1)
            push!(edges, (tax_indices[perm[k]], tax_indices[perm[k + 1]]))
        end
        if !isempty(perm)
            anchor = tax_indices[perm[1]]
            for fi in facet_indices
                push!(edges, (anchor, fi))
            end
        end
        edges
    else
        restrictions
    end

    return ConceptionPresheaf{Float64}(
        cnames, copy(dash.site_names), scores;
        layers = clayers, restrictions = r_arg, name = name
    )
end

function _conception_presheaf_impl(
        profiles::AbstractVector{BM.SpeciesContributionProfile};
        actions::Union{Nothing, AbstractVector{Symbol}} = nothing,
        layers::Union{Nothing, AbstractVector{Symbol}} = nothing,
        restrictions = nothing,
        name::Symbol = :contribution_profiles
    )::ConceptionPresheaf{Float64}
    n_p = length(profiles)
    n_p >= 1 || throw(ArgumentError("profiles vector must be non-empty"))

    sp_set = Set{Int}()
    for prof in profiles
        for sp in prof.species_indices
            push!(sp_set, sp)
        end
    end
    isempty(sp_set) &&
        throw(ArgumentError("profiles contain no present species"))
    sp_ids = sort!(collect(sp_set))
    sp_pos = Dict{Int, Int}()
    for (j, sp) in enumerate(sp_ids)
        sp_pos[sp] = j
    end

    n_sp = length(sp_ids)
    action_syms = if actions === nothing
        Symbol[Symbol("sp_$sp") for sp in sp_ids]
    else
        length(actions) == n_sp ||
            throw(
            ArgumentError(
                "actions length ($(length(actions))) must match number of present species ($n_sp)"
            )
        )
        Symbol[a for a in actions]
    end

    cnames = Vector{Symbol}(undef, n_p)
    seen = Set{Symbol}()
    scores = zeros(Float64, n_p, n_sp)
    qs = Vector{Float64}(undef, n_p)
    for (i, prof) in enumerate(profiles)
        base = prof.metric === :hill ?
            Symbol("hill_q_", replace(string(prof.q), "." => "_")) : prof.metric
        cnames[i] = _unique_conception_sym(seen, base)
        qs[i] = prof.q
        for k in eachindex(prof.species_indices)
            j = sp_pos[prof.species_indices[k]]
            scores[i, j] = prof.contributions[k]
        end
    end

    clayers = layers === nothing ? fill(:representational, n_p) : Symbol[l for l in layers]
    r_arg = if restrictions === :all
        nothing
    elseif restrictions === nothing
        perm = sortperm(qs)
        Tuple{Int, Int}[(perm[k], perm[k + 1]) for k in 1:(n_p - 1)]
    else
        restrictions
    end

    return ConceptionPresheaf{Float64}(
        cnames, action_syms, scores;
        layers = clayers, restrictions = r_arg, name = name
    )
end

function _conception_presheaf_impl(x; kwargs...)
    throw(
        ArgumentError(
            "conception_presheaf does not support objects of type $(typeof(x)); expected BiodiversityMetrics.BiodiversityDashboard or AbstractVector{BiodiversityMetrics.SpeciesContributionProfile}"
        )
    )
end

end # module CategoricalEcologyBiodiversityMetricsExt

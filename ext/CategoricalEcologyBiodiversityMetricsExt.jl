module CategoricalEcologyBiodiversityMetricsExt

using CategoricalEcology
using CategoricalEcology: PolymatroidFunctor, LawvereCategory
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

end # module CategoricalEcologyBiodiversityMetricsExt

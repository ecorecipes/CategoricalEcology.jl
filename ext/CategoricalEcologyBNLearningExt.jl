module CategoricalEcologyBNLearningExt

using CategoricalEcology
using CategoricalEcology: LawvereCategory, tropical_closure
import BayesianNetworkLearning as BNL

_handles_lawvere(x) = x isa BNL.BNGraph

function _as_lawvere_impl(g::BNL.BNGraph; name::Symbol = :causal_dag_paths)
    nodes = copy(g.names)
    n = length(nodes)
    idx = Dict(v => i for (i, v) in enumerate(nodes))
    D = fill(Inf, n, n)
    for i in 1:n
        D[i, i] = 0.0
    end
    for (u, v) in BNL.edges_list(g)
        D[idx[u], idx[v]] = 1.0
    end
    return tropical_closure(LawvereCategory(nodes, D; name = name))
end

end # module CategoricalEcologyBNLearningExt

module CategoricalEcologyBipartiteNetworksExt

using CategoricalEcology
using CategoricalEcology: OpenBipartiteCospan, OpenStockFlowCospan,
                          open_bipartite_cospan, open_stock_flow_cospan
import BipartiteEcologicalNetworks as BEN

function _disjoint_bipartite_symbols(net::BEN.AbstractBipartiteNetwork)
    rs = Symbol[Symbol(s) for s in net.row_species]
    rset = Set(rs)
    cs = Symbol[]
    for s in net.col_species
        sym = Symbol(s)
        if sym in rset
            sym = Symbol(net.col_guild, :_, sym)
        end
        push!(cs, sym)
    end
    return rs, cs
end

function _open_bipartite_cospan_impl(net::BEN.BipartiteNetwork;
                                     name::Symbol=:bipartite_network,
                                     left::Union{Nothing,AbstractVector{Symbol}}=nothing,
                                     right::Union{Nothing,AbstractVector{Symbol}}=nothing)
    rs, cs = _disjoint_bipartite_symbols(net)
    W = BEN.weight_matrix(net)
    lp = left === nothing ? rs : collect(Symbol, left)
    rp = right === nothing ? cs : collect(Symbol, right)
    return open_bipartite_cospan(name, W, rs, cs;
                                 left=lp, right=rp,
                                 row_guild=net.row_guild, col_guild=net.col_guild,
                                 raw=net)
end

function _open_bipartite_cospan_impl(net::BEN.WeightedBipartiteNetwork;
                                     name::Symbol=:weighted_bipartite_network,
                                     left::Union{Nothing,AbstractVector{Symbol}}=nothing,
                                     right::Union{Nothing,AbstractVector{Symbol}}=nothing)
    rs, cs = _disjoint_bipartite_symbols(net)
    W = BEN.weight_matrix(net)
    lp = left === nothing ? rs : collect(Symbol, left)
    rp = right === nothing ? cs : collect(Symbol, right)
    return open_bipartite_cospan(name, W, rs, cs;
                                 left=lp, right=rp,
                                 row_guild=net.row_guild, col_guild=net.col_guild,
                                 raw=net)
end

function _handles_stock_flow(x)
    return x isa BEN.MultilayerEcologicalNetwork || x isa BEN.AbstractBipartiteNetwork
end

function _open_stock_flow_cospan_impl(net::BEN.AbstractBipartiteNetwork;
                                      name::Symbol=:bipartite_stock_flow,
                                      left::AbstractVector{Symbol}=Symbol[],
                                      right::AbstractVector{Symbol}=Symbol[])
    rs, cs = _disjoint_bipartite_symbols(net)
    W = BEN.weight_matrix(net)
    stocks = vcat(rs, cs)
    flows = Tuple{Symbol,Symbol,Symbol,Float64}[]
    for i in axes(W, 1), j in axes(W, 2)
        if W[i, j] > 0.0
            push!(flows, (Symbol(rs[i], :_to_, cs[j]), rs[i], cs[j], W[i, j]))
        end
    end
    lp = isempty(left) ? rs : collect(Symbol, left)
    rp = isempty(right) ? cs : collect(Symbol, right)
    return open_stock_flow_cospan(name, stocks, flows; left=lp, right=rp, raw=net)
end

function _open_stock_flow_cospan_impl(net::BEN.MultilayerEcologicalNetwork;
                                      name::Symbol=:multilayer_stock_flow,
                                      left::AbstractVector{Symbol}=Symbol[],
                                      right::AbstractVector{Symbol}=Symbol[])
    stocks = Symbol[Symbol(s) for s in net.species]
    S = length(stocks)
    flows = Tuple{Symbol,Symbol,Symbol,Float64}[]
    has_in = falses(S)
    has_out = falses(S)
    for lyr in net.layers
        M = lyr.matrix
        for i in 1:S, j in 1:S
            if M[i, j] > 0.0
                # Entry (i, j) is effect of species j on species i (flow j -> i)
                push!(flows,
                      (Symbol(lyr.name, :_, stocks[j], :_to_, stocks[i]),
                       stocks[j], stocks[i], M[i, j]))
                if i != j
                    has_out[j] = true
                    has_in[i] = true
                end
            end
        end
    end
    default_left = Symbol[stocks[i] for i in 1:S if !has_in[i]]
    isempty(default_left) && (default_left = Symbol[stocks[1]])
    default_right = Symbol[stocks[i] for i in 1:S if !has_out[i]]
    isempty(default_right) && (default_right = Symbol[stocks[end]])
    lp = isempty(left) ? default_left : collect(Symbol, left)
    rp = isempty(right) ? default_right : collect(Symbol, right)
    return open_stock_flow_cospan(name, stocks, flows; left=lp, right=rp, raw=net)
end

function _mutualistic_feasibility_cone_impl(params::BEN.MutualisticODEParams;
                                            u_ref=nothing,
                                            n_samples::Integer=4000,
                                            kwargs...)
    dom = BEN.mutualistic_feasibility_domain(params; u_ref=u_ref, n_samples=n_samples,
                                             kwargs...)
    return (Omega=dom.Omega, omega=dom.omega, log_Omega=dom.log_Omega,
            centroid=dom.centroid, angle_to_centroid=dom.angle_to_centroid,
            is_feasible_linear=dom.is_feasible_linear,
            is_dynamically_stable=dom.is_dynamically_stable,
            effective_matrix=dom.effective_matrix,
            spanning_vectors=-dom.effective_matrix)
end

function _mutualistic_feasibility_cone_impl(model::BEN.MutualisticModel; kwargs...)
    return _mutualistic_feasibility_cone_impl(model.params; kwargs...)
end

function _mutualistic_feasibility_cone_impl(net::BEN.AbstractBipartiteNetwork;
                                            u_ref=nothing,
                                            n_samples::Integer=4000,
                                            kwargs...)
    params = BEN.MutualisticODEParams(net)
    return _mutualistic_feasibility_cone_impl(params; u_ref=u_ref, n_samples=n_samples,
                                              kwargs...)
end

"""
    export_bipartite_modularity_certificate(dest, net::AbstractBipartiteNetwork,
                                            row_modules, col_modules;
                                            denominator_limit=10_000)
    export_bipartite_modularity_certificate(dest, net::AbstractBipartiteNetwork;
                                            method=:dirtlpawb, denominator_limit=10_000)

Export an exact rational `"bipartite-modularity-null/1"` certificate directly from a
`BipartiteEcologicalNetworks.BipartiteNetwork` or `WeightedBipartiteNetwork` (detecting
modules via `detect_bipartite_modules` when module assignments are omitted).
"""
function CategoricalEcology.export_bipartite_modularity_certificate(dest,
                                                                    net::BEN.AbstractBipartiteNetwork,
                                                                    row_modules::AbstractVector{<:Integer},
                                                                    col_modules::AbstractVector{<:Integer};
                                                                    denominator_limit::Integer=10_000)
    W = BEN.weight_matrix(net)
    R, C = size(W)
    tol = 1.0 / Float64(denominator_limit)
    M = Rational{BigInt}[rationalize(BigInt, W[i, j]; tol=tol) for i in 1:R, j in 1:C]
    return CategoricalEcology.export_bipartite_modularity_certificate(dest, M,
                                                                      row_modules,
                                                                      col_modules)
end

function CategoricalEcology.export_bipartite_modularity_certificate(dest,
                                                                    net::BEN.AbstractBipartiteNetwork;
                                                                    method::Symbol=:dirtlpawb,
                                                                    denominator_limit::Integer=10_000)
    res = BEN.detect_bipartite_modules(net; method=method)
    return CategoricalEcology.export_bipartite_modularity_certificate(dest, net,
                                                                      res.row_modules,
                                                                      res.col_modules;
                                                                      denominator_limit=denominator_limit)
end

end # module CategoricalEcologyBipartiteNetworksExt

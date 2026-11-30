module CategoricalEcologyLandscapeConnectivityExt

using CategoricalEcology
using CategoricalEcology: OpenResistorCospan, LawvereCategory,
                          open_resistor_cospan, tropical_closure
import LandscapeConnectivity as LC

function _resolve_port_nodes(net::LC.OpenResistanceNetwork, spec)
    if spec === nothing
        return Symbol[]
    elseif spec isa Symbol
        haskey(net.terminals, spec) ||
            throw(ArgumentError("terminal port :$spec not found in OpenResistanceNetwork :$(net.name)"))
        return Symbol[net.node_names[i] for i in net.terminals[spec]]
    else
        out = Symbol[]
        for item in spec
            if item isa Symbol && haskey(net.terminals, item)
                append!(out, Symbol[net.node_names[i] for i in net.terminals[item]])
            elseif item isa Integer
                push!(out, net.node_names[Int(item)])
            else
                push!(out, Symbol(item))
            end
        end
        return out
    end
end

function _open_resistor_cospan_impl(net::LC.OpenResistanceNetwork;
                                    left=nothing, right=nothing)
    l_ports = if left === nothing
        haskey(net.terminals, :west) ? _resolve_port_nodes(net, :west) :
        (haskey(net.terminals, :left) ? _resolve_port_nodes(net, :left) : Symbol[])
    else
        _resolve_port_nodes(net, left)
    end
    r_ports = if right === nothing
        haskey(net.terminals, :east) ? _resolve_port_nodes(net, :east) :
        (haskey(net.terminals, :right) ? _resolve_port_nodes(net, :right) : Symbol[])
    else
        _resolve_port_nodes(net, right)
    end
    return open_resistor_cospan(net.name, net.conductance, net.node_names;
                                left=l_ports, right=r_ports, raw=net)
end

function _open_resistor_cospan_impl(surf::LC.ResistanceSurface;
                                    name::Symbol=:resistance_surface,
                                    ports=(:west, :east),
                                    directions::Int=8,
                                    combine::Symbol=:harmonic,
                                    left=:west,
                                    right=:east)
    net = LC.open_network_from_surface(surf; name=name, ports=ports,
                                       directions=directions, combine=combine)
    return _open_resistor_cospan_impl(net; left=left, right=right)
end

function _handles_lawvere(x)
    return x isa LC.OpenResistanceNetwork || x isa LC.ResistanceSurface ||
           x isa LC.HabitatNetwork || x isa LC.RiverNetwork
end

function _as_lawvere_impl(net::LC.OpenResistanceNetwork; name::Symbol=net.name)
    n = length(net.node_names)
    R = LC.pairwise_resistance_matrix(net.conductance, collect(1:n))
    return LawvereCategory(net.node_names, R; name=name)
end

function _as_lawvere_impl(surf::LC.ResistanceSurface;
                          nodes=nothing,
                          mode::Symbol=:least_cost,
                          directions::Int=8,
                          combine::Symbol=:harmonic,
                          name::Symbol=:resistance_lawvere)
    nc = LC.n_cells(surf)
    sel = nodes === nothing ? collect(1:nc) : collect(nodes)
    labels = Symbol[Symbol(:cell_, k) for k in eachindex(sel)]
    D = if mode === :least_cost
        LC.pairwise_least_cost_matrix(surf, sel; directions=directions)
    elseif mode === :resistance
        W = LC.conductance_graph(surf; directions=directions, combine=combine)
        idx = Int[u isa Integer ? Int(u) : LC.cell_index(surf, u[1], u[2]) for u in sel]
        LC.pairwise_resistance_matrix(W, idx)
    else
        throw(ArgumentError("mode must be :least_cost or :resistance, got :$mode"))
    end
    return LawvereCategory(labels, D; name=name)
end

function _as_lawvere_impl(hn::LC.HabitatNetwork; name::Symbol=:habitat_tropical)
    Pstar = LC.max_product_probabilities(hn)
    n = length(hn.patch_names)
    D = Matrix{Float64}(undef, n, n)
    for i in 1:n, j in 1:n
        if i == j
            D[i, j] = 0.0
        else
            p = Pstar[i, j]
            D[i, j] = p > 0.0 ? max(0.0, -log(p)) : Inf
        end
    end
    return LawvereCategory(hn.patch_names, D; name=name)
end

function _as_lawvere_impl(rn::LC.RiverNetwork; name::Symbol=:river_passability)
    n = length(rn.reach_names)
    D = fill(Inf, n, n)
    for i in 1:n
        D[i, i] = 0.0
    end
    for (k, (u, d)) in enumerate(rn.edges)
        pd = rn.passability_down[k]
        pu = rn.passability_up[k]
        D[u, d] = pd > 0.0 ? min(D[u, d], max(0.0, -log(pd))) : D[u, d]
        D[d, u] = pu > 0.0 ? min(D[d, u], max(0.0, -log(pu))) : D[d, u]
    end
    return tropical_closure(LawvereCategory(rn.reach_names, D; name=name))
end

end # module CategoricalEcologyLandscapeConnectivityExt

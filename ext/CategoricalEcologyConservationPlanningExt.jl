module CategoricalEcologyConservationPlanningExt

using CategoricalEcology
using CategoricalEcology: OpenReserveCospan, CospanInterfaceError,
                          open_reserve_cospan, pareto_minkowski_sum
using SparseArrays: findnz
import ConservationPlanning as CP

function _extract_frontier(frontier)
    if frontier isa CP.BudgetFrontier
        return Tuple{Float64,Float64}[(frontier.costs[i], frontier.objective_values[i])
                                      for i in eachindex(frontier.costs)]
    end
    return Tuple{Float64,Float64}[(Float64(c), Float64(v)) for (c, v) in frontier]
end

function _region_graph_edges(reg::CP.OpenConservationRegion)
    p = reg.problem
    unames = p.unit_names
    edges = Tuple{Symbol,Symbol,Float64}[]
    if p.boundary_matrix !== nothing
        rs, cs, vs = findnz(p.boundary_matrix)
        for k in eachindex(vs)
            if rs[k] < cs[k] && vs[k] > 0.0
                push!(edges, (unames[rs[k]], unames[cs[k]], Float64(vs[k])))
            end
        end
    end
    return unames, edges
end

function _open_reserve_cospan_impl(reg::CP.OpenConservationRegion;
                                   left_port::Union{Nothing,Symbol}=nothing,
                                   right_port::Union{Nothing,Symbol}=nothing,
                                   frontier=Tuple{Float64,Float64}[])
    unames, edges = _region_graph_edges(reg)
    l_key = if left_port !== nothing
        left_port
    elseif haskey(reg.ports, :west)
        :west
    elseif haskey(reg.ports, :left)
        :left
    else
        nothing
    end
    r_key = if right_port !== nothing
        right_port
    elseif haskey(reg.ports, :east)
        :east
    elseif haskey(reg.ports, :right)
        :right
    else
        nothing
    end
    l_ports = l_key === nothing ? Symbol[] : Symbol[unames[i] for i in reg.ports[l_key]]
    r_ports = r_key === nothing ? Symbol[] : Symbol[unames[i] for i in reg.ports[r_key]]
    return open_reserve_cospan(reg.name, unames, edges;
                               left=l_ports, right=r_ports,
                               frontier=_extract_frontier(frontier),
                               region=reg)
end

function _compose_reserve_impl(a::OpenReserveCospan, b::OpenReserveCospan;
                               edge_length::Real=1.0)
    ra = a.region::CP.OpenConservationRegion
    rb = b.region::CP.OpenConservationRegion
    length(a.right_ports) == length(b.left_ports) ||
        throw(CospanInterfaceError(:compose,
                                   "|codom(a)|=$(length(a.right_ports)) != |dom(b)|=$(length(b.left_ports))"))
    shared = Tuple{Symbol,Symbol,Float64}[(a.right_ports[k], b.left_ports[k],
                                           Float64(edge_length))
                                          for k in eachindex(a.right_ports)]
    glued = CP.glue_regions(ra, rb, shared; name=Symbol(a.name, :_, b.name))
    fr = isempty(a.frontier) || isempty(b.frontier) ?
         vcat(a.frontier, b.frontier) : pareto_minkowski_sum(a.frontier, b.frontier)
    unames, edges = _region_graph_edges(glued)
    return open_reserve_cospan(glued.name, unames, edges;
                               left=a.left_ports, right=b.right_ports,
                               frontier=fr, region=glued)
end

function _otimes_reserve_impl(a::OpenReserveCospan, b::OpenReserveCospan)
    ra = a.region::CP.OpenConservationRegion
    rb = b.region::CP.OpenConservationRegion
    glued = CP.glue_regions(ra, rb, Tuple{Int,Int,Float64}[];
                            name=Symbol(a.name, :_x_, b.name))
    fr = isempty(a.frontier) || isempty(b.frontier) ?
         vcat(a.frontier, b.frontier) : pareto_minkowski_sum(a.frontier, b.frontier)
    unames, edges = _region_graph_edges(glued)
    return open_reserve_cospan(glued.name, unames, edges;
                               left=vcat(a.left_ports, b.left_ports),
                               right=vcat(a.right_ports, b.right_ports),
                               frontier=fr, region=glued)
end

end # module CategoricalEcologyConservationPlanningExt

module CategoricalEcologyCDAExt

using CategoricalEcology
using CategoricalEcology: OpenReserveCospan
import CategoricalDecisionAnalysis as CDA

function _pareto_frontier_value_impl(c::OpenReserveCospan;
                                     objectives::AbstractVector{Symbol}=[:neg_cost, :value])
    isempty(c.frontier) &&
        throw(ArgumentError("OpenReserveCospan :$(c.name) has an empty frontier"))
    pts = [Float64[-cost, val] for (cost, val) in c.frontier]
    labels = [Symbol(c.name, :_pt_, i) for i in eachindex(pts)]
    return CDA.pareto_frontier(pts; labels=labels, objectives=collect(Symbol, objectives))
end

function _pareto_frontier_value_impl(bf;
                                     objectives::AbstractVector{Symbol}=[:neg_cost, :value])
    hasproperty(bf, :costs) && hasproperty(bf, :objective_values) ||
        throw(ArgumentError("expected OpenReserveCospan or BudgetFrontier with .costs and .objective_values"))
    pts = [Float64[-bf.costs[i], bf.objective_values[i]] for i in eachindex(bf.costs)]
    labels = [Symbol(:budget_, i) for i in eachindex(pts)]
    return CDA.pareto_frontier(pts; labels=labels, objectives=collect(Symbol, objectives))
end

end # module CategoricalEcologyCDAExt

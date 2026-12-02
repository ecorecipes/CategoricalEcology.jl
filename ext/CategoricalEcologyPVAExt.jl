module CategoricalEcologyPVAExt

using CategoricalEcology
using CategoricalEcology: OpenStockFlowCospan, open_stock_flow_cospan
import PopulationViability as PVA

_handles_stock_flow(x) = x isa PVA.StochasticPVAModel

function _open_stock_flow_cospan_impl(
        m::PVA.StochasticPVAModel;
        name::Symbol = :stage_pva_lifecycle,
        left::AbstractVector{Symbol} = Symbol[],
        right::AbstractVector{Symbol} = Symbol[]
    )
    stages = copy(m.stage_names)
    S = length(stages)
    flows = Tuple{Symbol, Symbol, Symbol, Float64}[]
    for j in 1:S, i in 1:S
        u = m.U[i, j]
        if u > 0.0
            push!(
                flows,
                (
                    Symbol(:surv_, stages[j], :_to_, stages[i]),
                    stages[j], stages[i], u,
                )
            )
        end
        f = m.F[i, j]
        if f > 0.0
            push!(
                flows,
                (
                    Symbol(:fec_, stages[j], :_to_, stages[i]),
                    stages[j], stages[i], f,
                )
            )
        end
    end
    l_ports = isempty(left) ? Symbol[stages[1]] : collect(Symbol, left)
    r_ports = isempty(right) ? Symbol[stages[end]] : collect(Symbol, right)
    return open_stock_flow_cospan(
        name, stages, flows;
        left = l_ports, right = r_ports, raw = m
    )
end

end # module CategoricalEcologyPVAExt

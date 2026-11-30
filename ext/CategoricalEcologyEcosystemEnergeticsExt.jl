module CategoricalEcologyEcosystemEnergeticsExt

using CategoricalEcology
using CategoricalEcology: OpenStockFlowCospan, StockFlowNet, open_stock_flow_cospan
using ACSets: add_part!
using LinearAlgebra: I, eigvals, inv
import EcosystemEnergetics as EE

function _handles_stock_flow(x)
    return x isa EE.NPZDModel || x isa EE.FlowNetwork || x isa EE.EcopathBalance
end

function _open_stock_flow_cospan_impl(m::EE.NPZDModel;
                                      name::Symbol=:npzd,
                                      left::AbstractVector{Symbol}=[:N],
                                      right::AbstractVector{Symbol}=[:D])
    stocks = [:N, :P, :Z, :D]
    S = EE.npzd_stoichiometry_matrix(m)
    sf = StockFlowNet{Symbol,Float64}()
    for s in stocks
        add_part!(sf, :Stock; sname=s)
    end
    # 6 internal NPZD transitions matching npzd_stoichiometry_matrix columns:
    # uptake (N->P), grazing (P->Z), phyto_mort (P->D), zoo_excr (Z->N), zoo_mort (Z->D), remin (D->N)
    arcs = ((:uptake, 1, 2, m.v_max),
            (:grazing, 2, 3, m.g_max),
            (:phyto_mortality, 2, 4, m.m_p),
            (:zoo_excretion, 3, 1, m.e_z),
            (:zoo_mortality, 3, 4, m.m_z),
            (:remineralisation, 4, 1, m.remin))
    for (fnm, u, v, r) in arcs
        add_part!(sf, :Flow; fsrc=u, ftgt=v, fname=fnm, rate=Float64(r))
    end
    return OpenStockFlowCospan(name, sf, stocks, S,
                               collect(Symbol, left), collect(Symbol, right), m)
end

function _open_stock_flow_cospan_impl(fn::EE.FlowNetwork;
                                      name::Symbol=:flow_network,
                                      left::AbstractVector{Symbol}=Symbol[],
                                      right::AbstractVector{Symbol}=Symbol[])
    n = length(fn.names)
    flows = Tuple{Symbol,Symbol,Symbol,Float64}[]
    for i in 1:n, j in 1:n
        f = fn.flows[i, j]
        if f > 0.0
            push!(flows,
                  (Symbol(fn.names[i], :_to_, fn.names[j]),
                   fn.names[i], fn.names[j], f))
        end
    end
    l_ports = isempty(left) ? Symbol[fn.names[i] for i in 1:n if fn.inputs[i] > 0.0] :
              collect(Symbol, left)
    r_ports = isempty(right) ? Symbol[fn.names[i] for i in 1:n if fn.exports[i] > 0.0] :
              collect(Symbol, right)
    return open_stock_flow_cospan(name, fn.names, flows;
                                  left=l_ports, right=r_ports, raw=fn)
end

function _open_stock_flow_cospan_impl(bal::EE.EcopathBalance; kwargs...)
    return _open_stock_flow_cospan_impl(EE.FlowNetwork(bal); kwargs...)
end

function _leontief_morphism_impl(fn::EE.FlowNetwork; atol::Real=1e-10)
    n = length(fn.names)
    # Column-normalized direct output-to-input technical coefficient matrix G[i, j] = F[i, j] / T_j
    # where T_j = inputs[j] + sum_i F[i, j] is compartment j's total inflow throughput.
    G = zeros(Float64, n, n)
    for j in 1:n
        T_j = fn.inputs[j] + sum(view(fn.flows, :, j))
        if T_j > 0.0
            for i in 1:n
                G[i, j] = fn.flows[i, j] / T_j
            end
        end
    end
    col_sums = vec(sum(G; dims=1))
    is_sub = all(v -> -atol <= v <= 1.0 + atol, col_sums) && all(>=(-atol), G)
    rho = maximum(abs, eigvals(G))
    L = rho < 1.0 - atol ? inv(Matrix{Float64}(I, n, n) - G) : fill(NaN, n, n)
    return (G=G, leontief=L, spectral_radius=Float64(rho), is_substochastic=is_sub)
end

function _leontief_morphism_impl(bal::EE.EcopathBalance; kwargs...)
    return _leontief_morphism_impl(EE.FlowNetwork(bal); kwargs...)
end

end # module CategoricalEcologyEcosystemEnergeticsExt

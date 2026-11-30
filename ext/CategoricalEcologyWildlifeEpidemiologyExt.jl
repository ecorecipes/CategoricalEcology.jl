module CategoricalEcologyWildlifeEpidemiologyExt

using CategoricalEcology
using CategoricalEcology: OpenStockFlowCospan, open_stock_flow_cospan
import WildlifeEpidemiology as WE

_handles_stock_flow(x) = x isa WE.MultiHostEnvModel

function _open_stock_flow_cospan_impl(m::WE.MultiHostEnvModel;
                                      name::Symbol=:multihost_epidemic,
                                      left::AbstractVector{Symbol}=Symbol[],
                                      right::AbstractVector{Symbol}=Symbol[])
    sp = m.species_names
    stocks = Symbol[]
    flows = Tuple{Symbol,Symbol,Symbol,Float64}[]
    for (i, s) in enumerate(sp)
        S_nm = Symbol(:S_, s)
        I_nm = Symbol(:I_, s)
        R_nm = Symbol(:R_, s)
        push!(stocks, S_nm, I_nm, R_nm)
        if m.compartment_type === :SEIR
            E_nm = Symbol(:E_, s)
            push!(stocks, E_nm)
            push!(flows, (Symbol(:infect_, s), S_nm, E_nm, maximum(view(m.beta, i, :))))
            push!(flows, (Symbol(:progress_, s), E_nm, I_nm, m.sigma[i]))
        else
            push!(flows, (Symbol(:infect_, s), S_nm, I_nm, maximum(view(m.beta, i, :))))
        end
        push!(flows, (Symbol(:recover_, s), I_nm, R_nm, m.gamma[i]))
        if m.compartment_type === :SIRS && m.omega[i] > 0.0
            push!(flows, (Symbol(:wane_, s), R_nm, S_nm, m.omega[i]))
        end
    end
    if m.has_environment
        push!(stocks, :W_env)
        for (i, s) in enumerate(sp)
            if m.shedding[i] > 0.0
                push!(flows, (Symbol(:shed_, s), Symbol(:I_, s), :W_env, m.shedding[i]))
            end
        end
    end
    l_ports = isempty(left) ? Symbol[Symbol(:S_, sp[1])] : collect(Symbol, left)
    r_ports = isempty(right) ?
              (m.has_environment ? Symbol[:W_env] : Symbol[Symbol(:R_, sp[end])]) :
              collect(Symbol, right)
    return open_stock_flow_cospan(name, stocks, flows;
                                  left=l_ports, right=r_ports, raw=m)
end

end # module CategoricalEcologyWildlifeEpidemiologyExt

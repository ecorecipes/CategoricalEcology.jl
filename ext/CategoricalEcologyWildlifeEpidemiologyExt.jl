module CategoricalEcologyWildlifeEpidemiologyExt

using CategoricalEcology
using CategoricalEcology: OpenStockFlowCospan, open_stock_flow_cospan
import WildlifeEpidemiology as WE

_handles_stock_flow(x) = x isa WE.MultiHostEnvModel

function _open_stock_flow_cospan_impl(
        m::WE.MultiHostEnvModel;
        name::Symbol = :multihost_epidemic,
        left::AbstractVector{Symbol} = Symbol[],
        right::AbstractVector{Symbol} = Symbol[]
    )
    sp = m.species_names
    is_seir = m.compartment_type === :SEIR
    is_sirs = m.compartment_type === :SIRS
    stocks = Symbol[]
    flows = Tuple{Symbol, Symbol, Symbol, Float64}[]

    for s in sp
        push!(stocks, Symbol(:S_, s))
        is_seir && push!(stocks, Symbol(:E_, s))
        push!(stocks, Symbol(:I_, s), Symbol(:R_, s))
    end
    m.has_environment && push!(stocks, :W_env)

    # Check if any open boundary flows (recruitment, mortality, culling, shedding, env decay) exist
    shed_scale = 1.0 - m.biosecurity_reduction
    needs_external = any(>(0.0), m.recruitment) ||
        any(>(0.0), m.mu) ||
        any(>(0.0), m.alpha) ||
        any(>(0.0), m.culling_rate) ||
        any(>(0.0), m.selective_culling_rate) ||
        (m.has_environment && (m.env_decay > 0.0 || any(r -> shed_scale * r > 0.0, m.shedding)))
    needs_external && push!(stocks, :External)

    for (i, s) in enumerate(sp)
        S_nm = Symbol(:S_, s)
        E_nm = Symbol(:E_, s)
        I_nm = Symbol(:I_, s)
        R_nm = Symbol(:R_, s)
        inf_tgt = is_seir ? E_nm : I_nm

        # Full direct transmission matrix beta[i, j] (no lossy row-max collapse)
        for (j, sj) in enumerate(sp)
            bij = m.beta[i, j]
            if bij > 0.0
                push!(flows, (Symbol(:infect_, s, :_from_, sj), S_nm, inf_tgt, bij))
            end
        end

        # Environmental transmission
        if m.has_environment && m.env_transmission[i] > 0.0
            push!(flows, (Symbol(:env_infect_, s), S_nm, inf_tgt, m.env_transmission[i]))
        end

        # Latent progression (SEIR)
        if is_seir && m.sigma[i] > 0.0
            push!(flows, (Symbol(:progress_, s), E_nm, I_nm, m.sigma[i]))
        end

        # Recovery and treatment
        rec_rate = m.gamma[i] + m.treatment_rate[i]
        if rec_rate > 0.0
            push!(flows, (Symbol(:recover_, s), I_nm, R_nm, rec_rate))
        end

        # Vaccination (S -> R)
        if m.vaccination_rate[i] > 0.0
            push!(flows, (Symbol(:vaccinate_, s), S_nm, R_nm, m.vaccination_rate[i]))
        end

        # Waning immunity (SIRS)
        if is_sirs && m.omega[i] > 0.0
            push!(flows, (Symbol(:wane_, s), R_nm, S_nm, m.omega[i]))
        end

        # Recruitment (External -> S)
        if m.recruitment[i] > 0.0
            push!(flows, (Symbol(:recruit_, s), :External, S_nm, m.recruitment[i]))
        end

        # Natural mortality + non-selective culling across all host compartments
        mort_base = m.mu[i] + m.culling_rate[i]
        if mort_base > 0.0
            comps = is_seir ? (S_nm, E_nm, I_nm, R_nm) : (S_nm, I_nm, R_nm)
            for c in comps
                push!(flows, (Symbol(:mort_, c), c, :External, mort_base))
            end
        end

        # Disease-induced mortality + selective culling of infected hosts
        inf_mort = m.alpha[i] + m.selective_culling_rate[i]
        if inf_mort > 0.0
            push!(flows, (Symbol(:disease_mort_, s), I_nm, :External, inf_mort))
        end
    end

    if m.has_environment
        for (i, s) in enumerate(sp)
            sr = shed_scale * m.shedding[i]
            if sr > 0.0
                push!(flows, (Symbol(:shed_, s), :External, :W_env, sr))
            end
        end
        if m.env_decay > 0.0
            push!(flows, (:env_decay, :W_env, :External, m.env_decay))
        end
    end

    l_ports = isempty(left) ? Symbol[Symbol(:S_, sp[1])] : collect(Symbol, left)
    r_ports = isempty(right) ?
        (m.has_environment ? Symbol[:W_env] : Symbol[Symbol(:R_, sp[end])]) :
        collect(Symbol, right)
    return open_stock_flow_cospan(
        name, stocks, flows;
        left = l_ports, right = r_ports, raw = m
    )
end

end # module CategoricalEcologyWildlifeEpidemiologyExt

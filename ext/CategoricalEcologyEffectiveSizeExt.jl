module CategoricalEcologyEffectiveSizeExt

using CategoricalEcology
using CategoricalEcology: BottleneckRetentionMonoid, DirectionalAdaptiveFunctor,
                          LawvereCategory, OpenStockFlowCospan,
                          as_adaptive_functor, check_loewner_drift,
                          open_stock_flow_cospan, tropical_closure
import EffectivePopulationSize as EPS

function _recover_ne_series(res::EPS.BottleneckAnalysisResult)
    T = res.total_generations
    p = res.exact_estimate.ploidy
    traj = res.retention_trajectory
    nes = Vector{Float64}(undef, T)
    for t in 1:T
        step_ret = traj[t + 1] / traj[t]
        nes[t] = step_ret >= 1.0 ? Inf : 1.0 / (Float64(p) * (1.0 - step_ret))
    end
    return nes, p
end

function _bottleneck_monoid_impl(res::EPS.BottleneckAnalysisResult;
                                 name::Symbol=:bottleneck_trajectory)
    nes, p = _recover_ne_series(res)
    return BottleneckRetentionMonoid(nes; ploidy=p, name=name)
end

function _bottleneck_monoid_impl(spec::EPS.StructuredPopulationSpec;
                                 name::Symbol=:structured_local_ne)
    return BottleneckRetentionMonoid(spec.local_ne; ploidy=spec.ploidy, name=name)
end

function _as_adaptive_functor_impl(spec::EPS.GeneticCovarianceSpec;
                                   name::Symbol=spec.environment)
    return DirectionalAdaptiveFunctor(spec.G, spec.selection_gradient;
                                      trait_names=spec.trait_names,
                                      environment=spec.environment,
                                      name=name)
end

"""
    check_loewner_drift(spec::GeneticCovarianceSpec; atol=1e-9) -> NamedTuple

Verify Loewner-order shrinkage and directional adaptive-variance monotonicity between
`spec.G` and the mean replicate post-drift covariance matrix in `spec.drift_replicates`.
"""
function CategoricalEcology.check_loewner_drift(spec::EPS.GeneticCovarianceSpec;
                                                atol::Real=1e-9)
    spec.drift_replicates === nothing &&
        throw(ArgumentError("GeneticCovarianceSpec must provide drift_replicates for check_loewner_drift"))
    G_after = sum(spec.drift_replicates) ./ length(spec.drift_replicates)
    F_before = as_adaptive_functor(spec)
    F_after = DirectionalAdaptiveFunctor(G_after, spec.selection_gradient;
                                         trait_names=spec.trait_names,
                                         environment=spec.environment,
                                         name=Symbol(spec.environment, :_post_drift))
    return check_loewner_drift(F_before, F_after; atol=atol)
end

_handles_stock_flow(x) = x isa EPS.StructuredPopulationSpec

function _open_stock_flow_cospan_impl(spec::EPS.StructuredPopulationSpec;
                                      name::Symbol=:structured_metapopulation,
                                      left::AbstractVector{Symbol}=Symbol[],
                                      right::AbstractVector{Symbol}=Symbol[])
    stocks = copy(spec.deme_names)
    d = length(stocks)
    flows = Tuple{Symbol,Symbol,Symbol,Float64}[]
    for i in 1:d, j in 1:d
        if i != j && spec.migration[i, j] > 0.0
            # Backward migration M[i, j] = gene flow from parent deme j to deme i
            push!(flows,
                  (Symbol(:mig_, stocks[j], :_to_, stocks[i]),
                   stocks[j], stocks[i], spec.migration[i, j]))
        end
    end
    lp = isempty(left) ? Symbol[stocks[1]] : collect(Symbol, left)
    rp = isempty(right) ? Symbol[stocks[end]] : collect(Symbol, right)
    return open_stock_flow_cospan(name, stocks, flows; left=lp, right=rp, raw=spec)
end

_handles_lawvere(x) = x isa EPS.StructuredPopulationSpec

function _as_lawvere_impl(spec::EPS.StructuredPopulationSpec;
                          name::Symbol=:metapopulation_migration_cost)
    d = length(spec.deme_names)
    D = fill(Inf, d, d)
    for i in 1:d
        D[i, i] = 0.0
        for j in 1:d
            if i != j && spec.migration[i, j] > 0.0
                D[i, j] = -log(spec.migration[i, j])
            end
        end
    end
    return tropical_closure(LawvereCategory(spec.deme_names, D; name=name))
end

"""
    export_bottleneck_ne_certificate(dest, res::BottleneckAnalysisResult;
                                     denominator_limit=10_000)

Export an exact rational `"bottleneck-ne-bound/1"` certificate directly from an
`EffectivePopulationSize.BottleneckAnalysisResult` (rationalizing recovered per-generation
effective sizes with exact integer denominators up to `denominator_limit`).
"""
function CategoricalEcology.export_bottleneck_ne_certificate(dest,
                                                             res::EPS.BottleneckAnalysisResult;
                                                             denominator_limit::Integer=10_000)
    nes, p = _recover_ne_series(res)
    tol = 1.0 / Float64(denominator_limit)
    ne_rats = Rational{BigInt}[rationalize(BigInt, n; tol=tol) for n in nes]
    return CategoricalEcology.export_bottleneck_ne_certificate(dest, ne_rats; ploidy=p)
end

end # module CategoricalEcologyEffectiveSizeExt

module CategoricalEcologyAssistedAdaptationExt

using CategoricalEcology
using CategoricalEcology: BottleneckRetentionMonoid, SelectionTradeoffOptic,
    bottleneck_monoid, compose_adaptation_bottlenecks
import AssistedAdaptationDesign as AAD

function _selection_tradeoff_optic_impl(
        traj::AAD.SelectionTrajectory;
        name::Symbol = :selection_tradeoff
    )
    prog = traj.programme
    cum_r = Float64[
        traj.mean_phenotype[end, j] - traj.mean_phenotype[1, j]
            for j in axes(traj.mean_phenotype, 2)
    ]
    cum_w = Float64[
        traj.cumulative_wild_response[end, j]
            for j in axes(traj.cumulative_wild_response, 2)
    ]
    rG = prog.r_G_wild === nothing ? nothing : copy(prog.r_G_wild)
    return SelectionTradeoffOptic(
        copy(prog.G),
        copy(prog.P),
        copy(prog.trait_names),
        copy(prog.index_weights),
        prog.selection_intensity,
        prog.variance_reduction_k,
        prog.n_generations,
        prog.ne,
        prog.ploidy,
        prog.bulmer,
        rG,
        copy(prog.target_traits),
        copy(prog.non_target_traits),
        copy(traj.G_series[end]),
        cum_r,
        cum_w,
        traj.variance_retention[end],
        traj.pleiotropic_load[end],
        name,
        traj
    )
end

function _selection_tradeoff_optic_impl(
        prog::AAD.SelectionProgramme;
        name::Symbol = :selection_tradeoff
    )
    traj = AAD.simulate_selection_response(prog)
    return _selection_tradeoff_optic_impl(traj; name = name)
end

function _handles_bottleneck(x)
    return (x isa AAD.AGFTrajectory) ||
        (x isa AAD.BroodstockSplitResult) ||
        (x isa AAD.SelectionProgramme) ||
        (x isa AAD.SelectionTrajectory)
end

function _bottleneck_monoid_impl(
        traj::AAD.AGFTrajectory;
        ploidy::Integer = 2,
        name::Symbol = :agf_bottleneck
    )
    nes = length(traj.N_e) > 1 ? traj.N_e[1:(end - 1)] : traj.N_e
    return BottleneckRetentionMonoid(nes; ploidy = ploidy, name = name)
end

function _bottleneck_monoid_impl(
        res::AAD.BroodstockSplitResult;
        n_generations::Integer = 1,
        ploidy::Integer = 2,
        name::Symbol = :ryman_laikre_split
    )
    ng = Int(n_generations)
    ng >= 1 || throw(ArgumentError("n_generations must be >= 1, got $ng"))
    return BottleneckRetentionMonoid(fill(res.combined_ne, ng); ploidy = ploidy, name = name)
end

function _bottleneck_monoid_impl(
        prog::AAD.SelectionProgramme;
        name::Symbol = :selection_bottleneck
    )
    isfinite(prog.ne) ||
        throw(ArgumentError("SelectionProgramme has infinite ne; cannot form finite bottleneck monoid"))
    return BottleneckRetentionMonoid(
        fill(prog.ne, prog.n_generations);
        ploidy = prog.ploidy,
        name = name
    )
end

function _bottleneck_monoid_impl(
        traj::AAD.SelectionTrajectory;
        name::Symbol = :selection_bottleneck
    )
    return _bottleneck_monoid_impl(traj.programme; name = name)
end

function _compose_adaptation_bottlenecks_impl(
        items::AbstractVector;
        ploidy::Integer = 2,
        n_generations::Integer = 1,
        name::Symbol = :adaptation_bottleneck
    )
    monoids = BottleneckRetentionMonoid{Float64}[]
    for item in items
        m = if item isa BottleneckRetentionMonoid
            BottleneckRetentionMonoid{Float64}(
                Float64.(item.ne_values); ploidy = item.ploidy, name = item.name
            )
        elseif item isa SelectionTradeoffOptic
            bottleneck_monoid(item)
        elseif item isa AAD.BroodstockSplitResult
            _bottleneck_monoid_impl(item; n_generations = n_generations, ploidy = ploidy)
        elseif item isa AAD.AGFTrajectory
            _bottleneck_monoid_impl(item; ploidy = ploidy)
        elseif item isa AAD.SelectionProgramme || item isa AAD.SelectionTrajectory
            _bottleneck_monoid_impl(item)
        else
            throw(
                ArgumentError(
                    "unsupported adaptation bottleneck item of type $(typeof(item))"
                )
            )
        end
        push!(monoids, m)
    end
    return compose_adaptation_bottlenecks(monoids; ploidy = ploidy, name = name)
end

end # module CategoricalEcologyAssistedAdaptationExt

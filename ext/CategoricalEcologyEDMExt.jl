module CategoricalEcologyEDMExt

using CategoricalEcology
using CategoricalEcology: SpatialPresheaf
import EcologicalDistributionModels as EDM

function _as_spatial_presheaf_impl(grid::EDM.EnvironmentalGrid;
                                   name::Symbol=:spatial_presheaf)
    return SpatialPresheaf(grid, name)
end

function _check_presheaf_naturality_impl(ps::SpatialPresheaf, model,
                                         x_bounds::Tuple{Real,Real},
                                         y_bounds::Tuple{Real,Real};
                                         scale::Union{Nothing,Symbol}=nothing,
                                         type::Union{Nothing,Symbol}=nothing,
                                         atol::Real=1e-10)
    pred_scale = CategoricalEcology._resolve_presheaf_scale(scale, type)
    g = ps.grid::EDM.EnvironmentalGrid
    g_sub = EDM.restrict_grid(g, x_bounds, y_bounds)
    pred_full = EDM.spatial_predict(model, g; type=pred_scale)
    pred_sub = EDM.spatial_predict(model, g_sub; type=pred_scale)
    ix = findall(x -> Float64(x_bounds[1]) <= x <= Float64(x_bounds[2]), g.xs)
    iy = findall(y -> Float64(y_bounds[1]) <= y <= Float64(y_bounds[2]), g.ys)
    sliced = pred_full.values[iy, ix]
    max_diff = 0.0
    for k in eachindex(sliced, pred_sub.values)
        a, b = sliced[k], pred_sub.values[k]
        if isnan(a) && isnan(b)
            continue
        end
        d = abs(a - b)
        d > max_diff && (max_diff = d)
    end
    nat_ok = Bool(max_diff <= atol)
    return (natural=nat_ok, all_pass=nat_ok, max_diff=max_diff,
            restricted_grid=g_sub, pred_restricted=pred_sub, pred_sliced=sliced)
end

end # module CategoricalEcologyEDMExt

module CategoricalEcologySensitivityExt

using CategoricalEcology
using CategoricalEcology: ShapleyAllocationFunctor,
    check_sensitivity_voi_naturality, check_shapley_efficiency,
    shapley_allocation_functor
import EcologicalSensitivity as ES

function _shapley_allocation_functor_impl(
        res::ES.ShapleyResult;
        name::Symbol = Symbol(:shapley_, res.mode)
    )
    return ShapleyAllocationFunctor(
        res.names, res.shapley;
        first_order = res.first_order,
        total_order = res.total_order,
        total_variance = res.variance,
        mode = res.mode,
        name = name,
        raw = res
    )
end

function _check_shapley_efficiency_impl(
        res::ES.ShapleyResult;
        atol::Real = 1.0e-9
    )
    return check_shapley_efficiency(shapley_allocation_functor(res); atol = atol)
end

function _check_sensitivity_voi_naturality_impl(
        res::ES.ShapleyResult,
        evppi::AbstractVector{<:Real};
        atol::Real = 1.0e-9
    )
    return check_sensitivity_voi_naturality(
        shapley_allocation_functor(res), evppi; atol = atol
    )
end

function _check_sensitivity_voi_naturality_impl(
        comp::ES.SensitivityVOIComparison;
        atol::Real = 1.0e-9
    )
    params = Symbol[r.parameter for r in comp.rows]
    sh = Float64[r.shapley for r in comp.rows]
    ev = Float64[r.evppi for r in comp.rows]
    F = ShapleyAllocationFunctor(
        params, sh;
        total_variance = 1.0,
        mode = :voi_comparison,
        name = :sensitivity_voi_comparison,
        raw = comp
    )
    return check_sensitivity_voi_naturality(F, ev; atol = atol)
end

end # module CategoricalEcologySensitivityExt

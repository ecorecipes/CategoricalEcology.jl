module CategoricalEcologyLandscapeDisturbanceExt

using CategoricalEcology
using CategoricalEcology: OpenWatershedCospan, OpenFireCospan, LawvereCategory,
                          open_watershed_cospan, open_fire_cospan
import LandscapeDisturbance as LD

function _open_watershed_cospan_impl(sn::LD.StreamNetwork; name::Symbol=:watershed)
    R = length(sn.reach_lengths)
    nodes = Symbol[Symbol(:reach_, i) for i in 1:R]
    indeg = zeros(Int, R)
    edges = Tuple{Symbol,Symbol,Float64}[]
    for (u, d) in sn.reach_edges
        indeg[d] += 1
        push!(edges, (nodes[u], nodes[d], sn.reach_lengths[u]))
    end
    headwaters = Symbol[nodes[i] for i in 1:R if indeg[i] == 0]
    outlets = Symbol[nodes[i] for i in sn.reach_outlets]
    return open_watershed_cospan(name, nodes, edges;
                                 left=headwaters, right=outlets, raw=sn)
end

function _pairwise_fire_mtt(fl::LD.FireLandscape;
                            wind_speed::Real=5.0,
                            wind_dir::Real=0.0,
                            directions::Int=8)
    ny, nx = size(fl.fuel_ids)
    N = ny * nx
    lin = LinearIndices((ny, nx))
    names = Symbol[Symbol(:c_, r, :_, c) for c in 1:nx for r in 1:ny]
    T = fill(Inf, N, N)
    for c in 1:nx, r in 1:ny
        src = lin[r, c]
        T[src, src] = 0.0
        if fl.fuel_break[r, c] || fl.fuel_ids[r, c] == 0
            continue
        end
        res = LD.simulate_fire_arrival(fl, (r, c); wind_speed=wind_speed,
                                       wind_dir=wind_dir, directions=directions)
        for c2 in 1:nx, r2 in 1:ny
            dst = lin[r2, c2]
            T[src, dst] = res.arrival_time[r2, c2]
        end
    end
    return names, T
end

function _open_fire_cospan_impl(fl::LD.FireLandscape;
                                name::Symbol=:fire_landscape,
                                wind_speed::Real=5.0,
                                wind_dir::Real=0.0,
                                directions::Int=8,
                                left=nothing,
                                right=nothing)
    ny, nx = size(fl.fuel_ids)
    names, T = _pairwise_fire_mtt(fl; wind_speed=wind_speed, wind_dir=wind_dir,
                                  directions=directions)
    l_ports = left === nothing ? Symbol[Symbol(:c_, r, :_, 1) for r in 1:ny] :
              collect(Symbol, left)
    r_ports = right === nothing ? Symbol[Symbol(:c_, r, :_, nx) for r in 1:ny] :
              collect(Symbol, right)
    return open_fire_cospan(name, names, T; left=l_ports, right=r_ports, raw=fl)
end

_handles_lawvere(x) = x isa LD.FireLandscape

function _as_lawvere_impl(fl::LD.FireLandscape;
                          wind_speed::Real=5.0,
                          wind_dir::Real=0.0,
                          directions::Int=8,
                          name::Symbol=:fire_mtt)
    names, T = _pairwise_fire_mtt(fl; wind_speed=wind_speed, wind_dir=wind_dir,
                                  directions=directions)
    return LawvereCategory(names, T; name=name)
end

function _closure_operator_impl(dem::LD.ElevationGrid; epsilon::Real=0.0, atol::Real=1e-10)
    c1 = LD.fill_depressions(dem; epsilon=epsilon)
    c2 = LD.fill_depressions(c1; epsilon=epsilon)
    ext_ok = all(c1.elevation[i] >= dem.elevation[i] - atol
                 for i in eachindex(dem.elevation))
    idem_ok = all(abs(c2.elevation[i] - c1.elevation[i]) <= atol
                  for i in eachindex(c1.elevation))
    return (closed_dem=c1, extensive=ext_ok, idempotent=idem_ok)
end

end # module CategoricalEcologyLandscapeDisturbanceExt

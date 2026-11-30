module CategoricalEcologySocioEcologicalGamesExt

using CategoricalEcology
import SocioEcologicalGames as SEG

"""
    export_shapley_core_certificate(dest, game::CooperativeGame;
                                    denominator_limit=10_000, require_core=false)

Export an exact rational `"shapley-core-certificate/1"` directly from a
`SocioEcologicalGames.CooperativeGame` (rationalizing coalition worths with exact integer
denominators up to `denominator_limit`).
"""
function CategoricalEcology.export_shapley_core_certificate(dest,
                                                            game::SEG.CooperativeGame;
                                                            denominator_limit::Integer=10_000,
                                                            require_core::Bool=false,)
    n = game.n_players
    v_rat = Vector{Rational{BigInt}}(undef, 1 << n)
    v_rat[1] = 0 // 1
    for mask in 1:((1 << n) - 1)
        q = rationalize(BigInt, game.values[mask]; tol=1.0 / Float64(denominator_limit))
        v_rat[mask + 1] = q
    end
    # Exact Shapley directly from v_rat so floating-point rounding never breaks exact equality
    fact = [factorial(big(k)) for k in 0:n]
    phi = zeros(Rational{BigInt}, n)
    for i in 1:n
        bit = 1 << (i - 1)
        acc = zero(Rational{BigInt})
        for mask in 0:((1 << n) - 1)
            (mask & bit) != 0 && continue
            k = count_ones(mask)
            wt = Rational{BigInt}(fact[k + 1] * fact[n - k], fact[n + 1])
            acc += wt * (v_rat[(mask | bit) + 1] - v_rat[mask + 1])
        end
        phi[i] = acc
    end
    return CategoricalEcology.export_shapley_core_certificate(dest, n, v_rat, phi;
                                                              require_core=require_core)
end

"""
    export_vcg_certificate(dest, res::AuctionResult; denominator_limit=10_000)

Export an exact rational `"vcg-certificate/1"` directly from a welfare-maximising
`SocioEcologicalGames.AuctionResult` (`mechanism === :vcg_welfare`).
"""
function CategoricalEcology.export_vcg_certificate(dest,
                                                   res::SEG.AuctionResult;
                                                   denominator_limit::Integer=10_000,)
    tol = 1.0 / Float64(denominator_limit)
    b = [rationalize(BigInt, bid.benefit; tol=tol) for bid in res.bids]
    r = [rationalize(BigInt, bid.bid; tol=tol) for bid in res.bids]
    w = collect(Bool, res.selected)
    n = length(b)
    w_star = sum((w[i] ? (b[i] - r[i]) : zero(Rational{BigInt})) for i in 1:n;
                 init=zero(Rational{BigInt}))
    w_minus = [sum(j == i ? zero(Rational{BigInt}) :
                   max(zero(Rational{BigInt}), b[j] - r[j])
                   for j in 1:n; init=zero(Rational{BigInt})) for i in 1:n]
    p = [w[i] ? (r[i] + (w_star - w_minus[i])) : zero(Rational{BigInt}) for i in 1:n]
    return CategoricalEcology.export_vcg_certificate(dest, b, r, w, p, w_minus)
end

end # module CategoricalEcologySocioEcologicalGamesExt

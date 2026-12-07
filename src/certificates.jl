#=
Exact rational JSON certificate exporters paired with `CategoricalEcology.jl/proofs/`
(`lake exe check_certificate FILE.json`).

Every exporter verifies the exact algebraic invariants over `Rational{BigInt}` BEFORE
writing JSON, throwing `CertificateValidationError` if any condition fails.
=#

"""Schema identifier `"vcg-certificate/1"` for VCG reverse-auction certificates."""
const VCG_CERTIFICATE_SCHEMA = "vcg-certificate/1"
"""Schema identifier `"shapley-core-certificate/1"` for cooperative Shapley/Core certificates."""
const SHAPLEY_CORE_CERTIFICATE_SCHEMA = "shapley-core-certificate/1"
"""Schema identifier `"faith-pd-submodularity-certificate/1"` for Faith's PD submodularity certificates."""
const FAITH_PD_CERTIFICATE_SCHEMA = "faith-pd-submodularity-certificate/1"
"""Schema identifier `"mtt-monotonicity-certificate/1"` for wildfire MTT monotonicity certificates."""
const MTT_MONOTONICITY_CERTIFICATE_SCHEMA = "mtt-monotonicity-certificate/1"
"""Schema identifier `"pooling-bayesianity-certificate/1"` for external-Bayesianity pooling certificates."""
const POOLING_BAYESIANITY_CERTIFICATE_SCHEMA = "pooling-bayesianity-certificate/1"
"""Schema identifier `"blackwell-monitoring-certificate/1"` for Blackwell monitoring garbling certificates."""
const BLACKWELL_MONITORING_CERTIFICATE_SCHEMA = "blackwell-monitoring-certificate/1"
"""Schema identifier `"bottleneck-ne-bound/1"` for temporal bottleneck `N_e` AM-GM bound certificates."""
const BOTTLENECK_NE_CERTIFICATE_SCHEMA = "bottleneck-ne-bound/1"
"""Schema identifier `"bipartite-modularity-null/1"` for Barber bipartite modularity null-model certificates."""
const BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA = "bipartite-modularity-null/1"
"""Schema identifier `"provenance-pooling-bound/1"` for Wave 7 provenance meet-semilattice & IVW pooling bound certificates."""
const PROVENANCE_POOLING_CERTIFICATE_SCHEMA = "provenance-pooling-bound/1"
"""Schema identifier `"conception-slippage/1"` for Wave 8 conception-presheaf conceptual slippage & global-section certificates."""
const CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA = "conception-slippage/1"
"""Schema identifier `"boolean-petri-correspondence/1"` for Wave 9 Boolean-to-Petri mass-action / BooleCube correspondence certificates."""
const BOOLEAN_PETRI_CERTIFICATE_SCHEMA = "boolean-petri-correspondence/1"

function _to_exact_rat(x::Real, what::AbstractString)
    if x isa Integer
        return Rational{BigInt}(x)
    elseif x isa Rational
        return Rational{BigInt}(numerator(x), denominator(x))
    else
        throw(
            CertificateValidationError(
                "exact-rational",
                "$what requires exact Integer or Rational entries, got $(typeof(x))"
            )
        )
    end
end

function _rat_str(q::Rational{BigInt})
    return denominator(q) == 1 ? string(numerator(q)) : "$(numerator(q))/$(denominator(q))"
end

function _write_cert_json(dest, payload)
    txt = JSON.json(payload)
    if dest === nothing
        return txt
    elseif dest isa IO
        write(dest, txt)
        return txt
    else
        open(String(dest), "w") do io
            return write(io, txt)
        end
        return String(dest)
    end
end

# 1. VCG reverse conservation auction certificate (`vcg-certificate/1`)
"""
    export_vcg_certificate(dest, benefits, bids, winners, payments, without_i_welfare)

Verify and export an exact rational `"vcg-certificate/1"` witnessing a reverse conservation
procurement VCG auction's allocative efficiency, payment-covers-bid, individual rationality,
and Clarke pivot payment formula over all `2^n` unconstrained subsets.
"""
function export_vcg_certificate(
        dest,
        benefits::AbstractVector{<:Real},
        bids::AbstractVector{<:Real},
        winners::AbstractVector{Bool},
        payments::AbstractVector{<:Real},
        without_i_welfare::AbstractVector{<:Real}
    )
    n = length(benefits)
    (
        length(bids) == n && length(winners) == n && length(payments) == n &&
            length(without_i_welfare) == n
    ) ||
        throw(
        CertificateValidationError(
            VCG_CERTIFICATE_SCHEMA,
            "all input vectors must have length n = $n"
        )
    )
    n <= 12 || throw(
        CertificateValidationError(
            VCG_CERTIFICATE_SCHEMA,
            "certificate checker exhaustively enumerates 2^n subsets; require n <= 12"
        )
    )
    b = [_to_exact_rat(x, "benefits") for x in benefits]
    r = [_to_exact_rat(x, "bids") for x in bids]
    p = [_to_exact_rat(x, "payments") for x in payments]
    w_minus = [_to_exact_rat(x, "without_i_welfare") for x in without_i_welfare]

    # Exact welfare of winners: sum_{i in winners} (b[i] - r[i])
    w_star = sum(
        (winners[i] ? (b[i] - r[i]) : zero(Rational{BigInt})) for i in 1:n;
        init = zero(Rational{BigInt})
    )
    # Optimal unconstrained welfare = sum_i max(0, b[i] - r[i])
    w_opt = sum(
        max(zero(Rational{BigInt}), b[i] - r[i]) for i in 1:n;
        init = zero(Rational{BigInt})
    )
    w_star == w_opt || throw(
        CertificateValidationError(
            VCG_CERTIFICATE_SCHEMA,
            "winner allocation is not welfare-maximizing: W=$w_star != W_opt=$w_opt"
        )
    )
    for i in 1:n
        w_opt_minus = sum(
            j == i ? zero(Rational{BigInt}) :
                max(zero(Rational{BigInt}), b[j] - r[j])
                for j in 1:n; init = zero(Rational{BigInt})
        )
        w_minus[i] == w_opt_minus ||
            throw(
            CertificateValidationError(
                VCG_CERTIFICATE_SCHEMA,
                "without_i_welfare[$i] = $(w_minus[i]) != exact $w_opt_minus"
            )
        )
        expected_p = winners[i] ? (r[i] + (w_star - w_minus[i])) : zero(Rational{BigInt})
        p[i] == expected_p || throw(
            CertificateValidationError(
                VCG_CERTIFICATE_SCHEMA,
                "payments[$i] = $(p[i]) != exact Clarke payment $expected_p"
            )
        )
        if winners[i]
            p[i] >= r[i] || throw(
                CertificateValidationError(
                    VCG_CERTIFICATE_SCHEMA,
                    "individual rationality violated at bidder $i"
                )
            )
        end
    end
    payload = Dict(
        "schema" => VCG_CERTIFICATE_SCHEMA,
        "benefits" => [_rat_str(x) for x in b],
        "bids" => [_rat_str(x) for x in r],
        "winners" => collect(Bool, winners),
        "payments" => [_rat_str(x) for x in p],
        "without_i_welfare" => [_rat_str(x) for x in w_minus],
        "total_welfare" => _rat_str(w_star)
    )
    return _write_cert_json(dest, payload)
end

# 2. Cooperative TU game Shapley & Core certificate (`shapley-core-certificate/1`)
"""
    export_shapley_core_certificate(dest, n_players, coalition_values, shapley; require_core=false)

Verify and export an exact rational `"shapley-core-certificate/1"` certifying a finite TU
cooperative game (`coalition_values` indexed by bitmask `0:(2^n - 1)` with `v[0] = 0`) and
its exact Shapley allocation (plus optional Core membership).
"""
function export_shapley_core_certificate(
        dest,
        n_players::Integer,
        coalition_values::AbstractVector{<:Real},
        shapley::AbstractVector{<:Real};
        require_core::Bool = false
    )
    n = Int(n_players)
    (1 <= n <= 8) || throw(
        CertificateValidationError(
            SHAPLEY_CORE_CERTIFICATE_SCHEMA,
            "require 1 <= n_players <= 8, got $n"
        )
    )
    length(coalition_values) == (1 << n) ||
        throw(
        CertificateValidationError(
            SHAPLEY_CORE_CERTIFICATE_SCHEMA,
            "coalition_values must have length 2^n = $(1 << n) (including mask 0)"
        )
    )
    length(shapley) == n ||
        throw(
        CertificateValidationError(
            SHAPLEY_CORE_CERTIFICATE_SCHEMA,
            "shapley must have length $n"
        )
    )
    v = [_to_exact_rat(x, "coalition_values") for x in coalition_values]
    phi = [_to_exact_rat(x, "shapley") for x in shapley]
    v[1] == 0 || throw(
        CertificateValidationError(
            SHAPLEY_CORE_CERTIFICATE_SCHEMA,
            "empty coalition worth v(∅) must be 0"
        )
    )

    # Exact Shapley formula over bitmasks
    fact = [factorial(big(k)) for k in 0:n]
    exact_phi = zeros(Rational{BigInt}, n)
    for i in 1:n
        bit = 1 << (i - 1)
        acc = zero(Rational{BigInt})
        for mask in 0:((1 << n) - 1)
            (mask & bit) != 0 && continue
            k = count_ones(mask)
            wt = Rational{BigInt}(fact[k + 1] * fact[n - k], fact[n + 1])
            acc += wt * (v[(mask | bit) + 1] - v[mask + 1])
        end
        exact_phi[i] = acc
    end
    phi == exact_phi || throw(
        CertificateValidationError(
            SHAPLEY_CORE_CERTIFICATE_SCHEMA,
            "claimed shapley $phi != exact $exact_phi"
        )
    )
    sum(phi) == v[end] || throw(
        CertificateValidationError(
            SHAPLEY_CORE_CERTIFICATE_SCHEMA,
            "efficiency violated"
        )
    )
    in_core_flag = all(
        begin
            s_sum = sum(
                (
                    (mask & (1 << (i - 1))) != 0 ? phi[i] :
                        zero(Rational{BigInt})
                )
                    for i in 1:n; init = zero(Rational{BigInt})
            )
            v[mask + 1] <= s_sum
        end
            for mask in 0:((1 << n) - 1)
    )
    if require_core && !in_core_flag
        throw(
            CertificateValidationError(
                SHAPLEY_CORE_CERTIFICATE_SCHEMA,
                "Shapley allocation is not in the Core"
            )
        )
    end
    payload = Dict(
        "schema" => SHAPLEY_CORE_CERTIFICATE_SCHEMA,
        "n_players" => n,
        "values" => [_rat_str(x) for x in v],
        "shapley" => [_rat_str(x) for x in phi],
        "in_core" => in_core_flag
    )
    return _write_cert_json(dest, payload)
end

# 3. Faith's PD polymatroid submodularity certificate (`faith-pd-submodularity-certificate/1`)
"""
    export_faith_pd_certificate(dest, edge_weights, support, set_a, set_b)

Verify and export an exact rational `"faith-pd-submodularity-certificate/1"` certifying
Faith's Phylogenetic Diversity submodularity `PD(A ∪ B) + PD(A ∩ B) ≤ PD(A) + PD(B)`.
`support[i]` is the 0-indexed list of ancestor edge indices for taxon `i` (1-indexed input
automatically converted to 0-indexed JSON for Lean `Fin`).
"""
function export_faith_pd_certificate(
        dest,
        edge_weights::AbstractVector{<:Real},
        support::AbstractVector{<:AbstractVector{<:Integer}},
        set_a::AbstractVector{<:Integer},
        set_b::AbstractVector{<:Integer}
    )
    m = length(edge_weights)
    n = length(support)
    w = [_to_exact_rat(x, "edge_weights") for x in edge_weights]
    all(>=(0), w) || throw(
        CertificateValidationError(
            FAITH_PD_CERTIFICATE_SCHEMA,
            "edge_weights must be non-negative"
        )
    )
    sup0 = [sort!(unique([Int(e) - 1 for e in s])) for s in support]
    for s in sup0, e in s
        (0 <= e < m) || throw(
            CertificateValidationError(
                FAITH_PD_CERTIFICATE_SCHEMA,
                "edge index out of range 1:$m"
            )
        )
    end
    a0 = sort!(unique([Int(x) - 1 for x in set_a]))
    b0 = sort!(unique([Int(x) - 1 for x in set_b]))
    for x in vcat(a0, b0)
        (0 <= x < n) || throw(
            CertificateValidationError(
                FAITH_PD_CERTIFICATE_SCHEMA,
                "taxon index out of range 1:$n"
            )
        )
    end
    function pd_of(xs)
        active = Set{Int}()
        for x in xs, e in sup0[x + 1]
            push!(active, e)
        end
        return sum((w[e + 1] for e in active); init = zero(Rational{BigInt}))
    end
    pd_a = pd_of(a0)
    pd_b = pd_of(b0)
    pd_u = pd_of(union(a0, b0))
    pd_i = pd_of(intersect(a0, b0))
    pd_u + pd_i <= pd_a + pd_b ||
        throw(
        CertificateValidationError(
            FAITH_PD_CERTIFICATE_SCHEMA,
            "submodularity violated"
        )
    )
    payload = Dict(
        "schema" => FAITH_PD_CERTIFICATE_SCHEMA,
        "edge_weights" => [_rat_str(x) for x in w],
        "support" => sup0,
        "set_a" => a0,
        "set_b" => b0,
        "pd_a" => _rat_str(pd_a),
        "pd_b" => _rat_str(pd_b),
        "pd_union" => _rat_str(pd_u),
        "pd_inter" => _rat_str(pd_i)
    )
    return _write_cert_json(dest, payload)
end

# 4. Tropical MTT fire-arrival monotonicity certificate (`mtt-monotonicity-certificate/1`)
"""
    export_mtt_monotonicity_certificate(dest, cost_before, cost_after, ignitions,
                                        arrival_before, arrival_after)

Verify and export an exact rational `"mtt-monotonicity-certificate/1"` certifying that
fuel breaks / prescribed burns increasing directed travel-time matrix `cost_before ≤ cost_after`
yield exact shortest-path arrival times satisfying `arrival_before ≤ arrival_after` everywhere.
"""
function export_mtt_monotonicity_certificate(
        dest,
        cost_before::AbstractMatrix{<:Real},
        cost_after::AbstractMatrix{<:Real},
        ignitions::AbstractVector{<:Integer},
        arrival_before::AbstractVector{<:Real},
        arrival_after::AbstractVector{<:Real}
    )
    n = size(cost_before, 1)
    (
        size(cost_before) == (n, n) && size(cost_after) == (n, n) &&
            length(arrival_before) == n && length(arrival_after) == n
    ) ||
        throw(
        CertificateValidationError(
            MTT_MONOTONICITY_CERTIFICATE_SCHEMA,
            "dimension mismatch for n = $n"
        )
    )
    cb = [_to_exact_rat(cost_before[i, j], "cost_before") for i in 1:n, j in 1:n]
    ca = [_to_exact_rat(cost_after[i, j], "cost_after") for i in 1:n, j in 1:n]
    tb = [_to_exact_rat(x, "arrival_before") for x in arrival_before]
    ta = [_to_exact_rat(x, "arrival_after") for x in arrival_after]
    ig0 = sort!(unique([Int(x) - 1 for x in ignitions]))
    isempty(ig0) && throw(
        CertificateValidationError(
            MTT_MONOTONICITY_CERTIFICATE_SCHEMA,
            "ignitions must be non-empty"
        )
    )
    for i in 1:n, j in 1:n
        cb[i, j] >= 0 ||
            throw(
            CertificateValidationError(
                MTT_MONOTONICITY_CERTIFICATE_SCHEMA,
                "negative travel time in cost_before"
            )
        )
        (i == j || cb[i, j] > 0) ||
            throw(
            CertificateValidationError(
                MTT_MONOTONICITY_CERTIFICATE_SCHEMA,
                "off-diagonal travel time cost_before[$i,$j] must be strictly positive"
            )
        )
        cb[i, j] <= ca[i, j] ||
            throw(
            CertificateValidationError(
                MTT_MONOTONICITY_CERTIFICATE_SCHEMA,
                "cost_after[$i,$j] < cost_before[$i,$j]"
            )
        )
    end
    for i in 1:n
        tb[i] <= ta[i] ||
            throw(
            CertificateValidationError(
                MTT_MONOTONICITY_CERTIFICATE_SCHEMA,
                "monotonicity violated at cell $i: $(tb[i]) > $(ta[i])"
            )
        )
    end
    # Verify exact Bellman-Ford fixed-point arrival times for both landscapes
    function verify_fp(C, Tvec, label)
        for u in 1:n
            if (u - 1) in ig0
                Tvec[u] == 0 ||
                    throw(
                    CertificateValidationError(
                        MTT_MONOTONICITY_CERTIFICATE_SCHEMA,
                        "$label ignition cell $u has arrival $(Tvec[u]) != 0"
                    )
                )
            else
                best = minimum(Tvec[v] + C[v, u] for v in 1:n if v != u)
                Tvec[u] == best ||
                    throw(
                    CertificateValidationError(
                        MTT_MONOTONICITY_CERTIFICATE_SCHEMA,
                        "$label cell $u arrival $(Tvec[u]) != Bellman fixed point $best"
                    )
                )
            end
        end
        return
    end
    verify_fp(cb, tb, "before")
    verify_fp(ca, ta, "after")
    payload = Dict(
        "schema" => MTT_MONOTONICITY_CERTIFICATE_SCHEMA,
        "cost_before" => [[_rat_str(cb[i, j]) for j in 1:n] for i in 1:n],
        "cost_after" => [[_rat_str(ca[i, j]) for j in 1:n] for i in 1:n],
        "ignitions" => ig0,
        "arrival_before" => [_rat_str(x) for x in tb],
        "arrival_after" => [_rat_str(x) for x in ta]
    )
    return _write_cert_json(dest, payload)
end

# 5. Opinion-pooling external Bayesianity certificate (`pooling-bayesianity-certificate/1`)
"""
    export_pooling_bayesianity_certificate(dest, experts, exponents, likelihood)

Verify and export an exact rational `"pooling-bayesianity-certificate/1"` certifying
external Bayesianity for integer-exponent product pooling (`p_k^{m_k}` with total
exponent `M = ∑ m_k > 0`): updating every expert by `likelihood` and product-pooling with
exponents `m_k` produces the exact same posterior as product-pooling first and updating by
`likelihood .^ M` (matching `CategoricalEcologyProofs.prodPool_external_bayesianity`).
"""
function export_pooling_bayesianity_certificate(
        dest,
        experts::AbstractMatrix{<:Real},
        exponents::AbstractVector{<:Integer},
        likelihood::AbstractVector{<:Real}
    )
    K, n = size(experts)
    (length(exponents) == K && length(likelihood) == n) ||
        throw(
        CertificateValidationError(
            POOLING_BAYESIANITY_CERTIFICATE_SCHEMA,
            "dimension mismatch"
        )
    )
    exps = Int.(collect(exponents))
    (all(>=(0), exps) && sum(exps) > 0) ||
        throw(
        CertificateValidationError(
            POOLING_BAYESIANITY_CERTIFICATE_SCHEMA,
            "exponents must be non-negative integers with positive sum"
        )
    )
    P = [_to_exact_rat(experts[k, j], "experts") for k in 1:K, j in 1:n]
    L = [_to_exact_rat(x, "likelihood") for x in likelihood]
    for k in 1:K
        all(>(0), P[k, :]) ||
            throw(
            CertificateValidationError(
                POOLING_BAYESIANITY_CERTIFICATE_SCHEMA,
                "experts must be strictly positive"
            )
        )
        sum(P[k, :]) == 1 ||
            throw(
            CertificateValidationError(
                POOLING_BAYESIANITY_CERTIFICATE_SCHEMA,
                "expert $k must sum to 1"
            )
        )
    end
    all(>(0), L) ||
        throw(
        CertificateValidationError(
            POOLING_BAYESIANITY_CERTIFICATE_SCHEMA,
            "likelihood must be strictly positive"
        )
    )

    M = sum(exps)
    # Path 1: pool with weights exps/M (unnormalized ∏_k P[k,j]^exps[k]), then multiply by L^M and normalize
    unnorm_pool = [prod(P[k, j]^exps[k] for k in 1:K) for j in 1:n]
    pool_sum = sum(unnorm_pool)
    pooled = [u // pool_sum for u in unnorm_pool]
    unnorm_p1 = [pooled[j] * (L[j]^M) for j in 1:n]
    p1 = [u // sum(unnorm_p1) for u in unnorm_p1]

    # Path 2: update each expert by L first, then pool with exponents exps
    upd = Array{Rational{BigInt}}(undef, K, n)
    for k in 1:K
        num = [P[k, j] * L[j] for j in 1:n]
        s = sum(num)
        for j in 1:n
            upd[k, j] = num[j] // s
        end
    end
    unnorm_p2 = [prod(upd[k, j]^exps[k] for k in 1:K) for j in 1:n]
    p2 = [u // sum(unnorm_p2) for u in unnorm_p2]

    p1 == p2 || throw(
        CertificateValidationError(
            POOLING_BAYESIANITY_CERTIFICATE_SCHEMA,
            "external Bayesianity mismatch"
        )
    )
    payload = Dict(
        "schema" => POOLING_BAYESIANITY_CERTIFICATE_SCHEMA,
        "experts" => [[_rat_str(P[k, j]) for j in 1:n] for k in 1:K],
        "exponents" => exps,
        "likelihood" => [_rat_str(x) for x in L],
        "posterior" => [_rat_str(x) for x in p1]
    )
    return _write_cert_json(dest, payload)
end

# 6. Blackwell monitoring garbling certificate (`blackwell-monitoring-certificate/1`)
"""
    export_blackwell_monitoring_certificate(dest, fine_channel, coarse_channel, garbling)

Verify and export an exact rational `"blackwell-monitoring-certificate/1"` certifying
that `coarse_channel == garbling * fine_channel` with column-stochastic `fine_channel`,
`coarse_channel`, and `garbling` over `ℚ` (implying `EVSI(coarse) ≤ EVSI(fine)` for every
decision problem and prior by `CategoricalEcologyProofs.Certificate.RawBlackwellMonitoring.accepts_sound`).
"""
function export_blackwell_monitoring_certificate(
        dest,
        fine_channel::AbstractMatrix{<:Real},
        coarse_channel::AbstractMatrix{<:Real},
        garbling::AbstractMatrix{<:Real}
    )
    ny_f, ns = size(fine_channel)
    ny_c, ns2 = size(coarse_channel)
    (ns == ns2 && size(garbling) == (ny_c, ny_f)) ||
        throw(
        CertificateValidationError(
            BLACKWELL_MONITORING_CERTIFICATE_SCHEMA,
            "incompatible channel/garbling dimensions"
        )
    )
    F = [_to_exact_rat(fine_channel[i, j], "fine_channel") for i in 1:ny_f, j in 1:ns]
    C = [_to_exact_rat(coarse_channel[i, j], "coarse_channel") for i in 1:ny_c, j in 1:ns]
    G = [_to_exact_rat(garbling[i, j], "garbling") for i in 1:ny_c, j in 1:ny_f]
    for (M, nm) in ((F, "fine_channel"), (C, "coarse_channel"), (G, "garbling"))
        for col in 1:size(M, 2)
            all(>=(0), M[:, col]) ||
                throw(
                CertificateValidationError(
                    BLACKWELL_MONITORING_CERTIFICATE_SCHEMA,
                    "negative entry in $nm column $col"
                )
            )
            sum(M[:, col]) == 1 ||
                throw(
                CertificateValidationError(
                    BLACKWELL_MONITORING_CERTIFICATE_SCHEMA,
                    "$nm column $col does not sum to 1"
                )
            )
        end
    end
    G * F == C || throw(
        CertificateValidationError(
            BLACKWELL_MONITORING_CERTIFICATE_SCHEMA,
            "garbling * fine_channel != coarse_channel"
        )
    )
    payload = Dict(
        "schema" => BLACKWELL_MONITORING_CERTIFICATE_SCHEMA,
        "fine" => [[_rat_str(F[i, j]) for j in 1:ns] for i in 1:ny_f],
        "coarse" => [[_rat_str(C[i, j]) for j in 1:ns] for i in 1:ny_c],
        "garbling" => [[_rat_str(G[i, j]) for j in 1:ny_f] for i in 1:ny_c]
    )
    return _write_cert_json(dest, payload)
end

# 7. Temporal bottleneck N_e AM-GM bound certificate (`bottleneck-ne-bound/1`)
"""
    export_bottleneck_ne_certificate(dest, ne_values; ploidy=2)
    export_bottleneck_ne_certificate(dest, m::BottleneckRetentionMonoid)

Verify and export an exact rational `"bottleneck-ne-bound/1"` certificate witnessing that
exact cumulative genetic variance retention `Q_T = ∏_t (1 - 1 / (ploidy * N_e(t)))` lies in
`(0, 1]` and satisfies `Q_T ≤ (1 - 1 / (ploidy * N_harm))^T` (equivalently
`N_e^(T),exact ≤ N_e^(T),harmonic` by
`CategoricalEcologyProofs.Certificate.RawBottleneckNeBound.accepts_sound`).
"""
function export_bottleneck_ne_certificate(
        dest,
        ne_values::AbstractVector{<:Real};
        ploidy::Integer = 2
    )
    p = Int(ploidy)
    p >= 1 || throw(
        CertificateValidationError(
            BOTTLENECK_NE_CERTIFICATE_SCHEMA,
            "ploidy must be >= 1, got $p"
        )
    )
    isempty(ne_values) &&
        throw(
        CertificateValidationError(
            BOTTLENECK_NE_CERTIFICATE_SCHEMA,
            "ne_values must be non-empty"
        )
    )
    nes = [_to_exact_rat(x, "ne_values") for x in ne_values]
    inv_p = Rational{BigInt}(1, p)
    for (t, n) in enumerate(nes)
        n > inv_p || throw(
            CertificateValidationError(
                BOTTLENECK_NE_CERTIFICATE_SCHEMA,
                "ne_values[$t] = $n must exceed 1 / ploidy = $inv_p"
            )
        )
    end
    T = length(nes)
    p_big = BigInt(p)
    Q_T = prod(one(Rational{BigInt}) - one(Rational{BigInt}) / (p_big * n) for n in nes)
    inv_sum = sum(one(Rational{BigInt}) / n for n in nes)
    ne_harm = Rational{BigInt}(T) / inv_sum
    harm_pow = (one(Rational{BigInt}) - one(Rational{BigInt}) / (p_big * ne_harm))^T
    (zero(Rational{BigInt}) < Q_T <= one(Rational{BigInt})) ||
        throw(
        CertificateValidationError(
            BOTTLENECK_NE_CERTIFICATE_SCHEMA,
            "exact_retention $Q_T outside (0, 1]"
        )
    )
    Q_T <= harm_pow ||
        throw(
        CertificateValidationError(
            BOTTLENECK_NE_CERTIFICATE_SCHEMA,
            "bottleneck AM-GM inequality violated: $Q_T > $harm_pow"
        )
    )
    payload = Dict(
        "schema" => BOTTLENECK_NE_CERTIFICATE_SCHEMA,
        "ploidy" => p,
        "ne_values" => [_rat_str(n) for n in nes],
        "exact_retention" => _rat_str(Q_T),
        "harmonic_ne" => _rat_str(ne_harm),
        "harmonic_retention_pow" => _rat_str(harm_pow)
    )
    return _write_cert_json(dest, payload)
end

function export_bottleneck_ne_certificate(dest, m::BottleneckRetentionMonoid)
    return export_bottleneck_ne_certificate(dest, m.ne_values; ploidy = m.ploidy)
end

# 8. Barber bipartite modularity null-model certificate (`bipartite-modularity-null/1`)
"""
    export_bipartite_modularity_certificate(dest, A, row_modules, col_modules)
    export_bipartite_modularity_certificate(dest, c::OpenBipartiteCospan, row_modules,
                                            col_modules; denominator_limit=10_000)

Verify and export an exact rational `"bipartite-modularity-null/1"` certificate certifying
Barber's (2007) bipartite modularity matrix null-model balance (`∑_j B_{ij} = 0`,
`∑_i B_{ij} = 0`, `∑_{i,j} B_{ij} = 0`), trivial single-module modularity `Q_B = 0`, and
exact modularity bounds `-1 ≤ Q_B ≤ 1` (by
`CategoricalEcologyProofs.Certificate.RawBipartiteModularityNull.accepts_sound`).
"""
function export_bipartite_modularity_certificate(
        dest,
        A::AbstractMatrix{<:Real},
        row_modules::AbstractVector{<:Integer},
        col_modules::AbstractVector{<:Integer}
    )
    R, C = size(A)
    (R > 0 && C > 0) ||
        throw(
        CertificateValidationError(
            BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA,
            "matrix A must be non-empty"
        )
    )
    (length(row_modules) == R && length(col_modules) == C) ||
        throw(
        CertificateValidationError(
            BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA,
            "module vector lengths ($(length(row_modules)), $(length(col_modules))) != ($R, $C)"
        )
    )
    rm = Int.(collect(row_modules))
    cm = Int.(collect(col_modules))
    (all(>=(0), rm) && all(>=(0), cm)) ||
        throw(
        CertificateValidationError(
            BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA,
            "module labels must be non-negative integers"
        )
    )
    M = [_to_exact_rat(A[i, j], "matrix") for i in 1:R, j in 1:C]
    all(>=(zero(Rational{BigInt})), M) ||
        throw(
        CertificateValidationError(
            BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA,
            "matrix entries must be non-negative"
        )
    )
    m = sum(M)
    m > zero(Rational{BigInt}) ||
        throw(
        CertificateValidationError(
            BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA,
            "total interaction weight m must be strictly positive"
        )
    )
    k = [sum(M[i, :]) for i in 1:R]
    d = [sum(M[:, j]) for j in 1:C]
    B = [M[i, j] - (k[i] * d[j]) / m for i in 1:R, j in 1:C]
    for i in 1:R
        sum(B[i, :]) == 0 ||
            throw(
            CertificateValidationError(
                BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA,
                "row $i Barber null-model sum is non-zero"
            )
        )
    end
    for j in 1:C
        sum(B[:, j]) == 0 ||
            throw(
            CertificateValidationError(
                BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA,
                "column $j Barber null-model sum is non-zero"
            )
        )
    end
    sum(B) == 0 ||
        throw(
        CertificateValidationError(
            BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA,
            "total Barber null-model sum is non-zero"
        )
    )
    acc = zero(Rational{BigInt})
    for i in 1:R, j in 1:C
        rm[i] == cm[j] && (acc += B[i, j])
    end
    Q_B = acc / m
    (-one(Rational{BigInt}) <= Q_B <= one(Rational{BigInt})) ||
        throw(
        CertificateValidationError(
            BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA,
            "modularity $Q_B outside [-1, 1]"
        )
    )
    payload = Dict(
        "schema" => BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA,
        "matrix" => [[_rat_str(M[i, j]) for j in 1:C] for i in 1:R],
        "row_modules" => rm,
        "col_modules" => cm,
        "total_weight" => _rat_str(m),
        "modularity" => _rat_str(Q_B)
    )
    return _write_cert_json(dest, payload)
end

function export_bipartite_modularity_certificate(
        dest,
        c::OpenBipartiteCospan,
        row_modules::AbstractVector{<:Integer},
        col_modules::AbstractVector{<:Integer};
        denominator_limit::Integer = 10_000
    )
    tol = 1.0 / Float64(denominator_limit)
    R, C = size(c.weights)
    M = Rational{BigInt}[
        rationalize(BigInt, c.weights[i, j]; tol = tol)
            for i in 1:R, j in 1:C
    ]
    return export_bipartite_modularity_certificate(dest, M, row_modules, col_modules)
end

# 9. Wave 7 provenance meet-semilattice & IVW pooling bound (`provenance-pooling-bound/1`)
"""
    export_provenance_pooling_certificate(dest, grades, effects, variances)
    export_provenance_pooling_certificate(dest, lat::ProvenanceGradeLattice,
                                          F::MetaPoolingFunctor; denominator_limit=10_000)

Verify and export an exact rational `"provenance-pooling-bound/1"` certificate jointly
witnessing:
1. **Bounded meet-semilattice provenance monotonicity**: `composite_grade = ⋀_i grades[i]`
   never upgrades any constituent grade and absorbs `:knowledge_gap`.
2. **Exact rational inverse-variance pooling convexity & contraction**: strictly positive
   study variances `variances[i] > 0` yield normalized weights `∑ w_i = 1`, pooled mean
   `min_i y_i ≤ μ̂ ≤ max_i y_i`, and contracted pooled variance `0 < V_pool ≤ variances[i]`
   for every study `i` (by `CategoricalEcologyProofs.Certificate.RawProvenancePooling.accepts_sound`).
"""
function export_provenance_pooling_certificate(
        dest,
        grades::AbstractVector{Symbol},
        effects::AbstractVector{<:Real},
        variances::AbstractVector{<:Real}
    )
    gvec = Symbol[]
    for g in grades
        g in _EVIDENCE_GRADE_ORDER ||
            throw(
            CertificateValidationError(
                PROVENANCE_POOLING_CERTIFICATE_SCHEMA,
                "invalid evidence grade :$g; expected one of $_EVIDENCE_GRADE_ORDER"
            )
        )
        push!(gvec, g)
    end
    comp_grade = meet_evidence_grade(gvec)
    comp_rank = _evidence_grade_rank(comp_grade)
    for g in gvec
        comp_rank <= _evidence_grade_rank(g) ||
            throw(
            CertificateValidationError(
                PROVENANCE_POOLING_CERTIFICATE_SCHEMA,
                "composite grade :$comp_grade exceeds constituent grade :$g"
            )
        )
    end
    if (:knowledge_gap in gvec) && (comp_grade !== :knowledge_gap)
        throw(
            CertificateValidationError(
                PROVENANCE_POOLING_CERTIFICATE_SCHEMA,
                "knowledge_gap absorption violated: got :$comp_grade"
            )
        )
    end

    k = length(effects)
    k >= 1 || throw(
        CertificateValidationError(
            PROVENANCE_POOLING_CERTIFICATE_SCHEMA,
            "effects must be non-empty"
        )
    )
    length(variances) == k ||
        throw(
        CertificateValidationError(
            PROVENANCE_POOLING_CERTIFICATE_SCHEMA,
            "variances length $(length(variances)) != $k"
        )
    )
    ys = [_to_exact_rat(x, "effects") for x in effects]
    vs = [_to_exact_rat(x, "variances") for x in variances]
    for (i, v) in enumerate(vs)
        v > zero(Rational{BigInt}) ||
            throw(
            CertificateValidationError(
                PROVENANCE_POOLING_CERTIFICATE_SCHEMA,
                "variances[$i] = $v must be strictly positive"
            )
        )
    end
    precs = Rational{BigInt}[one(Rational{BigInt}) / v for v in vs]
    tot_prec = sum(precs)
    ws = Rational{BigInt}[p / tot_prec for p in precs]
    mu = sum(ws[i] * ys[i] for i in 1:k)
    pvar = one(Rational{BigInt}) / tot_prec

    sum(ws) == one(Rational{BigInt}) ||
        throw(
        CertificateValidationError(
            PROVENANCE_POOLING_CERTIFICATE_SCHEMA,
            "IVW weights do not sum to 1"
        )
    )
    (minimum(ys) <= mu <= maximum(ys)) ||
        throw(
        CertificateValidationError(
            PROVENANCE_POOLING_CERTIFICATE_SCHEMA,
            "pooled mean $mu outside [$(minimum(ys)), $(maximum(ys))]"
        )
    )
    (pvar > zero(Rational{BigInt}) && all(v -> pvar <= v, vs)) ||
        throw(
        CertificateValidationError(
            PROVENANCE_POOLING_CERTIFICATE_SCHEMA,
            "pooled variance $pvar failed contraction bound against study variances"
        )
    )
    payload = Dict(
        "schema" => PROVENANCE_POOLING_CERTIFICATE_SCHEMA,
        "grades" => String[String(g) for g in gvec],
        "composite_grade" => String(comp_grade),
        "effects" => [_rat_str(y) for y in ys],
        "variances" => [_rat_str(v) for v in vs],
        "weights" => [_rat_str(w) for w in ws],
        "pooled_mean" => _rat_str(mu),
        "pooled_variance" => _rat_str(pvar)
    )
    return _write_cert_json(dest, payload)
end

function export_provenance_pooling_certificate(
        dest,
        lat::ProvenanceGradeLattice,
        F::MetaPoolingFunctor{T};
        denominator_limit::Integer = 10_000
    ) where {T <: Union{AbstractFloat, Rational}}
    if T <: Rational
        ys = Rational{BigInt}[Rational{BigInt}(y) for y in F.effects]
        vs = Rational{BigInt}[Rational{BigInt}(v) for v in F.variances]
        return export_provenance_pooling_certificate(dest, lat.grades, ys, vs)
    else
        tol = 1.0 / Float64(denominator_limit)
        ys = Rational{BigInt}[rationalize(BigInt, Float64(y); tol = tol) for y in F.effects]
        vs = Rational{BigInt}[
            max(Rational{BigInt}(1, denominator_limit), rationalize(BigInt, Float64(v); tol = tol))
                for v in F.variances
        ]
        return export_provenance_pooling_certificate(dest, lat.grades, ys, vs)
    end
end

# 10. Wave 8 conception-presheaf slippage & global-section certificate (`conception-slippage/1`)
"""
    export_conception_slippage_certificate(dest, scores, restrictions; claimed_max_slippage = nothing)
    export_conception_slippage_certificate(dest, P::ConceptionPresheaf;
                                           claimed_max_slippage = nothing,
                                           denominator_limit = 10_000)
    export_conception_slippage_certificate(P::ConceptionPresheaf;
                                           claimed_max_slippage = nothing,
                                           denominator_limit = 10_000)

Verify and export an exact rational `"conception-slippage/1"` certificate witnessing the
optimal-action subpresheaf, exact presence or absence of a conception-unanimous global
section `a* ∈ ⋂_c argmax_a U_c(a)`, and an exact rational upper/exact bound
`exact_max_slippage ≤ claimed_max_slippage` across all directed restriction morphisms
(paired with `CategoricalEcologyProofs.Certificate.RawConceptionSlippage.accepts_sound`).

The raw matrix overload strictly requires exact `Integer` or `Rational` entries in `scores`.
The `ConceptionPresheaf` overloads preserve exact `Rational{BigInt}` arithmetic directly
when `P` is exact, or rationalise floating-point scores using `denominator_limit` before
exact verification. Passing `dest = nothing` (or omitting `dest`) returns the JSON string.
"""
function export_conception_slippage_certificate(
        dest,
        scores::AbstractMatrix{<:Real},
        restrictions;
        claimed_max_slippage = nothing
    )
    n_c, n_a = size(scores)
    (n_c >= 1 && n_a >= 1) ||
        throw(
        CertificateValidationError(
            CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA,
            "scores matrix must be non-empty, got ($n_c, $n_a)"
        )
    )
    M = Matrix{Rational{BigInt}}(undef, n_c, n_a)
    for j in 1:n_a, i in 1:n_c
        M[i, j] = _to_exact_rat(scores[i, j], "scores")
    end

    r_pairs = Tuple{Int, Int}[]
    if restrictions === nothing
        for i in 1:n_c, j in 1:n_c
            i == j && continue
            push!(r_pairs, (i, j))
        end
    else
        for item in restrictions
            s_raw, d_raw = if item isa Pair
                (first(item), last(item))
            elseif item isa Tuple && length(item) == 2
                (item[1], item[2])
            else
                throw(
                    CertificateValidationError(
                        CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA,
                        "restriction entry must be a 2-tuple or Pair of integer indices"
                    )
                )
            end
            (s_raw isa Integer && d_raw isa Integer) ||
                throw(
                CertificateValidationError(
                    CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA,
                    "restriction indices must be integers"
                )
            )
            s = Int(s_raw)
            d = Int(d_raw)
            (1 <= s <= n_c && 1 <= d <= n_c) ||
                throw(
                CertificateValidationError(
                    CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA,
                    "restriction ($s, $d) out of range 1:$n_c"
                )
            )
            push!(r_pairs, (s, d))
        end
    end

    max_vals = Vector{Rational{BigInt}}(undef, n_c)
    opt1 = Vector{Vector{Int}}(undef, n_c)
    opt0 = Vector{Vector{Int}}(undef, n_c)
    for c in 1:n_c
        best = M[c, 1]
        for a in 2:n_a
            M[c, a] > best && (best = M[c, a])
        end
        max_vals[c] = best
        idxs1 = Int[]
        idxs0 = Int[]
        for a in 1:n_a
            if M[c, a] == best
                push!(idxs1, a)
                push!(idxs0, a - 1)
            end
        end
        opt1[c] = idxs1
        opt0[c] = idxs0
    end

    gs0::Union{Nothing, Int} = nothing
    for a in 1:n_a
        all_opt = true
        for c in 1:n_c
            if M[c, a] != max_vals[c]
                all_opt = false
                break
            end
        end
        if all_opt
            gs0 = a - 1
            break
        end
    end

    exact_max = zero(Rational{BigInt})
    for (s, d) in r_pairs
        md = max_vals[d]
        pair_slip = zero(Rational{BigInt})
        for a in opt1[s]
            gap = md - M[d, a]
            gap > pair_slip && (pair_slip = gap)
        end
        pair_slip > exact_max && (exact_max = pair_slip)
    end

    claimed = if claimed_max_slippage === nothing
        exact_max
    else
        _to_exact_rat(claimed_max_slippage, "claimed_max_slippage")
    end
    claimed >= exact_max ||
        throw(
        CertificateValidationError(
            CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA,
            "claimed_max_slippage ($claimed) < exact_max_slippage ($exact_max)"
        )
    )

    payload = Dict{String, Any}(
        "schema" => CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA,
        "scores" => [[_rat_str(M[i, j]) for j in 1:n_a] for i in 1:n_c],
        "restrictions" => [[s - 1, d - 1] for (s, d) in r_pairs],
        "optimal_actions" => opt0,
        "global_section" => gs0,
        "exact_max_slippage" => _rat_str(exact_max),
        "claimed_max_slippage" => _rat_str(claimed)
    )
    return _write_cert_json(dest, payload)
end

function export_conception_slippage_certificate(
        dest,
        P::ConceptionPresheaf{T};
        claimed_max_slippage = nothing,
        denominator_limit::Integer = 10_000
    ) where {T <: Real}
    if T <: Union{Integer, Rational}
        return export_conception_slippage_certificate(
            dest, P.scores, P.restrictions;
            claimed_max_slippage = claimed_max_slippage
        )
    else
        denominator_limit >= 1 ||
            throw(
            CertificateValidationError(
                CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA,
                "denominator_limit must be >= 1, got $denominator_limit"
            )
        )
        tol = 1.0 / Float64(denominator_limit)
        n_c, n_a = size(P.scores)
        M = Matrix{Rational{BigInt}}(undef, n_c, n_a)
        for j in 1:n_a, i in 1:n_c
            M[i, j] = rationalize(BigInt, Float64(P.scores[i, j]); tol = tol)
        end
        return export_conception_slippage_certificate(
            dest, M, P.restrictions;
            claimed_max_slippage = claimed_max_slippage
        )
    end
end

function export_conception_slippage_certificate(
        P::ConceptionPresheaf;
        claimed_max_slippage = nothing,
        denominator_limit::Integer = 10_000
    )
    return export_conception_slippage_certificate(
        nothing, P;
        claimed_max_slippage = claimed_max_slippage,
        denominator_limit = denominator_limit
    )
end

# 11. Wave 9 Boolean-to-Petri mass-action / BooleCube correspondence (`boolean-petri-correspondence/1`)
function _minterm_poly_rat(
        table::AbstractVector{Bool},
        x::Vector{Rational{BigInt}}
    )::Rational{BigInt}
    n = length(x)
    nrows = 1 << n
    acc = zero(Rational{BigInt})
    one_q = one(Rational{BigInt})
    @inbounds for mask in 0:(nrows - 1)
        table[mask + 1] || continue
        w = one_q
        for r in 1:n
            bit = ((mask >> (r - 1)) & 1) == 1
            w *= bit ? x[r] : (one_q - x[r])
        end
        acc += w
    end
    return acc
end

"""
    export_boolean_petri_certificate(dest, truth_tables, tau, test_state)
    export_boolean_petri_certificate(truth_tables, tau, test_state)
    export_boolean_petri_certificate(dest, bn, test_state; tau = ..., inputs = nothing)
    export_boolean_petri_certificate(bn, test_state; tau = ..., inputs = nothing)

Verify and export an exact rational `"boolean-petri-correspondence/1"` certificate witnessing
for a finite autonomous Boolean network on `1 ≤ n ≤ 8` variables (each `truth_tables[i]` of
length `2^n`, indexed by little-endian bitmask `0:(2^n - 1)`), exact positive relaxation
times `tau`, and exact rational test state `test_state ∈ [0, 1]^n`:

1. Exact complementary-place P-invariant preservation (`m_off + m_on` conserved on every
   minterm transition of the native [`PetriNet`](@ref));
2. Exact rational commutation identity
   `mass_action_minterm(test_state)[i] == boolecube_rhs(test_state)[i]` for every `i`;
3. Exact Boolean vertex fixed-point correspondence
   `B(b) == b ⟺ boolecube_rhs(b) == 0 ⟺ mass_action_minterm(b) == 0` across all `2^n`
   Boolean vertices (paired with
   `CategoricalEcologyProofs.Certificate.RawBooleanPetri.accepts_sound`).

The `BooleanNetwork` overloads require `using LogicalEcologicalNetworks`. Passing
`dest = nothing` (or omitting `dest`) returns the JSON string.
"""
function export_boolean_petri_certificate(
        dest,
        truth_tables::AbstractVector{<:AbstractVector{Bool}},
        tau::AbstractVector{<:Real},
        test_state::AbstractVector{<:Real}
    )
    n = length(truth_tables)
    (1 <= n <= 8) || throw(
        CertificateValidationError(
            BOOLEAN_PETRI_CERTIFICATE_SCHEMA,
            "require 1 <= n_vars <= 8 for exhaustive 2^n verification, got $n"
        )
    )
    nrows = 1 << n
    for (i, tbl) in enumerate(truth_tables)
        length(tbl) == nrows || throw(
            CertificateValidationError(
                BOOLEAN_PETRI_CERTIFICATE_SCHEMA,
                "truth_tables[$i] length ($(length(tbl))) != 2^$n ($nrows)"
            )
        )
    end
    length(tau) == n || throw(
        CertificateValidationError(
            BOOLEAN_PETRI_CERTIFICATE_SCHEMA,
            "tau length ($(length(tau))) != n_vars ($n)"
        )
    )
    length(test_state) == n || throw(
        CertificateValidationError(
            BOOLEAN_PETRI_CERTIFICATE_SCHEMA,
            "test_state length ($(length(test_state))) != n_vars ($n)"
        )
    )

    tau_q = Rational{BigInt}[_to_exact_rat(t, "tau") for t in tau]
    for (i, t) in enumerate(tau_q)
        t > zero(Rational{BigInt}) || throw(
            CertificateValidationError(
                BOOLEAN_PETRI_CERTIFICATE_SCHEMA,
                "tau[$i] = $t must be strictly positive"
            )
        )
    end
    x_q = Rational{BigInt}[_to_exact_rat(v, "test_state") for v in test_state]
    zero_q = zero(Rational{BigInt})
    one_q = one(Rational{BigInt})
    for (i, v) in enumerate(x_q)
        (zero_q <= v <= one_q) || throw(
            CertificateValidationError(
                BOOLEAN_PETRI_CERTIFICATE_SCHEMA,
                "test_state[$i] = $v must lie in [0, 1]"
            )
        )
    end

    # Construct the exact native complementary-place minterm PetriNet
    pn = PetriNet{Symbol}()
    for i in 1:n
        add_part!(pn, :S; sname = Symbol(:x, i, :_off))
        add_part!(pn, :S; sname = Symbol(:x, i, :_on))
    end
    rates = Rational{BigInt}[]
    for i in 1:n
        tbl = truth_tables[i]
        rate_i = one_q / tau_q[i]
        p_off = 2 * i - 1
        p_on = 2 * i
        for mask in 0:(nrows - 1)
            active = Bool(tbl[mask + 1])
            tid = add_part!(
                pn, :T;
                tname = Symbol(:x, i, active ? :_act_ : :_deact_, mask)
            )
            push!(rates, rate_i)
            if active
                add_part!(pn, :I; it = tid, is = p_off)
                add_part!(pn, :O; ot = tid, os = p_on)
            else
                add_part!(pn, :I; it = tid, is = p_on)
                add_part!(pn, :O; ot = tid, os = p_off)
            end
            for r in 1:n
                bit = ((mask >> (r - 1)) & 1) == 1
                cat_p = bit ? (2 * r) : (2 * r - 1)
                add_part!(pn, :I; it = tid, is = cat_p)
                add_part!(pn, :O; ot = tid, os = cat_p)
            end
        end
    end

    # 1. Verify complementary-place P-invariants exactly over Int
    for i in 1:n
        w = zeros(Int, 2 * n)
        w[2 * i - 1] = 1
        w[2 * i] = 1
        pinv_res = check_pinvariant(pn, w; atol = 0)
        pinv_res.all_pass || throw(
            CertificateValidationError(
                BOOLEAN_PETRI_CERTIFICATE_SCHEMA,
                "complementary P-invariant violated for variable $i"
            )
        )
    end

    # 2. Verify exact rational commutation mass_action_ode == boolecube_rhs at test_state
    f_ma = mass_action_ode(pn, rates)
    m_test = Vector{Rational{BigInt}}(undef, 2 * n)
    for i in 1:n
        m_test[2 * i - 1] = one_q - x_q[i]
        m_test[2 * i] = x_q[i]
    end
    dm_test = f_ma(m_test)
    petri_rhs = Rational{BigInt}[dm_test[2 * i] for i in 1:n]
    bc_rhs = Rational{BigInt}[
        (_minterm_poly_rat(truth_tables[i], x_q) - x_q[i]) / tau_q[i] for i in 1:n
    ]
    for i in 1:n
        dm_test[2 * i - 1] == -dm_test[2 * i] || throw(
            CertificateValidationError(
                BOOLEAN_PETRI_CERTIFICATE_SCHEMA,
                "complementary derivative balance failed at coordinate $i"
            )
        )
        petri_rhs[i] == bc_rhs[i] || throw(
            CertificateValidationError(
                BOOLEAN_PETRI_CERTIFICATE_SCHEMA,
                "mass-action/BooleCube mismatch at coordinate $i: $(petri_rhs[i]) != $(bc_rhs[i])"
            )
        )
    end

    # 3. Verify exact Boolean vertex fixed-point correspondence across all 2^n vertices
    fixed_points = Int[]
    v_state = Vector{Rational{BigInt}}(undef, n)
    v_mark = Vector{Rational{BigInt}}(undef, 2 * n)
    for mask in 0:(nrows - 1)
        is_fp = true
        for i in 1:n
            bit = ((mask >> (i - 1)) & 1) == 1
            v_state[i] = bit ? one_q : zero_q
            v_mark[2 * i - 1] = bit ? zero_q : one_q
            v_mark[2 * i] = bit ? one_q : zero_q
            if Bool(truth_tables[i][mask + 1]) != bit
                is_fp = false
            end
        end
        dm_v = f_ma(v_mark)
        ode_fp = all(i -> dm_v[2 * i] == zero_q, 1:n)
        bc_fp = all(
            i -> (_minterm_poly_rat(truth_tables[i], v_state) - v_state[i]) / tau_q[i] == zero_q,
            1:n
        )
        (is_fp == ode_fp && is_fp == bc_fp) || throw(
            CertificateValidationError(
                BOOLEAN_PETRI_CERTIFICATE_SCHEMA,
                "vertex fixed-point correspondence failed at mask $mask"
            )
        )
        is_fp && push!(fixed_points, mask)
    end

    payload = Dict{String, Any}(
        "schema" => BOOLEAN_PETRI_CERTIFICATE_SCHEMA,
        "n_vars" => n,
        "truth_tables" => [Bool[Bool(v) for v in tbl] for tbl in truth_tables],
        "tau" => [_rat_str(t) for t in tau_q],
        "test_state" => [_rat_str(v) for v in x_q],
        "petri_rhs" => [_rat_str(v) for v in petri_rhs],
        "boolecube_rhs" => [_rat_str(v) for v in bc_rhs],
        "fixed_points" => fixed_points
    )
    return _write_cert_json(dest, payload)
end

function export_boolean_petri_certificate(
        truth_tables::AbstractVector{<:AbstractVector{Bool}},
        tau::AbstractVector{<:Real},
        test_state::AbstractVector{<:Real}
    )
    return export_boolean_petri_certificate(nothing, truth_tables, tau, test_state)
end

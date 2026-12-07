using Test
using CategoricalEcology
using JSON

@testset "Exact Rational Lean 4 Certificate Exporters" begin
    lean_bin = joinpath(
        @__DIR__, "..", "proofs", ".lake", "build", "bin",
        "check_certificate"
    )
    has_lean_bin = isfile(lean_bin)

    function _check_roundtrip(json_str::String, tamper_fn::Function)
        p_ok = tempname() * ".json"
        p_bad = tempname() * ".json"
        write(p_ok, json_str)
        obj = JSON.parse(json_str)
        tamper_fn(obj)
        write(p_bad, JSON.json(obj))
        try
            if has_lean_bin
                @test success(Cmd([lean_bin, p_ok]))
                @test !success(ignorestatus(Cmd([lean_bin, p_bad])))
            end
        finally
            rm(p_ok; force = true)
            rm(p_bad; force = true)
        end
    end

    @testset "1. vcg-certificate/1" begin
        # 3 landowners: benefits [10, 8, 5], bids [4, 6, 7]
        # winners = [true, true, false], W* = 6 + 2 = 8
        # without_i_welfare = [2, 6, 8], payments = [4+6=10, 6+2=8, 0]
        txt = export_vcg_certificate(
            nothing,
            Rational{Int}[10 // 1, 8 // 1, 5 // 1],
            Rational{Int}[4 // 1, 6 // 1, 7 // 1],
            [true, true, false],
            Rational{Int}[10 // 1, 8 // 1, 0 // 1],
            Rational{Int}[2 // 1, 6 // 1, 8 // 1]
        )
        parsed = JSON.parse(txt)
        @test parsed["schema"] == VCG_CERTIFICATE_SCHEMA
        @test parsed["total_welfare"] == "8"
        _check_roundtrip(txt, d -> (d["payments"][1] = "99"))

        @test_throws CertificateValidationError export_vcg_certificate(
            nothing, [10 // 1],
            [4 // 1], [true],
            [5 // 1], [0 // 1]
        )
    end

    @testset "2. shapley-core-certificate/1" begin
        # Convex 3-player game: v(∅)=0, v({i})=1, v({i,j})=3, v({1,2,3})=6 => Shapley = [2, 2, 2] ∈ Core
        v = Rational{Int}[0 // 1, 1 // 1, 1 // 1, 3 // 1, 1 // 1, 3 // 1, 3 // 1, 6 // 1]
        phi = Rational{Int}[2 // 1, 2 // 1, 2 // 1]
        txt = export_shapley_core_certificate(nothing, 3, v, phi; require_core = true)
        parsed = JSON.parse(txt)
        @test parsed["schema"] == SHAPLEY_CORE_CERTIFICATE_SCHEMA
        @test parsed["in_core"] == true
        _check_roundtrip(txt, d -> (d["shapley"][1] = "3"))
        _check_roundtrip(txt, d -> (d["in_core"] = false))

        @test_throws CertificateValidationError export_shapley_core_certificate(
            nothing, 3,
            v,
            Rational{Int}[
                3 // 1,
                2 // 1,
                1 // 1,
            ]
        )
    end

    @testset "3. faith-pd-submodularity-certificate/1" begin
        txt = export_faith_pd_certificate(
            nothing,
            Rational{Int}[2 // 1, 3 // 1, 5 // 1, 7 // 1],
            [[1, 2], [1, 3], [4]],
            [1, 3], [2, 3]
        )
        parsed = JSON.parse(txt)
        @test parsed["schema"] == FAITH_PD_CERTIFICATE_SCHEMA
        @test parsed["pd_union"] == "17"
        @test parsed["pd_inter"] == "7"
        _check_roundtrip(txt, d -> (d["pd_union"] = "99"))
        _check_roundtrip(txt, d -> push!(d["set_a"], 99))
    end

    @testset "4. mtt-monotonicity-certificate/1" begin
        # 3-cell line: ignition at cell 1.
        # Before: 1->2 = 2, 2->3 = 3, 1->3 = 10 -> arrivals [0, 2, 5]
        # After fuel break: 1->2 = 4, 2->3 = 3, 1->3 = 10 -> arrivals [0, 4, 7]
        cb = Rational{Int}[
            0 // 1 2 // 1 10 // 1;
            5 // 1 0 // 1 3 // 1;
            9 // 1 4 // 1 0 // 1
        ]
        ca = Rational{Int}[
            0 // 1 4 // 1 10 // 1;
            5 // 1 0 // 1 3 // 1;
            9 // 1 4 // 1 0 // 1
        ]
        txt = export_mtt_monotonicity_certificate(
            nothing, cb, ca, [1],
            Rational{Int}[0 // 1, 2 // 1, 5 // 1],
            Rational{Int}[0 // 1, 4 // 1, 7 // 1]
        )
        parsed = JSON.parse(txt)
        @test parsed["schema"] == MTT_MONOTONICITY_CERTIFICATE_SCHEMA
        _check_roundtrip(txt, d -> (d["arrival_after"][2] = "1"))
        _check_roundtrip(txt, d -> (d["cost_after"][1][2] = "0"))

        @test_throws CertificateValidationError export_mtt_monotonicity_certificate(
            nothing,
            ca, cb,
            [1],
            Rational{Int}[
                0 // 1,
                4 // 1,
                7 // 1,
            ],
            Rational{Int}[
                0 // 1,
                2 // 1,
                5 // 1,
            ]
        )
    end

    @testset "5. pooling-bayesianity-certificate/1" begin
        experts = Rational{Int}[1 // 4 3 // 4; 2 // 3 1 // 3]
        exponents = [1, 2]
        likelihood = Rational{Int}[3 // 5, 2 // 5]
        txt = export_pooling_bayesianity_certificate(
            nothing, experts, exponents,
            likelihood
        )
        parsed = JSON.parse(txt)
        @test parsed["schema"] == POOLING_BAYESIANITY_CERTIFICATE_SCHEMA
        _check_roundtrip(txt, d -> (d["posterior"][1] = "1/2"))
    end

    @testset "6. blackwell-monitoring-certificate/1" begin
        # Fine: identity 2×2; Coarse: noisy occupancy channel; Garbling = Coarse
        F = Rational{Int}[1 // 1 0 // 1; 0 // 1 1 // 1]
        C = Rational{Int}[1 // 1 1 // 4; 0 // 1 3 // 4]
        G = C
        txt = export_blackwell_monitoring_certificate(nothing, F, C, G)
        parsed = JSON.parse(txt)
        @test parsed["schema"] == BLACKWELL_MONITORING_CERTIFICATE_SCHEMA
        _check_roundtrip(txt, d -> (d["coarse"][1][2] = "1/2"))

        @test_throws CertificateValidationError export_blackwell_monitoring_certificate(
            nothing,
            F,
            C,
            F
        )
    end

    @testset "7. bottleneck-ne-bound/1" begin
        nes = Rational{Int}[50 // 1, 10 // 1, 50 // 1]
        txt = export_bottleneck_ne_certificate(nothing, nes; ploidy = 2)
        parsed = JSON.parse(txt)
        @test parsed["schema"] == BOTTLENECK_NE_CERTIFICATE_SCHEMA
        @test parsed["ploidy"] == 2
        @test parsed["exact_retention"] == "186219/200000"
        @test parsed["harmonic_ne"] == "150/7"
        @test parsed["harmonic_retention_pow"] == "25153757/27000000"
        _check_roundtrip(txt, d -> (d["exact_retention"] = "99/100"))
        _check_roundtrip(txt, d -> (d["harmonic_ne"] = "20"))
        _check_roundtrip(txt, d -> (d["ne_values"][2] = "1/2"))

        # Export directly from BottleneckRetentionMonoid
        m = BottleneckRetentionMonoid(nes; ploidy = 2)
        txt_m = export_bottleneck_ne_certificate(nothing, m)
        @test JSON.parse(txt_m) == parsed

        # Invalid Ne <= 1/ploidy or floating-point input rejected before export
        @test_throws CertificateValidationError export_bottleneck_ne_certificate(
            nothing,
            Rational{Int}[1 // 2];
            ploidy = 2
        )
        @test_throws CertificateValidationError export_bottleneck_ne_certificate(
            nothing,
            [
                50.0,
                10.0,
            ];
            ploidy = 2
        )
    end

    @testset "8. bipartite-modularity-null/1" begin
        A = Rational{Int}[
            2 // 1 1 // 1 0 // 1;
            1 // 1 2 // 1 0 // 1;
            0 // 1 0 // 1 3 // 1
        ]
        txt = export_bipartite_modularity_certificate(nothing, A, [1, 1, 2], [1, 1, 2])
        parsed = JSON.parse(txt)
        @test parsed["schema"] == BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA
        @test parsed["total_weight"] == "9"
        @test parsed["modularity"] == "4/9"
        _check_roundtrip(txt, d -> (d["modularity"] = "5/9"))
        _check_roundtrip(txt, d -> (d["total_weight"] = "10"))
        _check_roundtrip(txt, d -> (d["matrix"][1][1] = "-1"))

        # Single-module partition certifies exact Q_B = 0
        txt_triv = export_bipartite_modularity_certificate(nothing, A, [1, 1, 1], [1, 1, 1])
        @test JSON.parse(txt_triv)["modularity"] == "0"
        _check_roundtrip(txt_triv, d -> (d["modularity"] = "1/9"))

        # Export from OpenBipartiteCospan
        c = open_bipartite_cospan(:mod_web, Float64.(A), [:p1, :p2, :p3], [:a1, :a2, :a3])
        txt_c = export_bipartite_modularity_certificate(nothing, c, [1, 1, 2], [1, 1, 2])
        @test JSON.parse(txt_c)["modularity"] == "4/9"

        # Invalid zero-weight or negative matrix rejected before export
        @test_throws CertificateValidationError export_bipartite_modularity_certificate(
            nothing,
            zeros(
                Int,
                2,
                2
            ),
            [
                1,
                1,
            ],
            [
                1,
                1,
            ]
        )
        @test_throws CertificateValidationError export_bipartite_modularity_certificate(
            nothing,
            Rational{Int}[
                -1 // 1 2 // 1;
                1 // 1 1 // 1
            ],
            [
                1,
                1,
            ],
            [
                1,
                1,
            ]
        )
    end

    @testset "9. provenance-pooling-bound/1" begin
        grades = [:empirical, :meta_analysis, :proxy_taxon]
        ys = Rational{Int}[1 // 2, 3 // 2, 5 // 2]
        vs = Rational{Int}[1 // 4, 1 // 2, 1 // 1]
        txt = export_provenance_pooling_certificate(nothing, grades, ys, vs)
        parsed = JSON.parse(txt)
        @test parsed["schema"] == PROVENANCE_POOLING_CERTIFICATE_SCHEMA
        @test parsed["composite_grade"] == "proxy_taxon"
        @test parsed["weights"] == ["4/7", "2/7", "1/7"]
        @test parsed["pooled_mean"] == "15/14"
        @test parsed["pooled_variance"] == "1/7"

        # Tamper grade upgrade, pooled mean, pooled variance, and weights
        _check_roundtrip(txt, d -> (d["composite_grade"] = "empirical"))
        _check_roundtrip(txt, d -> (d["pooled_mean"] = "2"))
        _check_roundtrip(txt, d -> (d["pooled_variance"] = "1/2"))
        _check_roundtrip(txt, d -> (d["weights"][1] = "5/7"))

        # Knowledge-gap absorption case
        txt_gap = export_provenance_pooling_certificate(
            nothing, [:empirical, :knowledge_gap, :meta_analysis], ys, vs
        )
        @test JSON.parse(txt_gap)["composite_grade"] == "knowledge_gap"
        _check_roundtrip(txt_gap, d -> (d["composite_grade"] = "meta_analysis"))

        # Export from (ProvenanceGradeLattice, MetaPoolingFunctor)
        lat = ProvenanceGradeLattice(grades)
        F_rat = meta_pooling_morphism(ys, vs)
        txt_fun = export_provenance_pooling_certificate(nothing, lat, F_rat)
        @test JSON.parse(txt_fun) == parsed

        # Invalid inputs rejected before export
        @test_throws CertificateValidationError export_provenance_pooling_certificate(
            nothing, [:bogus_grade], ys, vs
        )
        @test_throws CertificateValidationError export_provenance_pooling_certificate(
            nothing, grades, ys, Rational{Int}[0 // 1, 1 // 2, 1 // 1]
        )
        @test_throws CertificateValidationError export_provenance_pooling_certificate(
            nothing, grades, [0.5, 1.5, 2.5], [0.25, 0.5, 1.0]
        )
    end

    @testset "10. conception-slippage/1" begin
        # Conservation trolley problem: no global section, exact max slippage = 6
        P_trolley = conception_presheaf(
            [:taxonomic_richness, :simpson_evenness],
            [:site_a, :site_b],
            Rational{Int}[10 // 1 4 // 1; 2 // 1 8 // 1]
        )
        txt_trolley = export_conception_slippage_certificate(P_trolley)
        parsed_t = JSON.parse(txt_trolley)
        @test parsed_t["schema"] == CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA
        @test parsed_t["global_section"] === nothing
        @test parsed_t["exact_max_slippage"] == "6"
        @test parsed_t["claimed_max_slippage"] == "6"
        @test parsed_t["optimal_actions"] == [[0], [1]]

        # Tamper global_section, exact_max_slippage, claimed_max_slippage, optimal_actions
        _check_roundtrip(txt_trolley, d -> (d["global_section"] = 0))
        _check_roundtrip(txt_trolley, d -> (d["exact_max_slippage"] = "5"))
        _check_roundtrip(txt_trolley, d -> (d["exact_max_slippage"] = "7"))
        _check_roundtrip(txt_trolley, d -> (d["claimed_max_slippage"] = "5"))
        _check_roundtrip(txt_trolley, d -> (d["optimal_actions"] = [[0], [0]]))

        # Valid loose upper bound on claimed_max_slippage (8 >= 6)
        txt_bound = export_conception_slippage_certificate(
            nothing, P_trolley; claimed_max_slippage = 8 // 1
        )
        @test JSON.parse(txt_bound)["claimed_max_slippage"] == "8"
        _check_roundtrip(txt_bound, d -> (d["claimed_max_slippage"] = "5"))

        # Unanimous zero-slippage presheaf with global section at action 0
        P_unam = conception_presheaf(
            [:richness, :shannon, :simpson],
            [:site_north, :site_south],
            Rational{Int}[10 // 1 4 // 1; 9 // 1 3 // 1; 7 // 2 3 // 2];
            restrictions = [(1, 2), (2, 3)]
        )
        txt_unam = export_conception_slippage_certificate(nothing, P_unam)
        parsed_u = JSON.parse(txt_unam)
        @test parsed_u["schema"] == CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA
        @test parsed_u["global_section"] == 0
        @test parsed_u["exact_max_slippage"] == "0"
        @test parsed_u["claimed_max_slippage"] == "0"
        # False-negative global_section = null must be rejected by Lean!
        _check_roundtrip(txt_unam, d -> (d["global_section"] = nothing))
        _check_roundtrip(txt_unam, d -> (d["global_section"] = 1))

        # Floating-point ConceptionPresheaf rationalises cleanly and passes Lean
        P_flt = conception_presheaf(
            [:c1, :c2], [:a, :b], [1.5 0.5; 0.25 1.25]
        )
        txt_flt = export_conception_slippage_certificate(P_flt)
        @test JSON.parse(txt_flt)["exact_max_slippage"] == "1"
        _check_roundtrip(txt_flt, d -> (d["claimed_max_slippage"] = "1/2"))

        # Invalid inputs rejected before export
        @test_throws CertificateValidationError export_conception_slippage_certificate(
            nothing, P_trolley; claimed_max_slippage = 5 // 1
        )
        @test_throws CertificateValidationError export_conception_slippage_certificate(
            nothing, [1.5 0.5; 0.25 1.25], [(1, 2)]
        )
        @test_throws CertificateValidationError export_conception_slippage_certificate(
            nothing, Rational{Int}[1 // 1 2 // 1], [(1, 9)]
        )
    end

    @testset "11. boolean-petri-correspondence/1" begin
        # 3-variable incoherent feed-forward loop (Paulevé et al. 2020):
        # B1 = 1, B2 = x1, B3 = !x1 & x2
        # Bitmask ordering: bit 0 = x1, bit 1 = x2, bit 2 = x3
        t1 = fill(true, 8)
        t2 = Bool[((m >> 0) & 1) == 1 for m in 0:7]
        t3 = Bool[(((m >> 0) & 1) == 0) && (((m >> 1) & 1) == 1) for m in 0:7]
        txt = export_boolean_petri_certificate(
            nothing, [t1, t2, t3],
            Rational{Int}[1 // 1, 2 // 1, 3 // 1],
            Rational{Int}[1 // 4, 1 // 2, 2 // 3]
        )
        parsed = JSON.parse(txt)
        @test parsed["schema"] == BOOLEAN_PETRI_CERTIFICATE_SCHEMA
        @test parsed["n_vars"] == 3
        @test parsed["fixed_points"] == [3]  # (x1=1, x2=1, x3=0) => mask 0b011 = 3
        @test parsed["petri_rhs"] == parsed["boolecube_rhs"]
        _check_roundtrip(txt, d -> (d["petri_rhs"][1] = "0"))
        _check_roundtrip(txt, d -> (d["fixed_points"] = [0, 3]))
        _check_roundtrip(txt, d -> (d["boolecube_rhs"][3] = "0"))
    end
end

using Test
using CategoricalEcology
using JSON

@testset "Exact Rational Lean 4 Certificate Exporters" begin
    lean_bin = joinpath(@__DIR__, "..", "proofs", ".lake", "build", "bin",
                        "check_certificate")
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
            rm(p_ok; force=true)
            rm(p_bad; force=true)
        end
    end

    @testset "1. vcg-certificate/1" begin
        # 3 landowners: benefits [10, 8, 5], bids [4, 6, 7]
        # winners = [true, true, false], W* = 6 + 2 = 8
        # without_i_welfare = [2, 6, 8], payments = [4+6=10, 6+2=8, 0]
        txt = export_vcg_certificate(nothing,
                                     Rational{Int}[10 // 1, 8 // 1, 5 // 1],
                                     Rational{Int}[4 // 1, 6 // 1, 7 // 1],
                                     [true, true, false],
                                     Rational{Int}[10 // 1, 8 // 1, 0 // 1],
                                     Rational{Int}[2 // 1, 6 // 1, 8 // 1])
        parsed = JSON.parse(txt)
        @test parsed["schema"] == VCG_CERTIFICATE_SCHEMA
        @test parsed["total_welfare"] == "8"
        _check_roundtrip(txt, d -> (d["payments"][1] = "99"))

        @test_throws CertificateValidationError export_vcg_certificate(nothing, [10 // 1],
                                                                       [4 // 1], [true],
                                                                       [5 // 1], [0 // 1])
    end

    @testset "2. shapley-core-certificate/1" begin
        # Convex 3-player game: v(∅)=0, v({i})=1, v({i,j})=3, v({1,2,3})=6 => Shapley = [2, 2, 2] ∈ Core
        v = Rational{Int}[0 // 1, 1 // 1, 1 // 1, 3 // 1, 1 // 1, 3 // 1, 3 // 1, 6 // 1]
        phi = Rational{Int}[2 // 1, 2 // 1, 2 // 1]
        txt = export_shapley_core_certificate(nothing, 3, v, phi; require_core=true)
        parsed = JSON.parse(txt)
        @test parsed["schema"] == SHAPLEY_CORE_CERTIFICATE_SCHEMA
        @test parsed["in_core"] == true
        _check_roundtrip(txt, d -> (d["shapley"][1] = "3"))
        _check_roundtrip(txt, d -> (d["in_core"] = false))

        @test_throws CertificateValidationError export_shapley_core_certificate(nothing, 3,
                                                                                v,
                                                                                Rational{Int}[3 // 1,
                                                                                              2 // 1,
                                                                                              1 // 1])
    end

    @testset "3. faith-pd-submodularity-certificate/1" begin
        txt = export_faith_pd_certificate(nothing,
                                          Rational{Int}[2 // 1, 3 // 1, 5 // 1, 7 // 1],
                                          [[1, 2], [1, 3], [4]],
                                          [1, 3], [2, 3])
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
        cb = Rational{Int}[0//1 2//1 10//1;
                           5//1 0//1 3//1;
                           9//1 4//1 0//1]
        ca = Rational{Int}[0//1 4//1 10//1;
                           5//1 0//1 3//1;
                           9//1 4//1 0//1]
        txt = export_mtt_monotonicity_certificate(nothing, cb, ca, [1],
                                                  Rational{Int}[0 // 1, 2 // 1, 5 // 1],
                                                  Rational{Int}[0 // 1, 4 // 1, 7 // 1])
        parsed = JSON.parse(txt)
        @test parsed["schema"] == MTT_MONOTONICITY_CERTIFICATE_SCHEMA
        _check_roundtrip(txt, d -> (d["arrival_after"][2] = "1"))
        _check_roundtrip(txt, d -> (d["cost_after"][1][2] = "0"))

        @test_throws CertificateValidationError export_mtt_monotonicity_certificate(nothing,
                                                                                    ca, cb,
                                                                                    [1],
                                                                                    Rational{Int}[0 // 1,
                                                                                                  4 // 1,
                                                                                                  7 // 1],
                                                                                    Rational{Int}[0 // 1,
                                                                                                  2 // 1,
                                                                                                  5 // 1])
    end

    @testset "5. pooling-bayesianity-certificate/1" begin
        experts = Rational{Int}[1//4 3//4; 2//3 1//3]
        exponents = [1, 2]
        likelihood = Rational{Int}[3 // 5, 2 // 5]
        txt = export_pooling_bayesianity_certificate(nothing, experts, exponents,
                                                     likelihood)
        parsed = JSON.parse(txt)
        @test parsed["schema"] == POOLING_BAYESIANITY_CERTIFICATE_SCHEMA
        _check_roundtrip(txt, d -> (d["posterior"][1] = "1/2"))
    end

    @testset "6. blackwell-monitoring-certificate/1" begin
        # Fine: identity 2×2; Coarse: noisy occupancy channel; Garbling = Coarse
        F = Rational{Int}[1//1 0//1; 0//1 1//1]
        C = Rational{Int}[1//1 1//4; 0//1 3//4]
        G = C
        txt = export_blackwell_monitoring_certificate(nothing, F, C, G)
        parsed = JSON.parse(txt)
        @test parsed["schema"] == BLACKWELL_MONITORING_CERTIFICATE_SCHEMA
        _check_roundtrip(txt, d -> (d["coarse"][1][2] = "1/2"))

        @test_throws CertificateValidationError export_blackwell_monitoring_certificate(nothing,
                                                                                        F,
                                                                                        C,
                                                                                        F)
    end

    @testset "7. bottleneck-ne-bound/1" begin
        nes = Rational{Int}[50 // 1, 10 // 1, 50 // 1]
        txt = export_bottleneck_ne_certificate(nothing, nes; ploidy=2)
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
        m = BottleneckRetentionMonoid(nes; ploidy=2)
        txt_m = export_bottleneck_ne_certificate(nothing, m)
        @test JSON.parse(txt_m) == parsed

        # Invalid Ne <= 1/ploidy or floating-point input rejected before export
        @test_throws CertificateValidationError export_bottleneck_ne_certificate(nothing,
                                                                                 Rational{Int}[1 // 2];
                                                                                 ploidy=2)
        @test_throws CertificateValidationError export_bottleneck_ne_certificate(nothing,
                                                                                 [50.0,
                                                                                  10.0];
                                                                                 ploidy=2)
    end

    @testset "8. bipartite-modularity-null/1" begin
        A = Rational{Int}[2//1 1//1 0//1;
                          1//1 2//1 0//1;
                          0//1 0//1 3//1]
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
        @test_throws CertificateValidationError export_bipartite_modularity_certificate(nothing,
                                                                                        zeros(Int,
                                                                                              2,
                                                                                              2),
                                                                                        [1,
                                                                                         1],
                                                                                        [1,
                                                                                         1])
        @test_throws CertificateValidationError export_bipartite_modularity_certificate(nothing,
                                                                                        Rational{Int}[-1//1 2//1;
                                                                                                      1//1 1//1],
                                                                                        [1,
                                                                                         1],
                                                                                        [1,
                                                                                         1])
    end
end

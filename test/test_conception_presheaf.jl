using Test
using CategoricalEcology
using LinearAlgebra

@testset "Conception Presheaves, Conceptual Slippage & Global Sections (Wave 8)" begin
    @testset "Exact rational conservation trolley problem (no global section)" begin
        scores = Rational{Int}[10 // 1 4 // 1; 2 // 1 8 // 1]
        P = conception_presheaf(
            [:taxonomic_richness, :simpson_evenness],
            [:site_a, :site_b],
            scores;
            layers = [:representational, :representational],
            name = :conservation_trolley
        )
        @test P isa ConceptionPresheaf{Rational{Int}}
        @test size(P) == (2, 2)
        @test length(P) == 2
        @test P.restrictions == [(1, 2), (2, 1)]
        @test occursin("ConceptionPresheaf", sprint(show, P))

        opt = optimal_subpresheaf(P)
        @test opt == [[:site_a], [:site_b]]
        @test isempty(conception_global_sections(P))

        rep = check_conceptual_slippage(P)
        @test rep isa ConceptualSlippageReport{Rational{Int}}
        @test !rep.all_pass
        @test rep.max_slippage == 6 // 1
        @test rep.slippage_matrix == Rational{Int}[0 // 1 6 // 1; 6 // 1 0 // 1]
        @test rep.slipping_pairs == [
            (:taxonomic_richness, :simpson_evenness),
            (:simpson_evenness, :taxonomic_richness),
        ]
        @test isempty(rep.global_sections)
        @test occursin("ConceptualSlippageReport", sprint(show, rep))
    end

    @testset "Unanimous global section & zero conceptual slippage" begin
        scores = Rational{BigInt}[12 // 1 5 // 1 3 // 1; 9 // 1 4 // 1 2 // 1; 7 // 2 3 // 2 1 // 2]
        P = conception_presheaf(
            [:richness, :shannon, :simpson],
            [:reserve_north, :reserve_central, :reserve_south],
            scores;
            layers = [:representational, :representational, :representational],
            restrictions = [:richness => :shannon, (:shannon, :simpson)]
        )
        @test P isa ConceptionPresheaf{Rational{BigInt}}
        @test P.restrictions == [(1, 2), (2, 3)]
        @test optimal_subpresheaf(P) == [[:reserve_north], [:reserve_north], [:reserve_north]]
        @test conception_global_sections(P) == [:reserve_north]

        rep = check_conceptual_slippage(P)
        @test rep isa ConceptualSlippageReport{Rational{BigInt}}
        @test rep.all_pass
        @test rep.max_slippage == 0 // 1
        @test isempty(rep.slipping_pairs)
        @test rep.global_sections == [:reserve_north]
        @test all(iszero, rep.slippage_matrix)
    end

    @testset "Ties, asymmetric directed slippage & monotone representational transforms" begin
        # Conception 1 ties on :a and :b; conception 2 strictly prefers :a.
        # Global section :a exists, yet Δ_{1 → 2} = 4 while Δ_{2 → 1} = 0!
        P_tie = conception_presheaf(
            [:coarse_richness, :refined_shannon],
            [:a, :b],
            [5 5; 5 1];
            restrictions = [(1, 2), (2, 1)]
        )
        @test P_tie isa ConceptionPresheaf{Int}
        @test optimal_subpresheaf(P_tie) == [[:a, :b], [:a]]
        @test conception_global_sections(P_tie) == [:a]

        rep_both = check_conceptual_slippage(P_tie)
        @test !rep_both.all_pass
        @test rep_both.slippage_matrix == [0 4; 0 0]
        @test rep_both.max_slippage == 4
        @test rep_both.slipping_pairs == [(:coarse_richness, :refined_shannon)]
        @test rep_both.global_sections == [:a]

        # Auditing only the direction refined -> coarse has zero slippage!
        P_rev = conception_presheaf(
            [:coarse_richness, :refined_shannon],
            [:a, :b],
            [5 5; 5 1];
            restrictions = [(:refined_shannon, :coarse_richness)]
        )
        rep_rev = check_conceptual_slippage(P_rev)
        @test rep_rev.all_pass
        @test rep_rev.max_slippage == 0
        @test isempty(rep_rev.slipping_pairs)

        # Strictly monotone transformation f(x) = exp(x / 5) preserves argmax and gives 0 slippage
        u1 = [1.0, 4.0, 2.5]
        u2 = exp.(u1 ./ 5.0)
        P_mono = conception_presheaf(
            [:entropy, :hill_effective],
            [:site_1, :site_2, :site_3],
            vcat(permutedims(u1), permutedims(u2));
            layers = [:representational, :representational]
        )
        rep_mono = check_conceptual_slippage(P_mono)
        @test rep_mono.all_pass
        @test rep_mono.max_slippage <= 1.0e-12
        @test rep_mono.global_sections == [:site_2]
    end

    @testset "Action-transformation / coarsening naturality check (2-arg)" begin
        P = conception_presheaf(
            [:richness, :simpson],
            [:site_a, :site_b],
            Rational{Int}[10 // 1 4 // 1; 2 // 1 8 // 1]
        )
        # Identity transform reproduces exact slippage
        rep_id = check_conceptual_slippage(P, Rational{Int}[1 // 1 0 // 1; 0 // 1 1 // 1])
        @test rep_id isa ConceptualSlippageReport{Rational{BigInt}}
        @test !rep_id.all_pass
        @test rep_id.max_slippage == 6 // 1
        @test rep_id.actions == [:site_a, :site_b]

        # Stochastic coarsening into a single 50/50 joint reserve collapses slippage to 0
        T_coarse = reshape(Rational{Int}[1 // 2, 1 // 2], 2, 1)
        rep_coarse = check_conceptual_slippage(P, T_coarse; action_names = [:joint_reserve])
        @test rep_coarse isa ConceptualSlippageReport{Rational{BigInt}}
        @test rep_coarse.all_pass
        @test rep_coarse.max_slippage == 0 // 1
        @test rep_coarse.global_sections == [:joint_reserve]

        # Adding a 50/50 hedging action reduces worst-case trolley slippage against pure alternatives
        T_mix = Rational{Int}[1 // 1 0 // 1 1 // 2; 0 // 1 1 // 1 1 // 2]
        rep_mix = check_conceptual_slippage(P, T_mix; action_names = [:a, :b, :hedge])
        @test rep_mix isa ConceptualSlippageReport{Rational{BigInt}}
        @test !rep_mix.all_pass
        @test rep_mix.max_slippage == 6 // 1
        @test rep_mix.actions == [:a, :b, :hedge]

        # Floating-point transform works cleanly
        rep_flt = check_conceptual_slippage(P, [0.5 0.5; 0.5 0.5])
        @test rep_flt isa ConceptualSlippageReport{Float64}
        @test rep_flt.all_pass
        @test rep_flt.max_slippage ≈ 0.0 atol = 1.0e-12
    end

    @testset "Single-conception trivial presheaf & convex stability check" begin
        P1 = conception_presheaf([:only_c], [:x, :y], [3 7])
        @test isempty(P1.restrictions)
        rep1 = check_conceptual_slippage(P1)
        @test rep1.all_pass
        @test rep1.max_slippage == 0
        @test rep1.global_sections == [:y]

        # Convex combination of conceptions preserves any global section
        scores = Rational{Int}[8 // 1 5 // 1 2 // 1; 9 // 1 4 // 1 6 // 1]
        P_gs = conception_presheaf([:c1, :c2], [:a1, :a2, :a3], scores)
        @test conception_global_sections(P_gs) == [:a1]
        for lam in (0 // 1, 1 // 4, 1 // 2, 3 // 4, 1 // 1)
            blended = lam .* scores[1, :] .+ (1 - lam) .* scores[2, :]
            @test argmax(blended) == 1
        end
    end

    @testset "Validation errors & unloaded extension stubs" begin
        @test_throws ArgumentError conception_presheaf(Symbol[], [:a], zeros(0, 1))
        @test_throws ArgumentError conception_presheaf([:c], Symbol[], zeros(1, 0))
        @test_throws ArgumentError conception_presheaf([:c, :c], [:a], [1; 2;;])
        @test_throws ArgumentError conception_presheaf([:c], [:a, :a], [1 2])
        @test_throws ArgumentError conception_presheaf([:c], [:a, :b], [1 2; 3 4])
        @test_throws ArgumentError conception_presheaf([:c1, :c2], [:a], [1; 2;;]; layers = [:substantive])
        @test_throws ArgumentError conception_presheaf([:c], [:a], [NaN;;])
        @test_throws ArgumentError conception_presheaf([:c1, :c2], [:a], [1; 2;;]; restrictions = [(1, 9)])
        @test_throws ArgumentError conception_presheaf([:c1, :c2], [:a], [1; 2;;]; restrictions = [(:c1, :missing)])

        P = conception_presheaf([:c1, :c2], [:a, :b], [1 2; 3 4])
        @test_throws ArgumentError optimal_subpresheaf(P; atol = -1.0)
        @test_throws ArgumentError check_conceptual_slippage(P, [1.0 0.0; 0.0 1.0; 0.0 0.0])
        @test_throws ArgumentError check_conceptual_slippage(P, [NaN 0.0; 0.0 1.0])
        @test_throws ArgumentError check_conceptual_slippage(P, [1 0; 0 1]; action_names = [:only_one])

        # Unloaded weakdep extensions raise MissingEcologyExtensionError
        @test_throws MissingEcologyExtensionError conception_presheaf(:not_a_dashboard)
        @test_throws MissingEcologyExtensionError commitment_presheaf_audit(:not_a_ledger, P)
    end
end

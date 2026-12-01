using Test
using CategoricalEcology
using ResilienceCore

@testset "Polymatroids & Compositional Ecological Pipelines" begin
    @testset "PolymatroidFunctor exact rational submodularity" begin
        # Rooted binary tree: root --(2)--> internal --(3)--> t1, internal --(5)--> t2; root --(7)--> t3
        P = PolymatroidFunctor([:t1, :t2, :t3],
                               [:e_int, :e_t1, :e_t2, :e_t3],
                               Rational{Int}[2 // 1, 3 // 1, 5 // 1, 7 // 1],
                               [[1, 2], [1, 3], [4]];
                               name=:toy_phylo)
        @test polymatroid_rank(P, Symbol[]) == 0 // 1
        @test polymatroid_rank(P, [:t1]) == 5 // 1
        @test polymatroid_rank(P, [:t1, :t2]) == 10 // 1
        @test polymatroid_rank(P, [:t1, :t2, :t3]) == 17 // 1

        # Submodularity on overlapping subsets {t1, t3} and {t2, t3}
        res = check_submodularity(P, [:t1, :t3], [:t2, :t3])
        @test res.submodular
        @test res.all_pass isa Bool
        @test res.all_pass
        @test res.slack == 2 // 1 # shared internal branch e_int
    end

    @testset "EcologicalPipeline associative coarsening bounds" begin
        b1 = ResilienceCore.coarsening_bound(:field_survey, :monitoring_channel, 0.05;
                                             metric=:tv)
        b2 = ResilienceCore.coarsening_bound(:monitoring_channel, :sdm_coarse, 0.08;
                                             metric=:tv)
        b3 = ResilienceCore.coarsening_bound(:sdm_coarse, :reserve_plan, 0.02; metric=:tv)
        p1 = EcologicalPipeline(:stage_ab, [:monitoring, :sdm], [b1, b2])
        p2 = EcologicalPipeline(:stage_c, [:reserve], [b3])
        pc = compose(p1, p2)
        @test pc.stages == [:monitoring, :sdm, :reserve]
        @test total_pipeline_error(pc) ≈ compose_coarsening_bounds([b1, b2, b3]).error_bound atol = 1e-12
        @test total_pipeline_error(pc) ≈ 0.15 atol = 1e-12
    end

    @testset "BottleneckRetentionMonoid & DirectionalAdaptiveFunctor" begin
        # Exact rational monoidal identity & concatenation law
        e = munit(BottleneckRetentionMonoid{Rational{Int}}; ploidy=2)
        @test isempty(e)
        @test cumulative_retention(e) == 1 // 1

        m1 = BottleneckRetentionMonoid(Rational{Int}[50 // 1, 10 // 1]; ploidy=2,
                                       name=:phase1)
        m2 = BottleneckRetentionMonoid(Rational{Int}[50 // 1]; ploidy=2, name=:phase2)
        mc = compose(m1, m2)
        @test mc.ne_values == CategoricalEcology.:(⋅)(m1, m2).ne_values
        @test cumulative_retention(mc) ==
              cumulative_retention(m1) * cumulative_retention(m2)
        @test cumulative_retention(mc) == 186219 // 200000
        @test harmonic_effective_size(mc) == 150 // 7

        bnd = check_bottleneck_bound(mc)
        @test bnd.retention_bound_holds
        @test bnd.ne_bound_holds
        @test bnd.all_pass isa Bool
        @test bnd.all_pass
        @test bnd.exact_retention < bnd.harmonic_retention_pow
        @test bnd.exact_ne < Float64(bnd.harmonic_ne)

        # Ploidy mismatch throws CospanInterfaceError; invalid Ne <= 1/ploidy throws ArgumentError
        m_hap = BottleneckRetentionMonoid([20.0]; ploidy=1)
        @test_throws CospanInterfaceError compose(m1, m_hap)
        @test_throws ArgumentError BottleneckRetentionMonoid([0.5]; ploidy=2)

        # DirectionalAdaptiveFunctor quadratic form, scaling, Loewner drift & scalar drift
        G_rat = Rational{Int}[4//1 1//1; 1//1 3//1]
        beta_rat = Rational{Int}[2 // 1, -1 // 1]
        F = as_adaptive_functor(G_rat, beta_rat; trait_names=[:size, :phenology],
                                environment=:warm)
        @test directional_adaptive_variance(F) == 15 // 1 # 4*4 + 2*1*(-2) + 3*1 = 15
        @test directional_adaptive_variance(G_rat, 3 .* beta_rat) == 9 * (15 // 1)

        # Isotropic scalar drift G' = (9/10) G gives exact direction-independent ratio 9/10
        F_scalar = as_adaptive_functor((9 // 10) .* G_rat, beta_rat;
                                       trait_names=[:size, :phenology], environment=:warm)
        ld_scalar = check_loewner_drift(F, F_scalar)
        @test ld_scalar.loewner_psd
        @test ld_scalar.adaptive_monotone
        @test ld_scalar.is_scalar_drift
        @test ld_scalar.all_pass isa Bool
        @test ld_scalar.all_pass
        @test ld_scalar.retention_ratio ≈ 0.9 atol = 1e-12

        # Anisotropic Loewner shrinkage G' = G - [1 0; 0 0]
        F_aniso = as_adaptive_functor(Rational{Int}[3//1 1//1; 1//1 3//1], beta_rat)
        ld_aniso = check_loewner_drift(F, F_aniso)
        @test ld_aniso.loewner_psd
        @test ld_aniso.adaptive_monotone
        @test !ld_aniso.is_scalar_drift
        @test ld_aniso.all_pass isa Bool
        @test ld_aniso.all_pass
        @test ld_aniso.adaptive_variance_after == 11 // 1

        # Expansion violates Loewner shrinkage -> all_pass == false
        F_expand = as_adaptive_functor(2 .* G_rat, beta_rat)
        ld_expand = check_loewner_drift(F, F_expand)
        @test !ld_expand.loewner_psd
        @test !ld_expand.adaptive_monotone
        @test ld_expand.all_pass isa Bool
        @test !ld_expand.all_pass
    end

    @testset "MissingEcologyExtensionError on unloaded extensions" begin
        @test_throws MissingEcologyExtensionError as_polymatroid(:not_a_tree)
        @test_throws MissingEcologyExtensionError as_spatial_presheaf(:not_a_grid)
        @test_throws MissingEcologyExtensionError check_presheaf_naturality(SpatialPresheaf(nothing,
                                                                                            :stub),
                                                                            nothing,
                                                                            (0.0, 1.0),
                                                                            (0.0, 1.0);
                                                                            scale=:response)
        @test_throws MissingEcologyExtensionError check_presheaf_naturality(SpatialPresheaf(nothing,
                                                                                            :stub),
                                                                            nothing,
                                                                            (0.0, 1.0),
                                                                            (0.0, 1.0);
                                                                            type=:response)
        @test_throws ArgumentError CategoricalEcology._resolve_presheaf_scale(:response,
                                                                              :link)
        @test CategoricalEcology._resolve_presheaf_scale(nothing, nothing) === :response
        @test CategoricalEcology._resolve_presheaf_scale(:link, nothing) === :link
        @test CategoricalEcology._resolve_presheaf_scale(nothing, :link) === :link
        @test CategoricalEcology._resolve_presheaf_scale(:link, :link) === :link
        @test_throws MissingEcologyExtensionError as_belief_coalgebra(:not_an_mdp)
        @test_throws MissingEcologyExtensionError closure_operator(:not_a_dem)
        @test_throws MissingEcologyExtensionError leontief_morphism(:not_a_flow)
        @test_throws MissingEcologyExtensionError open_bipartite_cospan(:not_a_bipartite_net)
        @test_throws MissingEcologyExtensionError mutualistic_feasibility_cone(:not_a_model)
        @test_throws MissingEcologyExtensionError bottleneck_monoid(:not_a_bottleneck)
        @test_throws MissingEcologyExtensionError as_adaptive_functor(:not_a_g_spec)
    end
end

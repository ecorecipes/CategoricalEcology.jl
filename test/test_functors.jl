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

    @testset "MissingEcologyExtensionError on unloaded extensions" begin
        @test_throws MissingEcologyExtensionError as_polymatroid(:not_a_tree)
        @test_throws MissingEcologyExtensionError as_spatial_presheaf(:not_a_grid)
        @test_throws MissingEcologyExtensionError as_belief_coalgebra(:not_an_mdp)
        @test_throws MissingEcologyExtensionError closure_operator(:not_a_dem)
        @test_throws MissingEcologyExtensionError leontief_morphism(:not_a_flow)
    end
end

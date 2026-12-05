using Test
using CategoricalEcology
using ResilienceCore

@testset "Polymatroids & Compositional Ecological Pipelines" begin
    @testset "PolymatroidFunctor exact rational submodularity" begin
        # Rooted binary tree: root --(2)--> internal --(3)--> t1, internal --(5)--> t2; root --(7)--> t3
        P = PolymatroidFunctor(
            [:t1, :t2, :t3],
            [:e_int, :e_t1, :e_t2, :e_t3],
            Rational{Int}[2 // 1, 3 // 1, 5 // 1, 7 // 1],
            [[1, 2], [1, 3], [4]];
            name = :toy_phylo
        )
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
        b1 = ResilienceCore.coarsening_bound(
            :field_survey, :monitoring_channel, 0.05;
            metric = :tv
        )
        b2 = ResilienceCore.coarsening_bound(
            :monitoring_channel, :sdm_coarse, 0.08;
            metric = :tv
        )
        b3 = ResilienceCore.coarsening_bound(:sdm_coarse, :reserve_plan, 0.02; metric = :tv)
        p1 = EcologicalPipeline(:stage_ab, [:monitoring, :sdm], [b1, b2])
        p2 = EcologicalPipeline(:stage_c, [:reserve], [b3])
        pc = compose(p1, p2)
        @test pc.stages == [:monitoring, :sdm, :reserve]
        @test total_pipeline_error(pc) ≈ compose_coarsening_bounds([b1, b2, b3]).error_bound atol = 1.0e-12
        @test total_pipeline_error(pc) ≈ 0.15 atol = 1.0e-12
    end

    @testset "BottleneckRetentionMonoid & DirectionalAdaptiveFunctor" begin
        # Exact rational monoidal identity & concatenation law
        e = munit(BottleneckRetentionMonoid{Rational{Int}}; ploidy = 2)
        @test isempty(e)
        @test cumulative_retention(e) == 1 // 1

        m1 = BottleneckRetentionMonoid(
            Rational{Int}[50 // 1, 10 // 1]; ploidy = 2,
            name = :phase1
        )
        m2 = BottleneckRetentionMonoid(Rational{Int}[50 // 1]; ploidy = 2, name = :phase2)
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
        m_hap = BottleneckRetentionMonoid([20.0]; ploidy = 1)
        @test_throws CospanInterfaceError compose(m1, m_hap)
        @test_throws ArgumentError BottleneckRetentionMonoid([0.5]; ploidy = 2)

        # DirectionalAdaptiveFunctor quadratic form, scaling, Loewner drift & scalar drift
        G_rat = Rational{Int}[4 // 1 1 // 1; 1 // 1 3 // 1]
        beta_rat = Rational{Int}[2 // 1, -1 // 1]
        F = as_adaptive_functor(
            G_rat, beta_rat; trait_names = [:size, :phenology],
            environment = :warm
        )
        @test directional_adaptive_variance(F) == 15 // 1 # 4*4 + 2*1*(-2) + 3*1 = 15
        @test directional_adaptive_variance(G_rat, 3 .* beta_rat) == 9 * (15 // 1)

        # Isotropic scalar drift G' = (9/10) G gives exact direction-independent ratio 9/10
        F_scalar = as_adaptive_functor(
            (9 // 10) .* G_rat, beta_rat;
            trait_names = [:size, :phenology], environment = :warm
        )
        ld_scalar = check_loewner_drift(F, F_scalar)
        @test ld_scalar.loewner_psd
        @test ld_scalar.adaptive_monotone
        @test ld_scalar.is_scalar_drift
        @test ld_scalar.all_pass isa Bool
        @test ld_scalar.all_pass
        @test ld_scalar.retention_ratio ≈ 0.9 atol = 1.0e-12

        # Anisotropic Loewner shrinkage G' = G - [1 0; 0 0]
        F_aniso = as_adaptive_functor(Rational{Int}[3 // 1 1 // 1; 1 // 1 3 // 1], beta_rat)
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
        @test_throws MissingEcologyExtensionError check_presheaf_naturality(
            SpatialPresheaf(
                nothing,
                :stub
            ),
            nothing,
            (0.0, 1.0),
            (0.0, 1.0);
            scale = :response
        )
        @test_throws MissingEcologyExtensionError check_presheaf_naturality(
            SpatialPresheaf(
                nothing,
                :stub
            ),
            nothing,
            (0.0, 1.0),
            (0.0, 1.0);
            type = :response
        )
        @test_throws ArgumentError CategoricalEcology._resolve_presheaf_scale(
            :response,
            :link
        )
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
        @test_throws MissingEcologyExtensionError provenance_enriched_pipeline(
            EcologicalPipeline(:p, [:s1], ResilienceCore.CoarseningBound[]),
            :not_a_ledger
        )
        @test_throws MissingEcologyExtensionError check_provenance_monotonicity(:not_ledgers)
        @test_throws MissingEcologyExtensionError meta_pooling_morphism(:not_a_meta_res)
        @test_throws MissingEcologyExtensionError check_pooling_convexity(:not_a_meta_res)
        @test_throws MissingEcologyExtensionError meta_transfer_cospan(:not_a_ptm)
        @test_throws MissingEcologyExtensionError markov_intervention_diagram(:not_a_dag, :X)
        @test_throws MissingEcologyExtensionError transportability_morphism(:not_a_sel_diag)
        @test_throws MissingEcologyExtensionError selection_tradeoff_optic(:not_a_prog)
        @test_throws MissingEcologyExtensionError compose_adaptation_bottlenecks([:not_a_split])
        @test_throws MissingEcologyExtensionError shapley_allocation_functor(:not_shapley)
        @test_throws MissingEcologyExtensionError check_shapley_efficiency(:not_shapley)
        @test_throws MissingEcologyExtensionError check_sensitivity_voi_naturality(:not_comp)
    end

    @testset "Wave 7: ProvenanceGradeLattice & meet-semilattice monotonicity" begin
        all_grades = [:empirical, :meta_analysis, :proxy_taxon, :expert_elicitation, :knowledge_gap]
        for a in all_grades
            @test meet_evidence_grade(a, a) === a
            @test meet_evidence_grade(a, :empirical) === a
            @test meet_evidence_grade(:empirical, a) === a
            @test meet_evidence_grade(a, :knowledge_gap) === :knowledge_gap
            @test meet_evidence_grade(:knowledge_gap, a) === :knowledge_gap
            for b in all_grades
                @test meet_evidence_grade(a, b) === meet_evidence_grade(b, a)
                for c in all_grades
                    @test meet_evidence_grade(meet_evidence_grade(a, b), c) ===
                        meet_evidence_grade(a, meet_evidence_grade(b, c))
                end
            end
        end
        @test meet_evidence_grade(Symbol[]) === :empirical
        @test_throws ArgumentError meet_evidence_grade(:empirical, :bogus)

        l_id = munit(ProvenanceGradeLattice)
        @test isempty(l_id)
        @test l_id.composite_grade === :empirical

        l1 = ProvenanceGradeLattice([:empirical, :meta_analysis]; parameter_names = [:r, :K], name = :demog)
        l2 = ProvenanceGradeLattice([:proxy_taxon, :knowledge_gap]; parameter_names = [:c, :d], name = :disp)
        l_comp = compose(l1, l2)
        @test l1.composite_grade === :meta_analysis
        @test l2.composite_grade === :knowledge_gap
        @test l_comp.composite_grade === :knowledge_gap
        @test length(l_comp) == 4
        @test CategoricalEcology.:(⋅)(l1, l2).composite_grade === :knowledge_gap

        b1 = ResilienceCore.coarsening_bound(:field, :stage1, 0.05; metric = :tv)
        pipe = EcologicalPipeline(:demo, [:stage1], [b1])
        enr = provenance_enriched_pipeline(pipe, l_comp)
        @test enr.composite_grade === :knowledge_gap
        @test enr.has_knowledge_gap
        @test enr.n_knowledge_gaps == 1
        @test enr.n_parameters == 4
        @test enr.non_empirical_share ≈ 0.75
        @test enr.total_error ≈ 0.05

        mono = check_provenance_monotonicity([l1, l2])
        @test mono.all_pass
        @test mono.monotonic_downward
        @test mono.gap_absorbing
        @test mono.composite_grade === :knowledge_gap
        @test mono.prefix_grades == [:meta_analysis, :knowledge_gap]

        mono_raw = check_provenance_monotonicity([[:empirical], [:meta_analysis], [:proxy_taxon]])
        @test mono_raw.all_pass
        @test mono_raw.composite_grade === :proxy_taxon
    end

    @testset "Wave 7: MetaPoolingFunctor convexity & Lawvere contraction" begin
        F_rat = meta_pooling_morphism(
            Rational{Int}[1 // 2, 3 // 2, 5 // 2],
            Rational{Int}[1 // 4, 1 // 2, 1 // 1]
        )
        @test F_rat isa MetaPoolingFunctor{Rational{BigInt}}
        @test F_rat.weights == Rational{BigInt}[4 // 7, 2 // 7, 1 // 7]
        @test F_rat.pooled_mean == 15 // 14
        @test F_rat.pooled_variance == 1 // 7
        chk_rat = check_pooling_convexity(F_rat)
        @test chk_rat.all_pass
        @test chk_rat.weights_sum_one
        @test chk_rat.in_convex_hull
        @test chk_rat.variance_contracts
        @test chk_rat.barycentre_contracts

        F_re = meta_pooling_morphism([0.2, 0.8, 1.4], [0.05, 0.1, 0.2]; tau2 = 0.08, method = :REML)
        @test F_re isa MetaPoolingFunctor{Float64}
        chk_re = check_pooling_convexity(F_re)
        @test chk_re.all_pass
        L_meta = as_lawvere_category(F_re)
        @test check_lawvere_axioms(L_meta).all_pass
        @test L_meta.symmetric
        @test length(L_meta) == 4 # 3 studies + :pooled
    end

    @testset "Wave 7: MarkovInterventionDiagram, do-naturality & TransportabilityMorphism" begin
        verts = [:L, :X, :M, :Y]
        edges = [:L => :X, :L => :Y, :X => :M, :M => :Y]
        bi = [(:X, :Y)]
        diag = markov_intervention_diagram(verts, edges, :X; bidirected_edges = bi)
        @test diag isa MarkovInterventionDiagram
        @test apex(diag) isa EcologicalGraph
        @test !((:L => :X) in diag.mutilated_directed)
        @test (:X => :M) in diag.mutilated_directed
        @test isempty(diag.mutilated_bidirected)
        @test haskey(diag.fixed_nodes, :X)

        nat = check_do_naturality(diag; second_treatment = :M)
        @test nat.all_pass
        @test nat.incoming_cut
        @test nat.outgoing_preserved
        @test nat.non_intervened_preserved
        @test nat.idempotent
        @test nat.commutes
        @test nat.swig_consistent

        Ld = as_lawvere_category(diag)
        @test check_lawvere_axioms(Ld).all_pass
        @test isinf(Ld.dist[1, 2]) # :L -> :X cut in G_{\overline{X}}
        @test Ld.dist[2, 4] == 2.0 # :X -> :M -> :Y preserved

        # TransportabilityMorphism composition
        g_tm = CategoricalEcology._build_causal_eco_graph([:S, :Z, :X, :Y], [:S => :Z, :Z => :Y, :X => :Y])
        tm1 = TransportabilityMorphism(
            :site_a, :site_b, [:X], [:Y], [:S], [:Z], true, :reweighted, [:Z], Symbol[],
            "reweighted by Z", g_tm, nothing
        )
        tm2 = TransportabilityMorphism(
            :site_b, :site_c, [:X], [:Y], Symbol[], Symbol[], true, :direct, Symbol[], Symbol[],
            "direct", g_tm, nothing
        )
        @test dom(tm1) === :site_a
        @test codom(tm1) === :site_b
        tm_c = compose(tm1, tm2)
        @test dom(tm_c) === :site_a
        @test codom(tm_c) === :site_c
        @test tm_c.transportable
        @test tm_c.mode === :reweighted
        @test_throws CospanInterfaceError compose(tm2, tm1)
    end

    @testset "Wave 7: SelectionTradeoffOptic & Ryman-Laikre bottleneck composition" begin
        G0 = [0.5 -0.1; -0.1 0.4]
        P0 = [1.0 -0.1; -0.1 1.0]
        rG = [0.7 0.0; 0.0 0.8]
        opt = selection_tradeoff_optic(
            G0, P0;
            index_weights = [1.0, 0.0],
            n_generations = 4, ne = 25.0, ploidy = 2,
            bulmer = true, r_G_wild = rG,
            trait_names = [:thermal_tol, :fecundity], target_traits = [1]
        )
        @test opt isa SelectionTradeoffOptic
        @test opt.cumulative_response[1] > 0.0
        @test opt.cumulative_response[2] < 0.0 # negative genetic correlation -> pleiotropic tradeoff
        @test opt.cumulative_wild_response[1] ≈ 0.7 * opt.cumulative_response[1] atol = 1.0e-12
        @test opt.pleiotropic_load > 0.0
        @test 0.0 < opt.variance_retention < 1.0

        af = as_adaptive_functor(opt)
        @test af isa DirectionalAdaptiveFunctor
        @test directional_adaptive_variance(af) ≈ 0.5 atol = 1.0e-12

        bm_opt = bottleneck_monoid(opt)
        @test length(bm_opt) == 4
        bm_extra = bottleneck_monoid([15.0, 30.0]; ploidy = 2)
        bm_comp = compose_adaptation_bottlenecks(bm_opt, bm_extra)
        @test length(bm_comp) == 6
        @test cumulative_retention(bm_comp) ≈
            cumulative_retention(bm_opt) * cumulative_retention(bm_extra) atol = 1.0e-12
        @test cumulative_retention(bm_comp) <= min(
            cumulative_retention(bm_opt), cumulative_retention(bm_extra)
        )
        @test check_bottleneck_bound(bm_comp).all_pass
        @test length(compose_adaptation_bottlenecks([opt, opt])) == 8
    end

    @testset "Wave 7: ShapleyAllocationFunctor efficiency & VOI naturality" begin
        F_sh = shapley_allocation_functor(
            [:growth, :survival, :dispersal],
            Rational{Int}[1 // 2, 1 // 3, 1 // 6];
            total_variance = 12 // 1
        )
        @test F_sh isa ShapleyAllocationFunctor{Rational{BigInt}}
        eff = check_shapley_efficiency(F_sh)
        @test eff.all_pass
        @test eff.sum_shapley == 1 // 1
        @test eff.efficiency_error == 0 // 1

        # Order-preserving (natural) VOI ranks
        nat_ok = check_sensitivity_voi_naturality(F_sh, [10.0, 5.0, 1.0])
        @test nat_ok.all_pass
        @test nat_ok.natural
        @test nat_ok.n_inversions == 0
        @test nat_ok.kendall_tau ≈ 1.0 atol = 1.0e-12

        # Priority inversion: :growth has highest Shapley (1/2) but lowest EVPPI (0.0)
        nat_inv = check_sensitivity_voi_naturality(F_sh, [0.0, 4.0, 9.0])
        @test !nat_inv.all_pass
        @test !nat_inv.natural
        @test nat_inv.n_inversions == 3
        @test nat_inv.kendall_tau ≈ -1.0 atol = 1.0e-12
    end
end

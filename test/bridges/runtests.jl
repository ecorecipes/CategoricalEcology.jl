using Test
using Distributions
using HiGHS
using JSON
import CategoricalEcology as CE
import ResilienceCore as RC
import LandscapeConnectivity as LC
import LandscapeDisturbance as LD
import ConservationPlanning as CP
import EcosystemEnergetics as EN
import BiodiversityMetrics as BM
import EcologicalDistributionModels as EDM
import AdaptiveManagement as AM
import CategoricalDecisionAnalysis as CDA
import EcologicalMonitoring as EM
import ExpertElicitation as EE
import BayesianNetworkLearning as BNL
import SocioEcologicalGames as SEG
import WildlifeEpidemiology as WE
import PopulationViability as PVA
import BipartiteEcologicalNetworks as BEN
import EffectivePopulationSize as EPS

@testset "CategoricalEcology.jl: Live 16-Extension Cross-Ecosystem Bridges" begin
    @testset "0. Simultaneous 16-extension zero export clashes" begin
        all_weakdeps = (LC, LD, CP, EN, BM, EDM, AM, CDA, EM, EE, BNL, SEG, WE, PVA, BEN,
                        EPS)
        ce_exports = Set(names(CE))
        @test !(Symbol("⋅") in ce_exports)
        for pkg in all_weakdeps
            shared = intersect(ce_exports, Set(names(pkg)))
            for sym in shared
                @test getfield(CE, sym) === getfield(pkg, sym)
            end
        end
    end
    @testset "1. LandscapeConnectivity: OpenResistorCospan, Kron functoriality & Lawvere" begin
        surf1 = LC.ResistanceSurface([1.0 2.0; 1.5 1.0]; cell_size=1.0)
        surf2 = LC.ResistanceSurface([1.0 1.0; 2.0 1.5]; cell_size=1.0)
        c1 = CE.open_resistor_cospan(surf1; name=:tile_w, ports=(:west, :east))
        c2 = CE.open_resistor_cospan(surf2; name=:tile_e, ports=(:west, :east))
        @test c1 isa CE.OpenResistorCospan
        @test length(CE.dom(c1)) == 2
        @test length(CE.codom(c1)) == 2

        comp = CE.compose(c1, c2)
        k1 = CE.kron_reduce(comp)
        k2 = CE.kron_reduce(CE.compose(CE.kron_reduce(c1), CE.kron_reduce(c2)))
        @test CE.effective_resistance_matrix(k1) ≈ CE.effective_resistance_matrix(k2) atol = 1e-10

        # HabitatNetwork tropical Lawvere category
        hn = LC.habitat_network([10.0, 20.0, 15.0],
                                [1.0 0.6 0.2; 0.6 1.0 0.5; 0.2 0.5 1.0])
        Lh = CE.as_lawvere_category(hn)
        @test CE.check_lawvere_axioms(Lh).all_pass
        @test Lh.symmetric

        # RiverNetwork asymmetric directed Lawvere category
        rn = LC.RiverNetwork([100.0, 150.0, 200.0], [(1, 3), (2, 3)];
                             reach_names=[:head1, :head2, :mouth],
                             passability_down=[0.9, 0.8],
                             passability_up=[0.4, 0.5])
        Lr = CE.as_lawvere_category(rn)
        @test CE.check_lawvere_axioms(Lr).all_pass
        @test !Lr.symmetric
        @test Lr.dist[1, 3] < Lr.dist[3, 1] # easier downstream than upstream
    end

    @testset "2. LandscapeDisturbance: Watershed, Fire Lawvere & Priority-Flood closure" begin
        # DEM with an interior pit so Priority-Flood fills it
        elev = [10.0 10.0 10.0 10.0;
                10.0 4.0 6.0 8.0;
                10.0 7.0 5.0 7.0;
                9.0 8.0 6.0 2.0]
        dem = LD.ElevationGrid(elev; cell_size=30.0)
        cl = CE.closure_operator(dem)
        @test cl.extensive
        @test cl.idempotent

        fdir = LD.flow_direction_d8(cl.closed_dem)
        acc = LD.flow_accumulation(fdir)
        sn = LD.delineate_streams(fdir, acc; threshold=2.0)
        wc = CE.open_watershed_cospan(sn)
        @test wc isa CE.OpenWatershedCospan
        @test !isempty(wc.node_names)

        # Anisotropic 2×3 wildfire landscape under strong East wind
        fl = LD.FireLandscape(fill(1, 2, 3); cell_size=30.0)
        fc = CE.open_fire_cospan(fl; wind_speed=8.0, wind_dir=0.0)
        @test fc isa CE.OpenFireCospan
        Lf = CE.as_lawvere_category(fl; wind_speed=8.0, wind_dir=0.0)
        @test CE.check_lawvere_axioms(Lf).all_pass
        @test !Lf.symmetric # downwind arrival strictly faster than upwind!
    end

    @testset "3. ConservationPlanning & CDA: OpenReserveCospan gluing & ParetoFrontValue" begin
        B1 = CP.grid_boundary_matrix(1, 2)
        p1 = CP.ConservationProblem([2.0, 3.0], [1.0 0.5; 0.2 1.0];
                                    unit_names=[:w1, :w2], feature_names=[:sp1, :sp2],
                                    boundary_matrix=B1)
        p2 = CP.ConservationProblem([2.5, 1.5], [0.8 0.4; 0.3 0.9];
                                    unit_names=[:e1, :e2], feature_names=[:sp1, :sp2],
                                    boundary_matrix=B1)
        reg1 = CP.OpenConservationRegion(:west, p1, Dict(:west => [1], :east => [2]))
        reg2 = CP.OpenConservationRegion(:east, p2, Dict(:west => [1], :east => [2]))

        r1 = CE.open_reserve_cospan(reg1; frontier=[(0.0, 0.0), (2.0, 1.5), (5.0, 2.7)])
        r2 = CE.open_reserve_cospan(reg2; frontier=[(0.0, 0.0), (1.5, 1.2), (4.0, 2.4)])
        rc = CE.compose(r1, r2)
        @test rc isa CE.OpenReserveCospan
        @test CP.n_units(rc.region.problem) == 4
        @test !isempty(rc.frontier)

        pfv = CE.pareto_frontier_value(rc)
        @test pfv isa CDA.ParetoFrontValue
        @test length(pfv) == length(rc.frontier)
    end

    @testset "4. EcosystemEnergetics: StockFlowNet, mass conservation & SubStoch Leontief" begin
        npzd = EN.NPZDModel()
        sf = CE.open_stock_flow_cospan(npzd)
        @test sf isa CE.OpenStockFlowCospan
        @test CE.is_mass_conserving(sf)
        @test CE.apex(sf) isa CE.StockFlowNet

        fn = EN.FlowNetwork([0.0 4.0 0.0; 0.0 0.0 2.0; 0.5 0.0 0.0],
                            [10.0, 0.0, 0.0],
                            [2.0, 1.0, 0.5],
                            [4.5, 1.0, 1.0];
                            names=[:phyto, :zoo, :fish])
        sf_fn = CE.open_stock_flow_cospan(fn)
        @test sf_fn isa CE.OpenStockFlowCospan
        leo = CE.leontief_morphism(fn)
        @test leo.is_substochastic
        @test leo.spectral_radius < 1.0
        @test all(>=(-1e-12), leo.leontief)
    end

    @testset "5. BiodiversityMetrics: Faith's PD polymatroid & Leinster change of base" begin
        tree = BM.parse_newick("((A:2.0,B:3.0):4.0,(C:1.5,D:2.5):3.5);")
        poly = CE.as_polymatroid(tree)
        @test poly isa CE.PolymatroidFunctor
        for sub in ([:A], [:A, :B], [:A, :C], [:A, :B, :C, :D])
            abund = [s in sub ? 1.0 : 0.0 for s in tree.tips]
            @test CE.polymatroid_rank(poly, sub) ≈
                  BM.faith_pd(abund, tree; species=tree.tips, include_root=true) atol = 1e-12
        end
        sub_check = CE.check_submodularity(poly, [:A, :C], [:B, :C])
        @test sub_check.submodular
        @test sub_check.all_pass isa Bool
        @test sub_check.all_pass

        Lt = CE.as_lawvere_category(tree)
        @test CE.check_lawvere_axioms(Lt).all_pass
        Z = CE.change_of_base(Lt; scale=2.0)
        @test Z ≈ BM.similarity_from_distance(BM.cophenetic_matrix(tree).values; scale=2.0) atol = 1e-12
        @test CE.enriched_magnitude(Lt; scale=2.0) > 1.0
    end

    @testset "6. EcologicalDistributionModels: SpatialPresheaf naturality" begin
        xs = collect(1.0:6.0)
        ys = collect(1.0:6.0)
        temp = [0.2 * x + 0.1 * y for y in ys, x in xs]
        rain = [1.0 - 0.05 * x + 0.15 * y for y in ys, x in xs]
        grid = EDM.EnvironmentalGrid(xs, ys, (temp=temp, rain=rain))

        coords = [1.0 1.0; 2.0 2.0; 3.0 3.0; 4.0 4.0; 5.0 5.0; 6.0 6.0;
                  1.0 5.0; 2.0 6.0; 5.0 1.0; 6.0 2.0]
        X = EDM.extract_covariates(grid, coords)
        y = [0.0, 0.0, 1.0, 1.0, 1.0, 1.0, 0.0, 1.0, 0.0, 1.0]
        ds = EDM.OccurrenceDataset(:presence_absence, coords, X;
                                   covariate_names=[:temp, :rain], response=y)
        fit = EDM.fit_pa_sdm(ds)

        ps = CE.as_spatial_presheaf(grid)
        nat = CE.check_presheaf_naturality(ps, fit, (2.0, 5.0), (2.0, 5.0))
        @test nat.natural
        @test nat.all_pass isa Bool
        @test nat.all_pass
        @test nat.max_diff <= 1e-12

        # Regression: canonical `scale=` kwarg & backward-compatible `type=` alias
        nat_scale_resp = CE.check_presheaf_naturality(ps, fit, (2.0, 5.0), (2.0, 5.0);
                                                      scale=:response)
        nat_type_resp = CE.check_presheaf_naturality(ps, fit, (2.0, 5.0), (2.0, 5.0);
                                                     type=:response)
        @test nat_scale_resp.natural
        @test nat_scale_resp.all_pass
        @test nat_type_resp.natural
        @test nat_type_resp.all_pass
        @test nat_scale_resp.pred_restricted.values == nat_type_resp.pred_restricted.values

        nat_scale_link = CE.check_presheaf_naturality(ps, fit, (2.0, 5.0), (2.0, 5.0);
                                                      scale=:link)
        nat_type_link = CE.check_presheaf_naturality(ps, fit, (2.0, 5.0), (2.0, 5.0);
                                                     type=:link)
        @test nat_scale_link.natural
        @test nat_scale_link.all_pass
        @test nat_type_link.natural
        @test nat_type_link.all_pass
        @test nat_scale_link.pred_restricted.values == nat_type_link.pred_restricted.values

        nat_matching = CE.check_presheaf_naturality(ps, fit, (2.0, 5.0), (2.0, 5.0);
                                                    scale=:link, type=:link)
        @test nat_matching.all_pass
        @test_throws ArgumentError CE.check_presheaf_naturality(ps, fit, (2.0, 5.0),
                                                                (2.0, 5.0);
                                                                scale=:response,
                                                                type=:link)
    end

    @testset "7. AdaptiveManagement: BeliefCoalgebra & Bellman lens" begin
        T1 = [0.8 0.2; 0.2 0.8]
        T2 = [0.3 0.1; 0.7 0.9]
        O1 = [0.9 0.2; 0.1 0.8]
        R = [1.0 4.0; 0.5 5.0]
        pomdp = AM.EcologicalPOMDP([:low, :high], [:wait, :restore], [:neg, :pos],
                                   [T1, T2], O1, R; discount=0.9)
        bc = CE.as_belief_coalgebra(pomdp)
        lens = CE.bellman_lens(bc)
        b_next, p_obs = lens.forward([0.5, 0.5], :restore, :pos)
        @test sum(b_next) ≈ 1.0 atol = 1e-12
        @test p_obs > 0.0
        bak = lens.backup([0.0, 0.0])
        @test length(bak.values) == 2
    end

    @testset "8. Monitoring, Elicitation, BNLearning, Games, Epidemiology & PVA hooks" begin
        # EcologicalMonitoring direct Blackwell certificate
        ch_id = EM.identity_channel([:unoccupied, :occupied]; name=:occupancy)
        ch_occ = EM.occupancy_channel(3 // 4, 1)
        txt_bw = CE.export_blackwell_monitoring_certificate(nothing, ch_id, ch_occ, ch_occ)
        @test JSON.parse(txt_bw)["schema"] == CE.BLACKWELL_MONITORING_CERTIFICATE_SCHEMA

        # ExpertElicitation disagreement Lawvere category
        edm = EE.expert_disagreement_matrix([Beta(2, 5), Beta(3, 4), Beta(5, 2)];
                                            metric=:tv)
        Le = CE.as_lawvere_category(edm)
        @test CE.check_lawvere_axioms(Le).all_pass

        # BayesianNetworkLearning causal DAG Lawvere category
        dag = BNL.BNGraph([:climate, :habitat, :occupancy],
                          [(:climate, :habitat), (:habitat, :occupancy)])
        Lbn = CE.as_lawvere_category(dag)
        @test CE.check_lawvere_axioms(Lbn).all_pass
        @test Lbn.dist[1, 3] == 2.0
        @test isinf(Lbn.dist[3, 1])

        # SocioEcologicalGames direct Shapley & VCG certificates
        cg = SEG.CooperativeGame(3, [1.0, 1.0, 1.0, 3.0, 3.0, 3.0, 6.0])
        txt_sh = CE.export_shapley_core_certificate(nothing, cg; require_core=true)
        @test JSON.parse(txt_sh)["in_core"] == true

        bids = [SEG.ConservationBid(:a, 4.0, 4.0, 10.0),
                SEG.ConservationBid(:b, 6.0, 6.0, 8.0),
                SEG.ConservationBid(:c, 7.0, 7.0, 5.0)]
        vcg = SEG.reverse_auction_vcg(bids, 1.0; optimizer=HiGHS.Optimizer, mode=:welfare)
        txt_vcg = CE.export_vcg_certificate(nothing, vcg)
        @test JSON.parse(txt_vcg)["total_welfare"] == "8"

        # WildlifeEpidemiology stock-flow cospan
        we = WE.MultiHostEnvModel(; beta=[0.3 0.05; 0.05 0.2], gamma=[0.1, 0.15],
                                  species_names=[:deer, :elk],
                                  shedding=[0.2, 0.1], env_transmission=[0.05, 0.05],
                                  env_decay=0.1, has_environment=true)
        sf_we = CE.open_stock_flow_cospan(we)
        @test sf_we isa CE.OpenStockFlowCospan
        @test CE.is_mass_conserving(sf_we)

        # PopulationViability stock-flow cospan
        pva = PVA.StochasticPVAModel([0.2 0.0; 0.5 0.8], [0.0 1.8; 0.0 0.0];
                                     stage_names=[:juv, :adult])
        sf_pva = CE.open_stock_flow_cospan(pva)
        @test sf_pva isa CE.OpenStockFlowCospan
        @test CE.is_mass_conserving(sf_pva)
    end

    @testset "9. BipartiteEcologicalNetworks: OpenBipartiteCospan, Multilayer, Feasibility & Cert" begin
        lean_bin = joinpath(@__DIR__, "..", "..", "proofs", ".lake", "build", "bin",
                            "check_certificate")
        has_lean_bin = isfile(lean_bin)

        # Binary and weighted bipartite networks -> OpenBipartiteCospan + gluing
        bin_net = BEN.BipartiteNetwork([true true false; true true false; false false true];
                                       row_species=["p1", "p2", "p3"],
                                       col_species=["a1", "a2", "a3"])
        cb = CE.open_bipartite_cospan(bin_net; name=:bin_web, left=[:p1, :p2, :p3],
                                      right=[:a1, :a2, :a3])
        @test cb isa CE.OpenBipartiteCospan
        @test size(cb.weights) == (3, 3)

        w_net1 = BEN.WeightedBipartiteNetwork([2.0 1.0 0.0; 1.0 2.0 0.0; 0.0 0.0 3.0];
                                              row_species=["p1", "p2", "p3"],
                                              col_species=["a1", "a2", "a3"])
        w_net2 = BEN.WeightedBipartiteNetwork([1.5 0.5; 0.0 2.0];
                                              row_species=["p4", "p5"],
                                              col_species=["a3", "a4"])
        cw1 = CE.open_bipartite_cospan(w_net1; name=:subweb_w, left=[:p1], right=[:a3])
        cw2 = CE.open_bipartite_cospan(w_net2; name=:subweb_e, left=[:a3], right=[:a4])
        cw_glued = CE.compose(cw1, cw2)
        @test cw_glued isa CE.OpenBipartiteCospan
        @test length(cw_glued.row_species) == 5
        @test length(cw_glued.col_species) == 4
        @test sum(cw_glued.weights) ≈ sum(w_net1.weights) + sum(w_net2.weights) atol = 1e-12

        # Barber modularity audit matches BipartiteEcologicalNetworks.bipartite_modularity
        aud = CE.barber_modularity_audit(cw1, [1, 1, 2], [1, 1, 2])
        @test aud.null_balanced
        @test aud.in_bounds
        @test aud.modularity ≈ BEN.bipartite_modularity(w_net1, [1, 1, 2], [1, 1, 2]) atol = 1e-12

        # MultilayerEcologicalNetwork -> mass-conserving OpenStockFlowCospan
        sp = ["plant1", "plant2", "bee1", "herb1"]
        M_mut = [0.0 0.0 0.6 0.0;
                 0.0 0.0 0.4 0.0;
                 0.5 0.5 0.0 0.0;
                 0.0 0.0 0.0 0.0]
        M_tr = [0.0 0.0 0.0 0.0;
                0.0 0.0 0.0 0.0;
                0.0 0.0 0.0 0.0;
                0.7 0.3 0.0 0.0]
        ml = BEN.MultilayerEcologicalNetwork(sp, [:mutualistic => M_mut, :trophic => M_tr])
        sf_ml = CE.open_stock_flow_cospan(ml)
        @test sf_ml isa CE.OpenStockFlowCospan
        @test CE.is_mass_conserving(sf_ml)
        @test length(sf_ml.stock_names) == 4

        # Mutualistic feasibility cone extraction
        mmod = BEN.MutualisticModel(w_net1; gamma0=0.2, beta_intra=1.0, beta_inter=0.05)
        cone = CE.mutualistic_feasibility_cone(mmod; n_samples=500)
        @test cone.is_feasible_linear
        @test cone.is_dynamically_stable
        @test 0.0 < cone.omega <= 1.0
        @test size(cone.spanning_vectors) == (6, 6)

        # Direct exact rational bipartite-modularity-null/1 certificate + Lean round-trip
        txt_bm = CE.export_bipartite_modularity_certificate(nothing, w_net1, [1, 1, 2],
                                                            [1, 1, 2])
        parsed_bm = JSON.parse(txt_bm)
        @test parsed_bm["schema"] == CE.BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA
        @test parsed_bm["modularity"] == "4/9"
        txt_bm_auto = CE.export_bipartite_modularity_certificate(nothing, w_net1)
        @test JSON.parse(txt_bm_auto)["schema"] ==
              CE.BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA
        if has_lean_bin
            p = tempname() * ".json"
            write(p, txt_bm)
            try
                @test success(Cmd([lean_bin, p]))
            finally
                rm(p; force=true)
            end
        end
    end

    @testset "10. EffectivePopulationSize: BottleneckMonoid, AdaptiveFunctor, Structured & Cert" begin
        lean_bin = joinpath(@__DIR__, "..", "..", "proofs", ".lake", "build", "bin",
                            "check_certificate")
        has_lean_bin = isfile(lean_bin)

        # BottleneckAnalysisResult -> BottleneckRetentionMonoid
        res_bn = EPS.bottleneck_ne([50.0, 10.0, 50.0]; generation_length=2.0, ploidy=2)
        bm = CE.bottleneck_monoid(res_bn)
        @test bm isa CE.BottleneckRetentionMonoid
        @test CE.cumulative_retention(bm) ≈ res_bn.cumulative_retention atol = 1e-12
        @test CE.exact_effective_size(bm) ≈ res_bn.exact_estimate.value atol = 1e-10
        @test CE.harmonic_effective_size(bm) ≈ res_bn.harmonic_estimate.value atol = 1e-10
        bnd = CE.check_bottleneck_bound(bm)
        @test bnd.retention_bound_holds
        @test bnd.ne_bound_holds
        @test bnd.all_pass isa Bool
        @test bnd.all_pass

        # Monoidal concatenation agrees with joint bottleneck trajectory
        bm_a = CE.bottleneck_monoid(EPS.bottleneck_ne([50.0, 10.0]; ploidy=2))
        bm_b = CE.bottleneck_monoid(EPS.bottleneck_ne([50.0]; ploidy=2))
        @test CE.cumulative_retention(CE.compose(bm_a, bm_b)) ≈
              CE.cumulative_retention(bm_a) * CE.cumulative_retention(bm_b) atol = 1e-12

        # GeneticCovarianceSpec -> DirectionalAdaptiveFunctor & Loewner scalar drift
        G0 = [1.0 0.2; 0.2 0.8]
        G_reps = [0.9 .* G0, 0.9 .* G0]
        beta = [0.6, -0.4]
        gspec = EPS.GeneticCovarianceSpec(G0, beta; trait_names=[:t1, :t2],
                                          environment=:alpine, drift_replicates=G_reps)
        af = CE.as_adaptive_functor(gspec)
        @test af isa CE.DirectionalAdaptiveFunctor
        @test CE.directional_adaptive_variance(af) ≈ EPS.adaptive_variance(gspec) atol = 1e-12
        ld = CE.check_loewner_drift(gspec)
        @test ld.loewner_psd
        @test ld.adaptive_monotone
        @test ld.is_scalar_drift
        @test ld.all_pass isa Bool
        @test ld.all_pass
        @test ld.retention_ratio ≈ 0.9 atol = 1e-12

        # StructuredPopulationSpec -> BottleneckRetentionMonoid, OpenStockFlowCospan & LawvereCategory
        M_mig = [0.85 0.15 0.0;
                 0.10 0.80 0.10;
                 0.0 0.20 0.80]
        sspec = EPS.StructuredPopulationSpec([100.0, 80.0, 120.0], M_mig;
                                             local_ne=[60.0, 40.0, 80.0], ploidy=2,
                                             deme_names=[:north, :central, :south])
        bm_s = CE.bottleneck_monoid(sspec)
        @test length(bm_s) == 3
        sf_s = CE.open_stock_flow_cospan(sspec)
        @test sf_s isa CE.OpenStockFlowCospan
        @test CE.is_mass_conserving(sf_s)
        L_s = CE.as_lawvere_category(sspec)
        @test CE.check_lawvere_axioms(L_s).all_pass
        @test isfinite(L_s.dist[1, 3]) # connected via :central

        # Direct exact rational bottleneck-ne-bound/1 certificate + Lean round-trip
        txt_ne = CE.export_bottleneck_ne_certificate(nothing, res_bn)
        parsed_ne = JSON.parse(txt_ne)
        @test parsed_ne["schema"] == CE.BOTTLENECK_NE_CERTIFICATE_SCHEMA
        @test parsed_ne["exact_retention"] == "186219/200000"
        @test parsed_ne["harmonic_ne"] == "150/7"
        if has_lean_bin
            p = tempname() * ".json"
            write(p, txt_ne)
            try
                @test success(Cmd([lean_bin, p]))
            finally
                rm(p; force=true)
            end
        end
    end
end

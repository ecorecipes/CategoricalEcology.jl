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
import ModelProvenance as MP
import EcologicalMetaAnalysis as EMA
import EcologicalCausalInference as ECI
import AssistedAdaptationDesign as AAD
import EcologicalSensitivity as ES
import LogicalEcologicalNetworks as LEN
import EcologicalKnowledgeGraphs as EKG

@testset "CategoricalEcology.jl: Live 23-Extension Cross-Ecosystem Bridges" begin
    @testset "0. Simultaneous 23-extension load & zero export clashes" begin
        all_weakdeps = (
            LC, LD, CP, EN, BM, EDM, AM, CDA, EM, EE, BNL, SEG, WE, PVA, BEN,
            EPS, MP, EMA, ECI, AAD, ES, LEN, EKG,
        )
        expected_exts = (
            :CategoricalEcologyAdaptiveManagementExt,
            :CategoricalEcologyAssistedAdaptationExt,
            :CategoricalEcologyBNLearningExt,
            :CategoricalEcologyBiodiversityMetricsExt,
            :CategoricalEcologyBipartiteNetworksExt,
            :CategoricalEcologyCDAExt,
            :CategoricalEcologyCausalInferenceExt,
            :CategoricalEcologyConservationPlanningExt,
            :CategoricalEcologyEDMExt,
            :CategoricalEcologyEcosystemEnergeticsExt,
            :CategoricalEcologyEffectiveSizeExt,
            :CategoricalEcologyElicitationExt,
            :CategoricalEcologyKnowledgeGraphsExt,
            :CategoricalEcologyLandscapeConnectivityExt,
            :CategoricalEcologyLandscapeDisturbanceExt,
            :CategoricalEcologyLogicalNetworksExt,
            :CategoricalEcologyMetaAnalysisExt,
            :CategoricalEcologyModelProvenanceExt,
            :CategoricalEcologyMonitoringExt,
            :CategoricalEcologyPVAExt,
            :CategoricalEcologySensitivityExt,
            :CategoricalEcologySocioEcologicalGamesExt,
            :CategoricalEcologyWildlifeEpidemiologyExt,
        )
        @test length(all_weakdeps) == 23
        @test length(expected_exts) == 23
        for ext_name in expected_exts
            @test Base.get_extension(CE, ext_name) !== nothing
        end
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
        surf1 = LC.ResistanceSurface([1.0 2.0; 1.5 1.0]; cell_size = 1.0)
        surf2 = LC.ResistanceSurface([1.0 1.0; 2.0 1.5]; cell_size = 1.0)
        c1 = CE.open_resistor_cospan(surf1; name = :tile_w, ports = (:west, :east))
        c2 = CE.open_resistor_cospan(surf2; name = :tile_e, ports = (:west, :east))
        @test c1 isa CE.OpenResistorCospan
        @test length(CE.dom(c1)) == 2
        @test length(CE.codom(c1)) == 2

        comp = CE.compose(c1, c2)
        k1 = CE.kron_reduce(comp)
        k2 = CE.kron_reduce(CE.compose(CE.kron_reduce(c1), CE.kron_reduce(c2)))
        @test CE.effective_resistance_matrix(k1) ≈ CE.effective_resistance_matrix(k2) atol = 1.0e-10

        # HabitatNetwork tropical Lawvere category
        hn = LC.habitat_network(
            [10.0, 20.0, 15.0],
            [1.0 0.6 0.2; 0.6 1.0 0.5; 0.2 0.5 1.0]
        )
        Lh = CE.as_lawvere_category(hn)
        @test CE.check_lawvere_axioms(Lh).all_pass
        @test Lh.symmetric

        # RiverNetwork asymmetric directed Lawvere category
        rn = LC.RiverNetwork(
            [100.0, 150.0, 200.0], [(1, 3), (2, 3)];
            reach_names = [:head1, :head2, :mouth],
            passability_down = [0.9, 0.8],
            passability_up = [0.4, 0.5]
        )
        Lr = CE.as_lawvere_category(rn)
        @test CE.check_lawvere_axioms(Lr).all_pass
        @test !Lr.symmetric
        @test Lr.dist[1, 3] < Lr.dist[3, 1] # easier downstream than upstream
    end

    @testset "2. LandscapeDisturbance: Watershed, Fire Lawvere & Priority-Flood closure" begin
        # DEM with an interior pit so Priority-Flood fills it
        elev = [
            10.0 10.0 10.0 10.0;
            10.0 4.0 6.0 8.0;
            10.0 7.0 5.0 7.0;
            9.0 8.0 6.0 2.0
        ]
        dem = LD.ElevationGrid(elev; cell_size = 30.0)
        cl = CE.closure_operator(dem)
        @test cl.extensive
        @test cl.idempotent

        fdir = LD.flow_direction_d8(cl.closed_dem)
        acc = LD.flow_accumulation(fdir)
        sn = LD.delineate_streams(fdir, acc; threshold = 2.0)
        wc = CE.open_watershed_cospan(sn)
        @test wc isa CE.OpenWatershedCospan
        @test !isempty(wc.node_names)

        # Anisotropic 2×3 wildfire landscape under strong East wind
        fl = LD.FireLandscape(fill(1, 2, 3); cell_size = 30.0)
        fc = CE.open_fire_cospan(fl; wind_speed = 8.0, wind_dir = 0.0)
        @test fc isa CE.OpenFireCospan
        Lf = CE.as_lawvere_category(fl; wind_speed = 8.0, wind_dir = 0.0)
        @test CE.check_lawvere_axioms(Lf).all_pass
        @test !Lf.symmetric # downwind arrival strictly faster than upwind!
    end

    @testset "3. ConservationPlanning & CDA: OpenReserveCospan gluing & ParetoFrontValue" begin
        B1 = CP.grid_boundary_matrix(1, 2)
        p1 = CP.ConservationProblem(
            [2.0, 3.0], [1.0 0.5; 0.2 1.0];
            unit_names = [:w1, :w2], feature_names = [:sp1, :sp2],
            boundary_matrix = B1
        )
        p2 = CP.ConservationProblem(
            [2.5, 1.5], [0.8 0.4; 0.3 0.9];
            unit_names = [:e1, :e2], feature_names = [:sp1, :sp2],
            boundary_matrix = B1
        )
        reg1 = CP.OpenConservationRegion(:west, p1, Dict(:west => [1], :east => [2]))
        reg2 = CP.OpenConservationRegion(:east, p2, Dict(:west => [1], :east => [2]))

        r1 = CE.open_reserve_cospan(reg1; frontier = [(0.0, 0.0), (2.0, 1.5), (5.0, 2.7)])
        r2 = CE.open_reserve_cospan(reg2; frontier = [(0.0, 0.0), (1.5, 1.2), (4.0, 2.4)])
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

        fn = EN.FlowNetwork(
            [0.0 4.0 0.0; 0.0 0.0 2.0; 0.5 0.0 0.0],
            [10.0, 0.0, 0.0],
            [2.0, 1.0, 0.5],
            [4.5, 1.0, 1.0];
            names = [:phyto, :zoo, :fish]
        )
        sf_fn = CE.open_stock_flow_cospan(fn)
        @test sf_fn isa CE.OpenStockFlowCospan
        leo = CE.leontief_morphism(fn)
        @test leo.is_substochastic
        @test leo.spectral_radius < 1.0
        @test all(>=(-1.0e-12), leo.leontief)
    end

    @testset "5. BiodiversityMetrics: Faith's PD polymatroid & Leinster change of base" begin
        tree = BM.parse_newick("((A:2.0,B:3.0):4.0,(C:1.5,D:2.5):3.5);")
        poly = CE.as_polymatroid(tree)
        @test poly isa CE.PolymatroidFunctor
        for sub in ([:A], [:A, :B], [:A, :C], [:A, :B, :C, :D])
            abund = [s in sub ? 1.0 : 0.0 for s in tree.tips]
            @test CE.polymatroid_rank(poly, sub) ≈
                BM.faith_pd(abund, tree; species = tree.tips, include_root = true) atol = 1.0e-12
        end
        sub_check = CE.check_submodularity(poly, [:A, :C], [:B, :C])
        @test sub_check.submodular
        @test sub_check.all_pass isa Bool
        @test sub_check.all_pass

        Lt = CE.as_lawvere_category(tree)
        @test CE.check_lawvere_axioms(Lt).all_pass
        Z = CE.change_of_base(Lt; scale = 2.0)
        @test Z ≈ BM.similarity_from_distance(BM.cophenetic_matrix(tree).values; scale = 2.0) atol = 1.0e-12
        @test CE.enriched_magnitude(Lt; scale = 2.0) > 1.0
    end

    @testset "6. EcologicalDistributionModels: SpatialPresheaf naturality" begin
        xs = collect(1.0:6.0)
        ys = collect(1.0:6.0)
        temp = [0.2 * x + 0.1 * y for y in ys, x in xs]
        rain = [1.0 - 0.05 * x + 0.15 * y for y in ys, x in xs]
        grid = EDM.EnvironmentalGrid(xs, ys, (temp = temp, rain = rain))

        coords = [
            1.0 1.0; 2.0 2.0; 3.0 3.0; 4.0 4.0; 5.0 5.0; 6.0 6.0;
            1.0 5.0; 2.0 6.0; 5.0 1.0; 6.0 2.0
        ]
        X = EDM.extract_covariates(grid, coords)
        y = [0.0, 0.0, 1.0, 1.0, 1.0, 1.0, 0.0, 1.0, 0.0, 1.0]
        ds = EDM.OccurrenceDataset(
            :presence_absence, coords, X;
            covariate_names = [:temp, :rain], response = y
        )
        fit = EDM.fit_pa_sdm(ds)

        ps = CE.as_spatial_presheaf(grid)
        nat = CE.check_presheaf_naturality(ps, fit, (2.0, 5.0), (2.0, 5.0))
        @test nat.natural
        @test nat.all_pass isa Bool
        @test nat.all_pass
        @test nat.max_diff <= 1.0e-12

        # Regression: canonical `scale=` kwarg & backward-compatible `type=` alias
        nat_scale_resp = CE.check_presheaf_naturality(
            ps, fit, (2.0, 5.0), (2.0, 5.0);
            scale = :response
        )
        nat_type_resp = CE.check_presheaf_naturality(
            ps, fit, (2.0, 5.0), (2.0, 5.0);
            type = :response
        )
        @test nat_scale_resp.natural
        @test nat_scale_resp.all_pass
        @test nat_type_resp.natural
        @test nat_type_resp.all_pass
        @test nat_scale_resp.pred_restricted.values == nat_type_resp.pred_restricted.values

        nat_scale_link = CE.check_presheaf_naturality(
            ps, fit, (2.0, 5.0), (2.0, 5.0);
            scale = :link
        )
        nat_type_link = CE.check_presheaf_naturality(
            ps, fit, (2.0, 5.0), (2.0, 5.0);
            type = :link
        )
        @test nat_scale_link.natural
        @test nat_scale_link.all_pass
        @test nat_type_link.natural
        @test nat_type_link.all_pass
        @test nat_scale_link.pred_restricted.values == nat_type_link.pred_restricted.values

        nat_matching = CE.check_presheaf_naturality(
            ps, fit, (2.0, 5.0), (2.0, 5.0);
            scale = :link, type = :link
        )
        @test nat_matching.all_pass
        @test_throws ArgumentError CE.check_presheaf_naturality(
            ps, fit, (2.0, 5.0),
            (2.0, 5.0);
            scale = :response,
            type = :link
        )
    end

    @testset "7. AdaptiveManagement: BeliefCoalgebra & Bellman lens" begin
        T1 = [0.8 0.2; 0.2 0.8]
        T2 = [0.3 0.1; 0.7 0.9]
        O1 = [0.9 0.2; 0.1 0.8]
        R = [1.0 4.0; 0.5 5.0]
        pomdp = AM.EcologicalPOMDP(
            [:low, :high], [:wait, :restore], [:neg, :pos],
            [T1, T2], O1, R; discount = 0.9
        )
        bc = CE.as_belief_coalgebra(pomdp)
        lens = CE.bellman_lens(bc)
        b_next, p_obs = lens.forward([0.5, 0.5], :restore, :pos)
        @test sum(b_next) ≈ 1.0 atol = 1.0e-12
        @test p_obs > 0.0
        bak = lens.backup([0.0, 0.0])
        @test length(bak.values) == 2
    end

    @testset "8. Monitoring, Elicitation, BNLearning, Games, Epidemiology & PVA hooks" begin
        # EcologicalMonitoring direct Blackwell certificate
        ch_id = EM.identity_channel([:unoccupied, :occupied]; name = :occupancy)
        ch_occ = EM.occupancy_channel(3 // 4, 1)
        txt_bw = CE.export_blackwell_monitoring_certificate(nothing, ch_id, ch_occ, ch_occ)
        @test JSON.parse(txt_bw)["schema"] == CE.BLACKWELL_MONITORING_CERTIFICATE_SCHEMA

        # ExpertElicitation disagreement Lawvere category
        edm = EE.expert_disagreement_matrix(
            [Beta(2, 5), Beta(3, 4), Beta(5, 2)];
            metric = :tv
        )
        Le = CE.as_lawvere_category(edm)
        @test CE.check_lawvere_axioms(Le).all_pass

        # BayesianNetworkLearning causal DAG Lawvere category
        dag = BNL.BNGraph(
            [:climate, :habitat, :occupancy],
            [(:climate, :habitat), (:habitat, :occupancy)]
        )
        Lbn = CE.as_lawvere_category(dag)
        @test CE.check_lawvere_axioms(Lbn).all_pass
        @test Lbn.dist[1, 3] == 2.0
        @test isinf(Lbn.dist[3, 1])

        # SocioEcologicalGames direct Shapley & VCG certificates
        cg = SEG.CooperativeGame(3, [1.0, 1.0, 1.0, 3.0, 3.0, 3.0, 6.0])
        txt_sh = CE.export_shapley_core_certificate(nothing, cg; require_core = true)
        @test JSON.parse(txt_sh)["in_core"] == true

        bids = [
            SEG.ConservationBid(:a, 4.0, 4.0, 10.0),
            SEG.ConservationBid(:b, 6.0, 6.0, 8.0),
            SEG.ConservationBid(:c, 7.0, 7.0, 5.0),
        ]
        vcg = SEG.reverse_auction_vcg(bids, 1.0; optimizer = HiGHS.Optimizer, mode = :welfare)
        txt_vcg = CE.export_vcg_certificate(nothing, vcg)
        @test JSON.parse(txt_vcg)["total_welfare"] == "8"

        # WildlifeEpidemiology stock-flow cospan (CategoricalEcology-003: lossless translation + trajectory agreement)
        we = WE.MultiHostEnvModel(;
            beta = [0.3 0.05; 0.02 0.2], gamma = [0.1, 0.15],
            mu = [0.02, 0.015], alpha = [0.05, 0.03],
            recruitment = [2.0, 1.5],
            species_names = [:deer, :elk],
            shedding = [0.2, 0.1], env_transmission = [0.05, 0.04],
            env_decay = 0.1, has_environment = true,
            S0 = [90.0, 80.0], I0 = [10.0, 5.0], R0 = [0.0, 0.0], W0 = 1.0
        )
        sf_we = CE.open_stock_flow_cospan(we)
        @test sf_we isa CE.OpenStockFlowCospan
        @test CE.is_mass_conserving(sf_we)

        # Verify every transmission matrix entry, mortality, recruitment, shedding, and env_decay flow is preserved
        sf_net = CE.apex(sf_we)
        flow_rates = Dict(
            CE.subpart(sf_net, f, :fname) => CE.subpart(sf_net, f, :rate)
            for f in CE.parts(sf_net, :Flow)
        )
        @test flow_rates[:infect_deer_from_deer] ≈ 0.3
        @test flow_rates[:infect_deer_from_elk] ≈ 0.05
        @test flow_rates[:infect_elk_from_deer] ≈ 0.02
        @test flow_rates[:infect_elk_from_elk] ≈ 0.2
        @test flow_rates[:recruit_deer] ≈ 2.0
        @test flow_rates[:recruit_elk] ≈ 1.5
        @test flow_rates[:mort_S_deer] ≈ 0.02
        @test flow_rates[:mort_I_elk] ≈ 0.015
        @test flow_rates[:disease_mort_deer] ≈ 0.05
        @test flow_rates[:disease_mort_elk] ≈ 0.03
        @test flow_rates[:env_infect_deer] ≈ 0.05
        @test flow_rates[:env_infect_elk] ≈ 0.04
        @test flow_rates[:shed_deer] ≈ 0.2
        @test flow_rates[:shed_elk] ≈ 0.1
        @test flow_rates[:env_decay] ≈ 0.1

        # Reconstruct ODE RHS solely from sf_we's StockFlowNet and compare trajectories against WildlifeEpidemiology
        sp_names = [:deer, :elk]
        state_syms = [:S_deer, :S_elk, :I_deer, :I_elk, :R_deer, :R_elk, :W_env]
        sym_idx = Dict(s => k for (k, s) in enumerate(state_syms))
        function sf_rhs(u)
            du = zeros(length(state_syms))
            for f in CE.parts(sf_net, :Flow)
                fnm = String(CE.subpart(sf_net, f, :fname))
                src = sf_we.stock_names[CE.subpart(sf_net, f, :fsrc)]
                tgt = sf_we.stock_names[CE.subpart(sf_net, f, :ftgt)]
                r = CE.subpart(sf_net, f, :rate)
                flux = if startswith(fnm, "infect_")
                    _, inf_sp = split(fnm, "_from_")
                    r * u[sym_idx[src]] * u[sym_idx[Symbol(:I_, inf_sp)]]
                elseif startswith(fnm, "env_infect_")
                    r * u[sym_idx[src]] * u[sym_idx[:W_env]]
                elseif startswith(fnm, "recruit_")
                    r
                elseif startswith(fnm, "shed_")
                    sp_s = fnm[6:end]
                    r * u[sym_idx[Symbol(:I_, sp_s)]]
                else
                    r * u[sym_idx[src]]
                end
                src !== :External && (du[sym_idx[src]] -= flux)
                tgt !== :External && (du[sym_idx[tgt]] += flux)
            end
            return du
        end
        u0 = copy(we.initial_state)
        @test sf_rhs(u0) ≈ WE.multihost_rhs(we, u0, 0.0) atol = 1.0e-12
        # Integrate both over t in [0, 5] with RK4 and compare final state
        u_sf = copy(u0)
        u_we = copy(u0)
        dt = 0.01
        for _ in 1:500
            k1 = sf_rhs(u_sf); k2 = sf_rhs(u_sf .+ 0.5dt .* k1)
            k3 = sf_rhs(u_sf .+ 0.5dt .* k2); k4 = sf_rhs(u_sf .+ dt .* k3)
            u_sf .+= (dt / 6.0) .* (k1 .+ 2k2 .+ 2k3 .+ k4)
            w1 = WE.multihost_rhs(we, u_we, 0.0); w2 = WE.multihost_rhs(we, u_we .+ 0.5dt .* w1, 0.0)
            w3 = WE.multihost_rhs(we, u_we .+ 0.5dt .* w2, 0.0); w4 = WE.multihost_rhs(we, u_we .+ dt .* w3, 0.0)
            u_we .+= (dt / 6.0) .* (w1 .+ 2w2 .+ 2w3 .+ w4)
        end
        @test u_sf ≈ u_we rtol = 1.0e-10 atol = 1.0e-10

        # PopulationViability stock-flow cospan
        pva = PVA.StochasticPVAModel(
            [0.2 0.0; 0.5 0.8], [0.0 1.8; 0.0 0.0];
            stage_names = [:juv, :adult]
        )
        sf_pva = CE.open_stock_flow_cospan(pva)
        @test sf_pva isa CE.OpenStockFlowCospan
        @test CE.is_mass_conserving(sf_pva)
    end

    @testset "9. BipartiteEcologicalNetworks: OpenBipartiteCospan, Multilayer, Feasibility & Cert" begin
        lean_bin = joinpath(
            @__DIR__, "..", "..", "proofs", ".lake", "build", "bin",
            "check_certificate"
        )
        has_lean_bin = isfile(lean_bin)

        # Binary and weighted bipartite networks -> OpenBipartiteCospan + gluing
        bin_net = BEN.BipartiteNetwork(
            [true true false; true true false; false false true];
            row_species = ["p1", "p2", "p3"],
            col_species = ["a1", "a2", "a3"]
        )
        cb = CE.open_bipartite_cospan(
            bin_net; name = :bin_web, left = [:p1, :p2, :p3],
            right = [:a1, :a2, :a3]
        )
        @test cb isa CE.OpenBipartiteCospan
        @test size(cb.weights) == (3, 3)

        w_net1 = BEN.WeightedBipartiteNetwork(
            [2.0 1.0 0.0; 1.0 2.0 0.0; 0.0 0.0 3.0];
            row_species = ["p1", "p2", "p3"],
            col_species = ["a1", "a2", "a3"]
        )
        w_net2 = BEN.WeightedBipartiteNetwork(
            [1.5 0.5; 0.0 2.0];
            row_species = ["p4", "p5"],
            col_species = ["a3", "a4"]
        )
        cw1 = CE.open_bipartite_cospan(w_net1; name = :subweb_w, left = [:p1], right = [:a3])
        cw2 = CE.open_bipartite_cospan(w_net2; name = :subweb_e, left = [:a3], right = [:a4])
        cw_glued = CE.compose(cw1, cw2)
        @test cw_glued isa CE.OpenBipartiteCospan
        @test length(cw_glued.row_species) == 5
        @test length(cw_glued.col_species) == 4
        @test sum(cw_glued.weights) ≈ sum(w_net1.weights) + sum(w_net2.weights) atol = 1.0e-12

        # Barber modularity audit matches BipartiteEcologicalNetworks.bipartite_modularity
        aud = CE.barber_modularity_audit(cw1, [1, 1, 2], [1, 1, 2])
        @test aud.null_balanced
        @test aud.in_bounds
        @test aud.modularity ≈ BEN.bipartite_modularity(w_net1, [1, 1, 2], [1, 1, 2]) atol = 1.0e-12

        # MultilayerEcologicalNetwork -> mass-conserving OpenStockFlowCospan
        sp = ["plant1", "plant2", "bee1", "herb1"]
        M_mut = [
            0.0 0.0 0.6 0.0;
            0.0 0.0 0.4 0.0;
            0.5 0.5 0.0 0.0;
            0.0 0.0 0.0 0.0
        ]
        M_tr = [
            0.0 0.0 0.0 0.0;
            0.0 0.0 0.0 0.0;
            0.0 0.0 0.0 0.0;
            0.7 0.3 0.0 0.0
        ]
        ml = BEN.MultilayerEcologicalNetwork(sp, [:mutualistic => M_mut, :trophic => M_tr])
        sf_ml = CE.open_stock_flow_cospan(ml)
        @test sf_ml isa CE.OpenStockFlowCospan
        @test CE.is_mass_conserving(sf_ml)
        @test length(sf_ml.stock_names) == 4

        # Mutualistic feasibility cone extraction
        mmod = BEN.MutualisticModel(w_net1; gamma0 = 0.2, beta_intra = 1.0, beta_inter = 0.05)
        cone = CE.mutualistic_feasibility_cone(mmod; n_samples = 500)
        @test cone.is_feasible_linear
        @test cone.is_dynamically_stable
        @test 0.0 < cone.omega <= 1.0
        @test size(cone.spanning_vectors) == (6, 6)

        # Direct exact rational bipartite-modularity-null/1 certificate + Lean round-trip
        txt_bm = CE.export_bipartite_modularity_certificate(
            nothing, w_net1, [1, 1, 2],
            [1, 1, 2]
        )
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
                rm(p; force = true)
            end
        end
    end

    @testset "10. EffectivePopulationSize: BottleneckMonoid, AdaptiveFunctor, Structured & Cert" begin
        lean_bin = joinpath(
            @__DIR__, "..", "..", "proofs", ".lake", "build", "bin",
            "check_certificate"
        )
        has_lean_bin = isfile(lean_bin)

        # BottleneckAnalysisResult -> BottleneckRetentionMonoid
        res_bn = EPS.bottleneck_ne([50.0, 10.0, 50.0]; generation_length = 2.0, ploidy = 2)
        bm = CE.bottleneck_monoid(res_bn)
        @test bm isa CE.BottleneckRetentionMonoid
        @test CE.cumulative_retention(bm) ≈ res_bn.cumulative_retention atol = 1.0e-12
        @test CE.exact_effective_size(bm) ≈ res_bn.exact_estimate.value atol = 1.0e-10
        @test CE.harmonic_effective_size(bm) ≈ res_bn.harmonic_estimate.value atol = 1.0e-10
        bnd = CE.check_bottleneck_bound(bm)
        @test bnd.retention_bound_holds
        @test bnd.ne_bound_holds
        @test bnd.all_pass isa Bool
        @test bnd.all_pass

        # Monoidal concatenation agrees with joint bottleneck trajectory
        bm_a = CE.bottleneck_monoid(EPS.bottleneck_ne([50.0, 10.0]; ploidy = 2))
        bm_b = CE.bottleneck_monoid(EPS.bottleneck_ne([50.0]; ploidy = 2))
        @test CE.cumulative_retention(CE.compose(bm_a, bm_b)) ≈
            CE.cumulative_retention(bm_a) * CE.cumulative_retention(bm_b) atol = 1.0e-12

        # GeneticCovarianceSpec -> DirectionalAdaptiveFunctor & Loewner scalar drift
        G0 = [1.0 0.2; 0.2 0.8]
        G_reps = [0.9 .* G0, 0.9 .* G0]
        beta = [0.6, -0.4]
        gspec = EPS.GeneticCovarianceSpec(
            G0, beta; trait_names = [:t1, :t2],
            environment = :alpine, drift_replicates = G_reps
        )
        af = CE.as_adaptive_functor(gspec)
        @test af isa CE.DirectionalAdaptiveFunctor
        @test CE.directional_adaptive_variance(af) ≈ EPS.adaptive_variance(gspec) atol = 1.0e-12
        ld = CE.check_loewner_drift(gspec)
        @test ld.loewner_psd
        @test ld.adaptive_monotone
        @test ld.is_scalar_drift
        @test ld.all_pass isa Bool
        @test ld.all_pass
        @test ld.retention_ratio ≈ 0.9 atol = 1.0e-12

        # StructuredPopulationSpec -> BottleneckRetentionMonoid, OpenStockFlowCospan & LawvereCategory
        M_mig = [
            0.85 0.15 0.0;
            0.1 0.8 0.1;
            0.0 0.2 0.8
        ]
        sspec = EPS.StructuredPopulationSpec(
            [100.0, 80.0, 120.0], M_mig;
            local_ne = [60.0, 40.0, 80.0], ploidy = 2,
            deme_names = [:north, :central, :south]
        )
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
                rm(p; force = true)
            end
        end
    end

    @testset "11. ModelProvenance: ProvenanceGradeLattice, Enriched Pipeline & Monotonicity" begin
        p_emp = MP.LiteratureParameter(
            :r_max, "Intrinsic growth rate", 0.4, 0.25, 0.55, "yr^-1",
            :empirical, ["Smith2022"], "Focal kelp", "Field experiment"
        )
        p_meta = MP.LiteratureParameter(
            :surv, "Juvenile survival", 0.6, 0.45, 0.75, "dimensionless",
            :meta_analysis, ["Jones2021"], "Temperate reefs", "REML synthesis"
        )
        p_proxy = MP.LiteratureParameter(
            :disp, "Dispersal kernel scale", 1.5, 0.8, 2.5, "km",
            :proxy_taxon, ["Lee2020"], "Sister species", "Transferred from congener"
        )
        p_gap = MP.LiteratureParameter(
            :gxe_corr, "Wild GxE correlation", 0.5, 0.1, 0.9, "dimensionless",
            :knowledge_gap, String[], "Focal kelp", "Not yet measured in field"
        )
        gap_rec = MP.KnowledgeGap(
            :gap_gxe, :gxe_corr, "No wild GxE assay", "Attenuates selection response",
            "Credal interval", "Reciprocal transplant trial", :high
        )

        led_emp = MP.EvidenceLedger(:demog, "Demography", "Kelp", [p_emp, p_meta], MP.KnowledgeGap[])
        led_proxy = MP.EvidenceLedger(:dispersal, "Dispersal", "Kelp", [p_proxy], MP.KnowledgeGap[])
        led_gap = MP.EvidenceLedger(:adaptation, "Adaptation", "Kelp", [p_emp, p_gap], [gap_rec])

        lat_emp = CE.ProvenanceGradeLattice(led_emp)
        lat_gap = CE.ProvenanceGradeLattice(led_gap)
        @test lat_emp.composite_grade === :meta_analysis
        @test lat_gap.composite_grade === :knowledge_gap
        @test CE.meet_evidence_grade(p_emp, p_proxy) === :proxy_taxon
        @test CE.meet_evidence_grade(p_emp, p_gap) === :knowledge_gap
        @test CE.meet_evidence_grade(led_emp) === :meta_analysis
        @test CE.meet_evidence_grade(led_gap) === :knowledge_gap
        @test CE.compose(lat_emp, lat_gap).composite_grade === :knowledge_gap

        b1 = RC.coarsening_bound(:field, :demog, 0.04; metric = :tv)
        pipe = CE.EcologicalPipeline(:kelp_pipe, [:demog], [b1])
        enr = CE.provenance_enriched_pipeline(pipe, led_gap)
        @test enr.composite_grade === :knowledge_gap
        @test enr.has_knowledge_gap
        @test enr.n_knowledge_gaps == 1
        @test enr.non_empirical_share ≈ MP.non_empirical_share(led_gap) atol = 1.0e-12

        mono = CE.check_provenance_monotonicity([led_emp, led_proxy, led_gap])
        @test mono.all_pass
        @test mono.monotonic_downward
        @test mono.gap_absorbing
        @test mono.prefix_grades == [:meta_analysis, :proxy_taxon, :knowledge_gap]
        @test mono.composite_grade === :knowledge_gap

        # Direct provenance-pooling-bound/1 export from EvidenceLedger
        txt_pp_led = CE.export_provenance_pooling_certificate(
            nothing, led_emp,
            Rational{Int}[1 // 2, 3 // 2], Rational{Int}[1 // 4, 1 // 2]
        )
        @test JSON.parse(txt_pp_led)["composite_grade"] == "meta_analysis"
    end

    @testset "12. EcologicalMetaAnalysis: MetaPoolingFunctor, Transfer Cospan & Cert" begin
        lean_bin = joinpath(
            @__DIR__, "..", "..", "proofs", ".lake", "build", "bin",
            "check_certificate"
        )
        has_lean_bin = isfile(lean_bin)

        yi = [0.5, 1.5, 2.5]
        vi = [0.25, 0.5, 1.0]
        res_fe = EMA.fit_meta_analysis(yi, vi; method = :FE)
        res_re = EMA.fit_meta_analysis(yi, vi; method = :REML)

        F_fe = CE.meta_pooling_morphism(res_fe)
        @test F_fe isa CE.MetaPoolingFunctor{Float64}
        @test F_fe.pooled_mean ≈ res_fe.mu atol = 1.0e-12
        @test F_fe.pooled_variance ≈ res_fe.se^2 atol = 1.0e-12
        @test CE.check_pooling_convexity(res_fe).all_pass
        @test CE.check_pooling_convexity(res_re).all_pass

        L_ma = CE.as_lawvere_category(res_re)
        @test CE.check_lawvere_axioms(L_ma).all_pass
        @test L_ma.symmetric

        # ProxyTransferModel -> OpenTransferCospan + gluing
        ptm1 = EMA.apply_proxy_transfer(
            res_re, -0.2, 0.3;
            variance_inflation = 1.5,
            source_taxon = "Acropora_millepora",
            target_taxon = "Acropora_cervicornis"
        )
        ptm2 = EMA.apply_proxy_transfer(
            res_re, -0.1, 0.2;
            variance_inflation = 1.25,
            source_taxon = "Acropora_cervicornis",
            target_taxon = "Acropora_palmata"
        )
        tc1 = CE.meta_transfer_cospan(ptm1)
        tc2 = CE.meta_transfer_cospan(ptm2)
        @test tc1 isa CE.OpenTransferCospan
        @test CE.dom(tc1) == CE.EcologyInterface([:Acropora_millepora])
        @test CE.codom(tc1) == CE.EcologyInterface([:Acropora_cervicornis])
        @test tc1.predictive_sd ≈ ptm1.predictive_sd atol = 1.0e-12

        tc_glued = CE.compose(tc1, tc2)
        @test CE.dom(tc_glued) == CE.EcologyInterface([:Acropora_millepora])
        @test CE.codom(tc_glued) == CE.EcologyInterface([:Acropora_palmata])
        @test tc_glued.shift_lower ≈ -0.3 atol = 1.0e-12
        @test tc_glued.shift_upper ≈ 0.5 atol = 1.0e-12
        @test tc_glued.variance_inflation ≈ 1.875 atol = 1.0e-12
        @test CE.check_lawvere_axioms(CE.as_lawvere_category(ptm1)).all_pass

        # Direct provenance-pooling-bound/1 certificate from MetaAnalysisResult + Lean check
        txt_pp = CE.export_provenance_pooling_certificate(
            nothing, [:empirical, :meta_analysis, :proxy_taxon], res_fe
        )
        parsed_pp = JSON.parse(txt_pp)
        @test parsed_pp["schema"] == CE.PROVENANCE_POOLING_CERTIFICATE_SCHEMA
        @test parsed_pp["composite_grade"] == "proxy_taxon"
        @test parsed_pp["pooled_mean"] == "15/14"
        @test parsed_pp["pooled_variance"] == "1/7"
        if has_lean_bin
            p = tempname() * ".json"
            write(p, txt_pp)
            try
                @test success(Cmd([lean_bin, p]))
            finally
                rm(p; force = true)
            end
        end
    end

    @testset "13. EcologicalCausalInference: Markov Intervention Functor & Transportability" begin
        dag = ECI.CausalDAG(
            [:L, :X, :M, :Y],
            [:L => :X, :L => :Y, :X => :M, :M => :Y]
        )
        admg = ECI.ADMG(
            [:L, :X, :M, :Y],
            [:L => :X, :L => :Y, :X => :M, :M => :Y],
            [(:X, :Y)]
        )
        diag_dag = CE.markov_intervention_diagram(dag, :X)
        diag_admg = CE.markov_intervention_diagram(admg, :X)
        @test diag_dag isa CE.MarkovInterventionDiagram
        @test diag_admg isa CE.MarkovInterventionDiagram
        @test CE.check_do_naturality(diag_dag; second_treatment = :M).all_pass
        @test CE.check_do_naturality(admg, :X; second_treatment = :M).all_pass
        @test isempty(diag_admg.mutilated_bidirected)
        @test diag_admg.raw_swig isa ECI.SWIG

        L_dag = CE.as_lawvere_category(dag)
        @test CE.check_lawvere_axioms(L_dag).all_pass
        @test L_dag.dist[2, 4] == 2.0 # :X -> :M -> :Y
        @test isinf(L_dag.dist[4, 2])
        @test CE.check_lawvere_axioms(CE.as_lawvere_category(diag_admg.raw_swig)).all_pass

        # Bareinboim-Pearl SelectionDiagram -> TransportabilityMorphism (1-arg & 3-arg)
        sd_graph = ECI.CausalDAG(
            [:S, :Z, :X, :Y],
            [:S => :Z, :Z => :Y, :X => :Y]
        )
        sd = ECI.SelectionDiagram(sd_graph, [:S])
        tm_struct = CE.transportability_morphism(sd; source_name = :reef_a, target_name = :reef_b)
        @test tm_struct isa CE.TransportabilityMorphism
        @test CE.dom(tm_struct) === :reef_a
        @test CE.codom(tm_struct) === :reef_b
        @test tm_struct.shifted_mechanisms == [:Z]

        tm_rw = CE.transportability_morphism(
            sd, :X, :Y; source_name = :reef_a, target_name = :reef_b
        )
        @test tm_rw.transportable
        @test tm_rw.mode === :reweighted
        @test tm_rw.reweight_set == [:Z]

        sd_direct = ECI.SelectionDiagram(ECI.CausalDAG([:X, :Y], [:X => :Y]), Symbol[])
        tm_dir = CE.transportability_morphism(
            sd_direct, :X, :Y; source_name = :reef_b, target_name = :reef_c
        )
        @test tm_dir.transportable
        @test tm_dir.mode === :direct
        tm_chain = CE.compose(tm_rw, tm_dir)
        @test CE.dom(tm_chain) === :reef_a
        @test CE.codom(tm_chain) === :reef_c
        @test tm_chain.transportable
    end

    @testset "14. AssistedAdaptationDesign: SelectionTradeoffOptic & Ryman-Laikre Monoid" begin
        G0 = [0.5 -0.12; -0.12 0.4]
        P0 = [1.0 -0.12; -0.12 1.0]
        prog = AAD.SelectionProgramme(
            G0, P0;
            trait_names = [:heat_tol, :survival],
            economic_weights = [1.0, 0.0],
            truncation_fraction = 0.2,
            n_generations = 5,
            ne = 30.0,
            ploidy = 2,
            bulmer = true,
            r_G_wild = [0.75, 0.85],
            target_traits = [1]
        )
        opt = CE.selection_tradeoff_optic(prog)
        @test opt isa CE.SelectionTradeoffOptic
        @test opt.raw isa AAD.SelectionTrajectory
        @test opt.cumulative_response[1] > 0.0
        @test opt.pleiotropic_load >= 0.0
        @test 0.0 < opt.variance_retention < 1.0
        @test CE.directional_adaptive_variance(CE.as_adaptive_functor(opt)) > 0.0

        bm_prog = CE.bottleneck_monoid(prog)
        @test length(bm_prog) == 5
        @test CE.check_bottleneck_bound(bm_prog).all_pass

        # AGF trajectory + Ryman-Laikre split-population refuge bottleneck composition
        agf = AAD.AssistedGeneFlowModel(; n_generations = 6, N0 = 200.0, migration_rate = 0.05)
        agf_traj = AAD.simulate_agf(agf)
        bm_agf = CE.bottleneck_monoid(agf_traj)
        @test length(bm_agf) == 6
        @test CE.check_bottleneck_bound(bm_agf).all_pass

        split1 = AAD.optimal_broodstock_split(100.0, 15.0, x -> x; min_ne_ratio = 0.5)
        split2 = AAD.optimal_broodstock_split(80.0, 20.0, x -> x; min_ne_ratio = 0.5)
        bm_rl = CE.compose_adaptation_bottlenecks([split1, split2]; n_generations = 2, ploidy = 2)
        @test bm_rl isa CE.BottleneckRetentionMonoid
        @test length(bm_rl) == 4
        bm_s1 = CE.bottleneck_monoid(split1; n_generations = 2, ploidy = 2)
        bm_s2 = CE.bottleneck_monoid(split2; n_generations = 2, ploidy = 2)
        @test CE.cumulative_retention(bm_rl) ≈
            CE.cumulative_retention(bm_s1) * CE.cumulative_retention(bm_s2) atol = 1.0e-12
        @test CE.cumulative_retention(bm_rl) <= min(
            CE.cumulative_retention(bm_s1), CE.cumulative_retention(bm_s2)
        )
        @test CE.check_bottleneck_bound(bm_rl).all_pass
    end

    @testset "15. EcologicalSensitivity: ShapleyAllocationFunctor & VOI Naturality" begin
        beta = [1.5, 0.8, 0.3]
        Sigma = [
            1.0 0.6 0.2;
            0.6 1.0 0.4;
            0.2 0.4 1.0
        ]
        sh_res = ES.linear_gaussian_shapley(beta, Sigma; names = [:temp, :salinity, :nutrient])
        F_sh = CE.shapley_allocation_functor(sh_res)
        @test F_sh isa CE.ShapleyAllocationFunctor{Float64}
        @test length(F_sh) == 3
        @test F_sh.parameters == [:temp, :salinity, :nutrient]

        eff = CE.check_shapley_efficiency(sh_res; atol = 1.0e-9)
        @test eff.all_pass
        @test eff.efficiency_holds
        @test eff.nonneg
        @test eff.bounded
        @test eff.sum_shapley ≈ 1.0 atol = 1.0e-12

        # Epistemic VOI naturality check (aligned vs priority inversion)
        nat_aligned = CE.check_sensitivity_voi_naturality(sh_res, [12.0, 5.0, 1.0])
        @test nat_aligned.all_pass
        @test nat_aligned.natural
        @test nat_aligned.n_inversions == 0
        @test nat_aligned.kendall_tau ≈ 1.0 atol = 1.0e-12

        nat_inverted = CE.check_sensitivity_voi_naturality(sh_res, [0.0, 2.0, 10.0])
        @test !nat_inverted.all_pass
        @test !nat_inverted.natural
        @test nat_inverted.n_inversions == 3

        # SensitivityVOIComparison direct wrapper
        rows = [
            ES.SensitivityVOIRow(:nutrient, :epistemic, 0.2, 0.2, 0.2, sh_res.shapley[3], 10.0, 0.1, 0.8, 3, 1, 2),
            ES.SensitivityVOIRow(:salinity, :epistemic, 0.5, 0.5, 0.5, sh_res.shapley[2], 2.0, 0.1, 0.2, 2, 2, 0),
            ES.SensitivityVOIRow(:temp, :aleatory, 0.9, 0.9, 0.9, sh_res.shapley[1], 0.0, 0.0, 0.0, 1, 3, -2),
        ]
        comp = ES.SensitivityVOIComparison(
            12.0, 0.1, :gam, :shapley, -1.0, -1.0, -1.0, -1.0, rows,
            ES.PriorityInversion[], true
        )
        nat_comp = CE.check_sensitivity_voi_naturality(comp)
        @test !nat_comp.all_pass
        @test nat_comp.n_inversions == 3
    end

    @testset "16. Wave 8 Contested Concepts: BiodiversityDashboard & CommitmentLedger Bridges" begin
        lean_bin = joinpath(
            @__DIR__, "..", "..", "proofs", ".lake", "build", "bin",
            "check_certificate"
        )
        has_lean_bin = isfile(lean_bin)

        # Conservation trolley communities:
        # - site_rare: 6 species (1 dominant + 5 rare) => high richness (q=0), low Simpson (q=2)
        # - site_even: 4 perfectly even species => lower richness (q=0), higher Simpson (q=2)
        comm_trolley = [
            95.0 1.0 1.0 1.0 1.0 1.0;
            25.0 25.0 25.0 25.0 0.0 0.0
        ]
        dash_trolley = BM.biodiversity_dashboard(
            comm_trolley;
            q_orders = [0.0, 1.0, 2.0],
            site_names = [:site_rare, :site_even],
            species_names = [:sp1, :sp2, :sp3, :sp4, :sp5, :sp6]
        )
        P_dash = CE.conception_presheaf(dash_trolley; include_dark = true)
        @test P_dash isa CE.ConceptionPresheaf{Float64}
        @test P_dash.actions == [:site_rare, :site_even]
        @test :taxonomic_richness in P_dash.conceptions
        @test :taxonomic_shannon in P_dash.conceptions
        @test :taxonomic_simpson in P_dash.conceptions
        @test :dark_inclusive_richness in P_dash.conceptions
        @test isempty(CE.conception_global_sections(P_dash))

        rep_dash = CE.check_conceptual_slippage(P_dash)
        @test rep_dash isa CE.ConceptualSlippageReport{Float64}
        @test !rep_dash.all_pass
        @test rep_dash.max_slippage > 0.0
        @test !isempty(rep_dash.slipping_pairs)

        # Live Lean round-trip of dashboard-derived conception-slippage/1 certificate
        txt_cs = CE.export_conception_slippage_certificate(P_dash)
        parsed_cs = JSON.parse(txt_cs)
        @test parsed_cs["schema"] == CE.CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA
        @test parsed_cs["global_section"] === nothing
        if has_lean_bin
            p = tempname() * ".json"
            write(p, txt_cs)
            try
                @test success(Cmd([lean_bin, p]))
            finally
                rm(p; force = true)
            end
        end

        # Unanimous dashboard where site_rich_even dominates on every Hill order
        comm_unam = [
            25.0 25.0 25.0 25.0;
            90.0 10.0 0.0 0.0
        ]
        dash_unam = BM.biodiversity_dashboard(
            comm_unam;
            q_orders = [0.0, 1.0, 2.0],
            site_names = [:site_dominant, :site_poor]
        )
        P_unam = CE.conception_presheaf(dash_unam; include_dark = false)
        @test CE.conception_global_sections(P_unam) == [:site_dominant]
        rep_unam = CE.check_conceptual_slippage(P_unam)
        @test rep_unam.all_pass
        @test rep_unam.max_slippage == 0.0

        # Vector{BM.SpeciesContributionProfile} -> ConceptionPresheaf
        profs = BM.SpeciesContributionProfile[
            BM.species_contributions(comm_trolley[1, :]; metric = :richness),
            BM.species_contributions(comm_trolley[1, :]; metric = :shannon),
            BM.species_contributions(comm_trolley[1, :]; metric = :simpson),
        ]
        P_prof = CE.conception_presheaf(profs)
        @test P_prof isa CE.ConceptionPresheaf{Float64}
        @test P_prof.conceptions == [:richness, :shannon, :simpson]
        @test length(P_prof.actions) == 6
        rep_prof = CE.check_conceptual_slippage(P_prof)
        @test rep_prof isa CE.ConceptualSlippageReport{Float64}
        @test !rep_prof.all_pass

        # ModelProvenance.CommitmentLedger -> commitment_presheaf_audit (contested vs unanimous)
        c_weight = MP.ConceptualCommitment(
            :hill_order;
            concept = :biodiversity,
            layer = :representational,
            dimension = :element_weighting,
            chosen = "Hill order q = 1 (Shannon)",
            alternatives = ["Hill order q = 0 (richness)", "Hill order q = 2 (Simpson)"],
            justification = "Balances rare and dominant taxa.",
            citations = ["NewmanPeresNeto2026"]
        )
        c_scope = MP.ConceptualCommitment(
            :dark_scope;
            concept = :biodiversity,
            layer = :substantive,
            dimension = :membership_scope,
            chosen = "Observed local species only",
            alternatives = ["Observed plus Beals dark diversity"],
            justification = "Statutory survey scope.",
            citations = ["NewmanPeresNeto2026"]
        )
        c_tech = MP.ConceptualCommitment(
            :estimator;
            concept = :biodiversity,
            layer = :technical,
            dimension = :element_weighting,
            chosen = "Chao-Jost coverage standardisation",
            alternatives = ["Raw plug-in Hill numbers"],
            justification = "Reduces sample-size bias.",
            citations = ["Chao2014"]
        )
        ledger = MP.CommitmentLedger("TrolleyReservePrioritisation", [c_weight, c_scope, c_tech])

        audit_contested = CE.commitment_presheaf_audit(ledger, P_dash)
        @test !audit_contested.all_pass
        @test audit_contested.contestation_regime === :essentially_contested
        @test isempty(audit_contested.global_sections)
        @test audit_contested.annotated_ledger isa MP.CommitmentLedger
        @test audit_contested.annotated_ledger[:hill_order].consequential === true
        @test audit_contested.annotated_ledger[:dark_scope].consequential === true
        @test audit_contested.annotated_ledger[:estimator].consequential === nothing
        @test ledger[:hill_order].consequential === nothing # non-mutating!
        @test audit_contested.n_consequential == 2

        audit_unam = CE.commitment_presheaf_audit(ledger, P_unam)
        @test audit_unam.all_pass
        @test audit_unam.contestation_regime === :unanimous
        @test audit_unam.global_sections == [:site_dominant]
        @test audit_unam.annotated_ledger[:hill_order].consequential === false
        @test audit_unam.annotated_ledger[:dark_scope].consequential === false
        @test audit_unam.annotated_ledger[:estimator].consequential === nothing
        @test audit_unam.n_consequential == 0
    end

    @testset "17. Wave 9 LogicalEcologicalNetworks: OpenPetriCospan, MassAction = BooleCube, Sign Naturality & gLV StockFlow" begin
        lean_bin = joinpath(
            @__DIR__, "..", "..", "proofs", ".lake", "build", "bin",
            "check_certificate"
        )
        has_lean_bin = isfile(lean_bin)

        # 1. Exact commuting functor square MassAction ∘ F_Petri^minterm = BooleCube
        dry = LEN.dryland_vsw_network()
        pn_dry = CE.to_petri_net(dry; tau = Rational{BigInt}[1 // 1, 2 // 1, 3 // 2])
        @test pn_dry isa CE.OpenPetriCospan{Rational{BigInt}}
        @test CE.apex(pn_dry) isa CE.PetriNet
        @test length(CE.dom(pn_dry)) == 6     # 3 exogenous inputs × (off, on)
        @test length(CE.codom(pn_dry)) == 6   # 3 endogenous vars × (off, on)

        comm_dry_bool = CE.check_boolecube_petri_commutation(
            dry;
            encoding = :minterm,
            tau = Rational{BigInt}[1 // 1, 2 // 1, 3 // 2],
            inputs = (P = 0 // 1, R = 1 // 1, A = 0 // 1),
            atol = 0
        )
        @test comm_dry_bool.all_pass
        @test comm_dry_bool.max_defect == 0 // 1
        @test comm_dry_bool.pinvariant_pass
        @test comm_dry_bool.vertex_correspondence_pass
        @test comm_dry_bool.encoding === :minterm

        # Fractional continuous exogenous inputs also commute identically over Rational{BigInt}
        comm_dry_cont = CE.check_boolecube_petri_commutation(
            dry;
            encoding = :minterm,
            tau = Rational{BigInt}[1 // 1, 3 // 2, 2 // 1],
            inputs = (P = 1 // 4, R = 3 // 5, A = 1 // 2),
            atol = 0
        )
        @test comm_dry_cont.all_pass
        @test comm_dry_cont.max_defect == 0 // 1

        # All remaining benchmark networks commute with exact 0 defect under :minterm
        for bn in (
                LEN.not_oscillator_network(),
                LEN.running_rule_network(),
                LEN.dague_threshold_network(),
                LEN.pauleve_ffl_network(),
                LEN.protist_disassembly_network(),
            )
            tau_q = fill(Rational{BigInt}(1, 1), length(bn.variables))
            res = CE.check_boolecube_petri_commutation(bn; encoding = :minterm, tau = tau_q, atol = 0)
            @test res.all_pass
            @test res.max_defect == 0 // 1
            @test res.pinvariant_pass
            @test res.vertex_correspondence_pass
        end

        # 2. Overlapping :clause encoding preserves P-invariants yet reveals syntax-dependence defect!
        rr = LEN.running_rule_network() # Z+ = (A & !B) | C (overlapping clauses)
        comm_rr_clause = CE.check_boolecube_petri_commutation(
            rr;
            encoding = :clause,
            tau = Rational{BigInt}[1 // 1],
            inputs = (A = 1 // 2, B = 1 // 4, C = 1 // 2),
            atol = 0
        )
        @test comm_rr_clause.pinvariant_pass
        @test !comm_rr_clause.all_pass
        @test comm_rr_clause.max_defect > 0
        @test comm_rr_clause.encoding === :clause

        # Syntax-equivalent formulas A vs A | (A & B): :minterm is invariant, :clause diverges
        A_var, B_var = LEN.bvar(:A), LEN.bvar(:B)
        bn_simple = LEN.BooleanNetwork([LEN.BooleanRule(:Y, A_var)]; inputs = [:A, :B])
        bn_redund = LEN.BooleanNetwork([LEN.BooleanRule(:Y, A_var | (A_var & B_var))]; inputs = [:A, :B])
        @test CE.check_boolecube_petri_commutation(
            bn_simple; encoding = :minterm, tau = Rational{BigInt}[1 // 1],
            inputs = (A = 1 // 2, B = 1 // 2), atol = 0
        ).max_defect == 0 // 1
        @test CE.check_boolecube_petri_commutation(
            bn_redund; encoding = :minterm, tau = Rational{BigInt}[1 // 1],
            inputs = (A = 1 // 2, B = 1 // 2), atol = 0
        ).max_defect == 0 // 1
        @test CE.check_boolecube_petri_commutation(
            bn_simple; encoding = :clause, tau = Rational{BigInt}[1 // 1],
            inputs = (A = 1 // 2, B = 1 // 2), atol = 0
        ).all_pass
        @test !CE.check_boolecube_petri_commutation(
            bn_redund; encoding = :clause, tau = Rational{BigInt}[1 // 1],
            inputs = (A = 1 // 2, B = 1 // 2), atol = 0
        ).all_pass

        # Open Petri composition of coupled Boolean modules
        bn_up = LEN.BooleanNetwork([LEN.BooleanRule(:M, LEN.bvar(:U))]; inputs = [:U])
        bn_dn = LEN.BooleanNetwork([LEN.BooleanRule(:Y, LEN.bvar(:M))]; inputs = [:M])
        p_up = CE.to_petri_net(bn_up; tau = Rational{BigInt}[1 // 1])
        p_dn = CE.to_petri_net(bn_dn; tau = Rational{BigInt}[2 // 1])
        p_chain = CE.compose(p_up, p_dn)
        @test p_chain isa CE.OpenPetriCospan{Rational{BigInt}}
        @test CE.dom(p_chain) == CE.EcologyInterface([:U_off, :U_on])
        @test CE.codom(p_chain) == CE.EcologyInterface([:Y_off, :Y_on])
        @test CE.nparts(CE.apex(p_chain), :S) == 6 # U, M, Y each (off, on)

        # 3. Sign-functor naturality across BooleCube, HillCube, non-unate XOR & sign violation
        for bn in (
                dry,
                LEN.camargue_marsh_network(),
                LEN.protist_disassembly_network(),
                LEN.not_oscillator_network(),
            )
            bc = LEN.boole_cube(bn)
            hc = LEN.hill_cube(bn; n = 3.0, k = 0.5, normalized = true)
            nat_bc = CE.check_sign_functor_naturality(bn, bc)
            nat_hc = CE.check_sign_functor_naturality(bn, hc)
            @test nat_bc.all_pass
            @test nat_bc.n_failed_edges == 0
            @test nat_bc.n_unate_edges > 0
            @test nat_hc.all_pass
            @test nat_hc.n_failed_edges == 0
        end

        # Non-unate XOR network: indeterminate edges cleanly tracked
        bn_xor = LEN.BooleanNetwork(
            [
                LEN.BooleanRule(:X1, LEN.bvar(:X1)),
                LEN.BooleanRule(:X2, LEN.bvar(:X2)),
                LEN.BooleanRule(:Y, LEN.bvar(:X1) ⊻ LEN.bvar(:X2)),
            ]
        )
        nat_xor = CE.check_sign_functor_naturality(bn_xor, LEN.boole_cube(bn_xor))
        @test nat_xor.all_pass
        @test nat_xor.n_indeterminate_edges == 2

        # Mismatched realization with flipped regulatory polarity must fail sign naturality
        bn_pos = LEN.BooleanNetwork(
            [LEN.BooleanRule(:A, LEN.bvar(:A)), LEN.BooleanRule(:B, LEN.bvar(:A))]
        )
        bn_neg = LEN.BooleanNetwork(
            [LEN.BooleanRule(:A, LEN.bvar(:A)), LEN.BooleanRule(:B, !LEN.bvar(:A))]
        )
        nat_bad = CE.check_sign_functor_naturality(bn_pos, LEN.boole_cube(bn_neg))
        @test !nat_bad.all_pass
        @test nat_bad.n_failed_edges == 1
        @test nat_bad.max_defect > 0.5

        # 4. LotkaVolterraRealization -> OpenStockFlowCospan (absorbing vs open immigration)
        srn_pp = LEN.SignedRankedNetwork(
            [:prey, :pred],
            [0 1; -1 0] # [src, dst]: prey -> pred (+), pred -> prey (-)
        )
        lv_closed = LEN.lotka_volterra_realization(
            srn_pp;
            r = [1.0, -0.4],
            A = [-0.2 -0.8; 0.5 -0.1], # [target, source]
            immigration = [0.0, 0.0]
        )
        sf_closed = CE.to_stockflow_net(lv_closed; name = :pp_closed)
        @test sf_closed isa CE.OpenStockFlowCospan
        @test CE.is_mass_conserving(sf_closed)
        @test isempty(CE.dom(sf_closed)) # absorbing zero boundary -> closed dom
        @test CE.codom(sf_closed) == CE.EcologyInterface([:prey, :pred])
        @test sf_closed.raw === lv_closed
        @test CE.open_stock_flow_cospan(lv_closed) isa CE.OpenStockFlowCospan

        lv_open = LEN.lotka_volterra_realization(
            srn_pp;
            r = [1.0, -0.4],
            A = [-0.2 -0.8; 0.5 -0.1],
            immigration = [0.3, 0.05]
        )
        sf_open = CE.to_stockflow_net(lv_open; name = :pp_open)
        @test sf_open isa CE.OpenStockFlowCospan
        @test CE.is_mass_conserving(sf_open)
        @test CE.dom(sf_open) == CE.EcologyInterface([:environment])
        @test CE.codom(sf_open) == CE.EcologyInterface([:prey, :pred])
        @test CE.is_mass_conserving(CE.otimes(sf_closed, sf_open))

        # 5. Direct BooleanNetwork -> boolean-petri-correspondence/1 Lean round-trip
        txt_dry = CE.export_boolean_petri_certificate(
            dry, Rational{BigInt}[1 // 3, 1 // 2, 2 // 3];
            tau = Rational{BigInt}[1 // 1, 2 // 1, 3 // 2],
            inputs = (P = false, R = true, A = false)
        )
        parsed_dry = JSON.parse(txt_dry)
        @test parsed_dry["schema"] == CE.BOOLEAN_PETRI_CERTIFICATE_SCHEMA
        @test parsed_dry["n_vars"] == 3
        @test parsed_dry["fixed_points"] == [0, 7] # bistable bare (0,0,0) and vegetated (1,1,1)
        @test parsed_dry["petri_rhs"] == parsed_dry["boolecube_rhs"]
        if has_lean_bin
            p = tempname() * ".json"
            write(p, txt_dry)
            try
                @test success(Cmd([lean_bin, p]))
            finally
                rm(p; force = true)
            end
        end
    end

    @testset "18. Wave 11 EcologicalKnowledgeGraphs: EcoKnowledgeGraph & BBNetModel -> EcologicalGraph ACSet, OpenKnowledgeGraphCospan, Provenance & Lawvere" begin
        # 1. Marine food web KG: relation-filtered ACSet & OpenKnowledgeGraphCospan
        mw = EKG.marine_food_web_kg()
        g_feeds = CE.to_ecological_graph(mw; relations = :feeds_on, include_isolated = false)
        @test g_feeds isa CE.EcologicalGraph
        @test CE.nparts(g_feeds, :Node) == 14 # 14 species in feeding web
        @test CE.nparts(g_feeds, :Edge) == 18 # 18 directed :feeds_on links
        @test all(
            CE.subpart(g_feeds, e, :ename) === :feeds_on for e in CE.parts(g_feeds, :Edge)
        )

        # Multi-relation subset (:feeds_on + symmetric :competes_with)
        g_inter = CE.to_ecological_graph(
            mw; relations = [:feeds_on, :competes_with], include_isolated = false
        )
        @test CE.nparts(g_inter, :Node) == 14
        @test CE.nparts(g_inter, :Edge) == 22 # 18 feeds_on + 4 directed competes_with
        rels_present = Set(
            CE.subpart(g_inter, e, :ename) for e in CE.parts(g_inter, :Edge)
        )
        @test rels_present == Set([:feeds_on, :competes_with])

        # OpenKnowledgeGraphCospan preserves entity labels, kinds, relation types, ports & provenance
        c_mw = CE.to_open_ecological_graph(mw; relations = :feeds_on, include_isolated = false)
        @test c_mw isa CE.OpenKnowledgeGraphCospan
        @test c_mw isa CE.AbstractOpenEcologicalSystem
        @test CE.apex(c_mw) isa CE.EcologicalGraph
        @test c_mw.node_labels[:orca] == "Killer Whale"
        @test c_mw.node_labels[:kelp] == "Oarweed Kelp"
        @test c_mw.node_kinds[:orca] === :Species
        @test c_mw.edge_relations == fill(:feeds_on, 18)
        @test CE.dom(c_mw) == CE.EcologyInterface([:orca, :common_starfish])
        @test Set(CE.codom(c_mw).ports) == Set([:kelp, :phytoplankton, :coralline_algae])
        @test c_mw.evidence_ledger === mw.evidence_ledger
        @test c_mw.commitment_ledger === mw.commitment_ledger
        @test c_mw.raw === mw

        # Alias open_knowledge_graph_cospan matches to_open_ecological_graph
        c_mw_alias = CE.open_knowledge_graph_cospan(
            mw; relations = :feeds_on, include_isolated = false
        )
        @test CE.nparts(CE.apex(c_mw_alias), :Node) == CE.nparts(CE.apex(c_mw), :Node)
        @test CE.nparts(CE.apex(c_mw_alias), :Edge) == CE.nparts(CE.apex(c_mw), :Edge)
        @test c_mw_alias.evidence_ledger === mw.evidence_ledger

        # Direct ProvenanceGradeLattice lift from EcoKnowledgeGraph
        lat_mw = CE.ProvenanceGradeLattice(mw)
        @test lat_mw isa CE.ProvenanceGradeLattice
        @test lat_mw.composite_grade === CE.meet_evidence_grade(mw.evidence_ledger)
        @test length(lat_mw) == length(mw.evidence_ledger.parameters)

        # 2. Ash dieback KG + open composition of two ecological KG subgraphs with provenance merging
        ash = EKG.ash_dieback_kg()
        c_pathogen = CE.to_open_ecological_graph(
            ash;
            relations = [:affects, :secondary_pathogen],
            include_isolated = false,
            left = [:hymenoscyphus_fraxineus],
            right = [:fraxinus_excelsior],
            name = :ash_pathogen_sub,
        )
        c_depend = CE.to_open_ecological_graph(
            ash;
            relations = [:depends_on],
            include_isolated = false,
            left = [:fraxinus_excelsior],
            right = [:lecanora_sublivescens],
            name = :ash_depend_sub,
        )
        c_ash_comp = CE.compose(c_pathogen, c_depend)
        @test c_ash_comp isa CE.OpenKnowledgeGraphCospan
        @test CE.dom(c_ash_comp) == CE.EcologyInterface([:hymenoscyphus_fraxineus])
        @test CE.codom(c_ash_comp) == CE.EcologyInterface([:lecanora_sublivescens])
        @test Set(c_ash_comp.edge_relations) == Set([:affects, :secondary_pathogen, :depends_on])
        @test c_ash_comp.node_labels[:fraxinus_excelsior] == "Common Ash"
        @test c_ash_comp.node_labels[:lecanora_sublivescens] == "Ash Lichen"
        # Same underlying KG ledgers deduplicate cleanly
        @test c_ash_comp.evidence_ledger === ash.evidence_ledger
        @test c_ash_comp.commitment_ledger === ash.commitment_ledger

        # Parallel monoidal composition across two distinct KGs retains BOTH ledgers
        c_both = CE.otimes(c_mw, c_ash_comp)
        @test c_both.evidence_ledger isa Tuple
        @test length(c_both.evidence_ledger) == 2
        @test c_both.evidence_ledger[1] === mw.evidence_ledger
        @test c_both.evidence_ledger[2] === ash.evidence_ledger
        @test c_both.commitment_ledger isa Tuple
        @test length(c_both.commitment_ledger) == 2

        # 3. Signed BBNetModel -> EcologicalGraph ACSet & OpenKnowledgeGraphCospan
        rs = EKG.rocky_shore_bbnet()
        g_rs = CE.to_ecological_graph(rs)
        @test g_rs isa CE.EcologicalGraph
        @test CE.nparts(g_rs, :Node) == 9
        @test CE.nparts(g_rs, :Edge) == 19
        rs_weights = Float64[CE.subpart(g_rs, e, :weight) for e in CE.parts(g_rs, :Edge)]
        @test all(w -> -4.0 <= w <= 4.0 && w < 0.0, rs_weights)
        @test all(
            CE.subpart(g_rs, e, :ename) === :suppresses for e in CE.parts(g_rs, :Edge)
        )

        mpa = EKG.mpa_bbnet()
        c_mpa = CE.to_open_ecological_graph(mpa)
        @test c_mpa isa CE.OpenKnowledgeGraphCospan
        @test CE.nparts(CE.apex(c_mpa), :Node) == 11
        @test CE.nparts(CE.apex(c_mpa), :Edge) == 28
        @test Set(c_mpa.edge_relations) == Set([:facilitates, :suppresses])
        @test c_mpa.node_labels[:lobster_fishery] == "Lobster fishery"
        @test c_mpa.node_kinds[:revenue] === :Outcome
        @test :revenue in CE.codom(c_mpa).ports
        @test c_mpa.raw === mpa

        # 4. Lawvere category lift for both EcoKnowledgeGraph & BBNetModel
        L_mw = CE.as_lawvere_category(mw; relations = :feeds_on, include_isolated = false)
        @test CE.check_lawvere_axioms(L_mw).all_pass
        @test !L_mw.symmetric
        i_orca = findfirst(==(:orca), L_mw.objects)
        i_phyto = findfirst(==(:phytoplankton), L_mw.objects)
        @test isfinite(L_mw.dist[i_orca, i_phyto])
        @test isinf(L_mw.dist[i_phyto, i_orca])

        L_rs = CE.as_lawvere_category(rs; edge_cost = :unit)
        @test CE.check_lawvere_axioms(L_rs).all_pass
        i_dw = findfirst(==(:dogwhelk), L_rs.objects)
        i_fa = findfirst(==(:fucoid_algae), L_rs.objects)
        @test L_rs.dist[i_dw, i_fa] ≈ 3.0 # dogwhelk -> grazer -> green_algae -> fucoid_algae (3 hops)
        @test isinf(L_rs.dist[i_fa, i_dw])

        @test_throws ArgumentError CE.to_ecological_graph(:not_a_kg)
        @test_throws ArgumentError CE.to_open_ecological_graph(:not_a_kg)
    end
end

using Test
using CategoricalEcology
using Catlab.Programs: @relation
using LinearAlgebra: norm
using SparseArrays: sparse

@testset "Priority 2 Gaps: StockFlow ODE/Laplacian/oapply, Stratification & OpenEcoEvoCospan" begin
    @testset "1. oapply & oapply_stockflow on OpenStockFlowCospan" begin
        # Two patches sharing a transboundary resource pool :R via @relation
        patchA = open_stock_flow_cospan(
            :patchA,
            [:R, :x1, :x2],
            [(:u1, :R, :x1, 0.35), (:u2, :R, :x2, 0.35)];
            left = [:R], right = Symbol[],
        )
        patchB = open_stock_flow_cospan(
            :patchB,
            [:R, :x1, :x2],
            [(:u1, :R, :x1, 0.45), (:u2, :R, :x2, 0.35)];
            left = [:R], right = Symbol[],
        )
        uwd_pool = @relation (pool,) begin
            A(pool)
            B(pool)
        end
        comp = oapply(uwd_pool, Dict(:A => patchA, :B => patchB))
        @test comp isa OpenStockFlowCospan
        @test length(comp.stock_names) == 5 # 1 shared :R + 2 species in A + 2 species in B
        @test is_mass_conserving(comp)
        @test length(comp.left_ports) == 1
        @test size(comp.stoichiometry) == (5, 4)

        comp_named = oapply_stockflow(uwd_pool, Dict(:A => patchA, :B => patchB); name = :shared_watershed)
        @test comp_named.name === :shared_watershed
        @test comp_named.stock_names == comp.stock_names
        @test comp_named.stoichiometry == comp.stoichiometry

        # 3-patch linear chain via @relation
        seg1 = open_stock_flow_cospan(:s1, [:a, :b], [(:f1, :a, :b, 0.5)]; left = [:a], right = [:b])
        seg2 = open_stock_flow_cospan(:s2, [:b, :c], [(:f2, :b, :c, 0.8)]; left = [:b], right = [:c])
        uwd_chain = @relation (inlet, outlet) begin
            west(inlet, mid)
            east(mid, outlet)
        end
        chain = oapply(uwd_chain, Dict(:west => seg1, :east => seg2))
        @test length(chain.stock_names) == 3
        @test length(chain.left_ports) == 2
        @test is_mass_conserving(chain)

        # Error checks on missing box or mismatched port arity
        @test_throws CospanInterfaceError oapply(uwd_chain, Dict(:west => seg1))
        bad_box = open_stock_flow_cospan(:bad, [:a, :b], [(:f, :a, :b, 1.0)]; left = [:a], right = Symbol[])
        @test_throws CospanInterfaceError oapply(uwd_chain, Dict(:west => bad_box, :east => seg2))
    end

    @testset "2. stockflow_ode_rhs, spatial_laplacian_cospan & couple_spatial_stockflow" begin
        # Linear, bilinear, constant, and custom flow laws on OpenStockFlowCospan
        sf = open_stock_flow_cospan(
            :pool_patch,
            [:R, :x1, :x2],
            [(:up1, :R, :x1, 0.35), (:up2, :R, :x2, 0.25), (:rec1, :x1, :R, 0.10)];
            left = [:R], right = [:x1, :x2],
        )
        rhs_lin = stockflow_ode_rhs(sf; rate_law = :linear)
        u0 = [1.0, 0.8, 0.6]
        du_lin = rhs_lin(u0)
        @test sum(du_lin) ≈ 0.0 atol = 1.0e-14 # exact closed mass conservation
        @test du_lin[1] ≈ -0.35 * 1.0 - 0.25 * 1.0 + 0.10 * 0.8 atol = 1.0e-14
        @test du_lin[2] ≈ 0.35 * 1.0 - 0.10 * 0.8 atol = 1.0e-14
        @test du_lin[3] ≈ 0.25 * 1.0 atol = 1.0e-14

        # In-place call matches out-of-place
        du_ip = zeros(3)
        rhs_lin(du_ip, u0, nothing, 0.0)
        @test du_ip ≈ du_lin atol = 1.0e-15

        # Bilinear (consumer-resource uptake c * R * x) + boundary inflow/outflow
        rhs_bi = stockflow_ode_rhs(
            sf; rate_law = :bilinear,
            boundary_inflows = Dict(:R => 1.15),
            boundary_outflows = Dict(:R => 1.0, :x1 => 0.2, :x2 => 0.2),
        )
        du_bi = rhs_bi(u0)
        @test du_bi[1] ≈ 1.15 - 1.0 * u0[1] - 0.35 * u0[1] * u0[2] - 0.25 * u0[1] * u0[3] + 0.10 * u0[2] * u0[1] atol = 1.0e-14

        # Constant steady-state flux mode & custom Holling-II flow_laws override
        rhs_const = stockflow_ode_rhs(sf; rate_law = :constant)
        @test sum(rhs_const(u0)) ≈ 0.0 atol = 1.0e-14
        @test rhs_const(u0)[2] ≈ 0.35 - 0.10 atol = 1.0e-14

        rhs_custom = stockflow_ode_rhs(
            sf; rate_law = :linear,
            flow_laws = Dict(:up1 => (u, p, t) -> 0.5 * u[1] * u[2] / (0.3 + u[1])),
        )
        du_c = rhs_custom(u0)
        @test sum(du_c) ≈ 0.0 atol = 1.0e-14
        @test du_c[2] ≈ 0.5 * u0[1] * u0[2] / (0.3 + u0[1]) - 0.10 * u0[2] atol = 1.0e-14

        # Multi-segment OpenResistorCospan -> Kron-reduced spatial_laplacian_cospan
        # Series resistors of conductance 0.5 and 0.5 => R_eff = 2 + 2 = 4 => G_eff = 0.25
        W_corr = sparse([0.0 0.5 0.0; 0.5 0.0 0.5; 0.0 0.5 0.0])
        corr = open_resistor_cospan(
            :corridor, W_corr, [:PatchA, :SteppingStone, :PatchB];
            left = [:PatchA], right = [:PatchB],
        )
        disp_sf = spatial_laplacian_cospan(
            corr, [:x1, :x2];
            species_conductance = Dict(:x1 => 0.4, :x2 => 0.2),
            reduce_to_ports = true,
        )
        @test disp_sf isa OpenStockFlowCospan
        @test is_mass_conserving(disp_sf)
        @test disp_sf.stock_names == [:x1_PatchA, :x2_PatchA, :x1_PatchB, :x2_PatchB]
        disp_rhs = stockflow_ode_rhs(disp_sf; rate_law = :linear)
        u_disp = [1.0, 0.5, 0.2, 0.9]
        du_disp = disp_rhs(u_disp)
        # Effective conductance G_eff = 0.25 => d_x1 = 0.4 * 0.25 = 0.10, d_x2 = 0.2 * 0.25 = 0.05
        @test du_disp[1] ≈ 0.10 * (0.2 - 1.0) atol = 1.0e-12
        @test du_disp[3] ≈ 0.10 * (1.0 - 0.2) atol = 1.0e-12
        @test du_disp[2] ≈ 0.05 * (0.9 - 0.5) atol = 1.0e-12
        @test du_disp[4] ≈ 0.05 * (0.5 - 0.9) atol = 1.0e-12
        @test sum(du_disp) ≈ 0.0 atol = 1.0e-14

        # Full couple_spatial_stockflow with both compiled and custom nonlinear local RHS
        pA = open_stock_flow_cospan(:A, [:R, :x1, :x2], [(:u1, :R, :x1, 0.3), (:u2, :R, :x2, 0.2)])
        pB = open_stock_flow_cospan(:B, [:R, :x1, :x2], [(:u1, :R, :x1, 0.3), (:u2, :R, :x2, 0.2)])
        sys = couple_spatial_stockflow(
            [pA, pB], corr;
            species_conductance = Dict(:R => 0.0, :x1 => 0.4, :x2 => 0.2),
            reduce_to_ports = true,
            rate_law = :linear,
        )
        @test sys isa SpatialStockFlowSystem
        @test is_mass_conserving(sys.cospan)
        @test length(sys.state_names) == 6
        u_meta = [1.0, 0.8, 0.5, 0.9, 0.2, 0.7]
        du_meta = sys(u_meta)
        @test sum(du_meta) ≈ 0.0 atol = 1.0e-14
        # Compare against direct stockflow_ode_rhs(sys.cospan)
        @test du_meta ≈ stockflow_ode_rhs(sys.cospan; rate_law = :linear)(u_meta) atol = 1.0e-12

        # Custom nonlinear local patch RHS (with Allee sink) + spatial Laplacian
        function nonlinear_patch!(du, u, p, t)
            R, x1, x2 = u[1], u[2], u[3]
            du[1] = 1.15 - R - (0.35 * x1 + 0.35 * x2) * R
            du[2] = x1 * (1.2 * R - 0.5 - 0.9 * x1)
            du[3] = x2 * (1.1 * R - 0.4 - 0.9 * x2) - 0.16 * x2 / (0.22 + x2)
            return du
        end
        sys_nl = couple_spatial_stockflow(
            [pA, pB], corr;
            species_conductance = Dict(:R => 0.0, :x1 => 0.4, :x2 => 0.2),
            reduce_to_ports = true,
            local_rhs = nonlinear_patch!,
        )
        du_nl = sys_nl(u_meta)
        du_a = zeros(3); nonlinear_patch!(du_a, u_meta[1:3], nothing, 0.0)
        du_b = zeros(3); nonlinear_patch!(du_b, u_meta[4:6], nothing, 0.0)
        @test du_nl[1] ≈ du_a[1] atol = 1.0e-12 # R has zero dispersal
        @test du_nl[2] ≈ du_a[2] + 0.10 * (u_meta[5] - u_meta[2]) atol = 1.0e-12
        @test du_nl[3] ≈ du_a[3] + 0.05 * (u_meta[6] - u_meta[3]) atol = 1.0e-12
        @test du_nl[5] ≈ du_b[2] + 0.10 * (u_meta[2] - u_meta[5]) atol = 1.0e-12
    end

    @testset "3. Trait-stratified stock-flow ports (stratify_stockflow)" begin
        # Paper 24 patch: shared :R and :x2, stratified focal :x1 -> :x1_wild, :x1_adapted
        patch = open_stock_flow_cospan(
            :patch,
            [:R, :x1, :x2],
            [(:uptake1, :R, :x1, 0.35), (:uptake2, :R, :x2, 0.35)];
            left = [:R], right = [:x1, :x2],
        )
        strat_patch = stratify_stockflow(
            patch, [:wild, :adapted];
            stratified_stocks = [:x1],
            rate_multipliers = Dict((:uptake1, :wild) => 1.0, (:uptake1, :adapted) => 3.4),
        )
        @test strat_patch isa OpenStockFlowCospan
        @test strat_patch.stock_names == [:R, :x1_wild, :x1_adapted, :x2]
        @test strat_patch.left_ports == [:R]
        @test strat_patch.right_ports == [:x1_wild, :x1_adapted, :x2]
        @test is_mass_conserving(strat_patch)
        @test size(strat_patch.stoichiometry) == (4, 3)

        # Verify shared_stocks complement form produces identical stratification
        strat_patch_sh = stratify_stockflow(
            patch, [:wild, :adapted];
            shared_stocks = [:R, :x2],
            rate_multipliers = Dict((:uptake1, :wild) => 1.0, (:uptake1, :adapted) => 3.4),
        )
        @test strat_patch_sh.stock_names == strat_patch.stock_names
        @test strat_patch_sh.right_ports == strat_patch.right_ports

        # Two-strain pushout across a stratified dispersal corridor yields exact 8-stock system!
        corr_unstrat = open_stock_flow_cospan(
            :corridor,
            [:x1_A, :x2_A, :x1_B, :x2_B],
            [
                (:d1_AB, :x1_A, :x1_B, 0.1), (:d1_BA, :x1_B, :x1_A, 0.1),
                (:d2_AB, :x2_A, :x2_B, 0.1), (:d2_BA, :x2_B, :x2_A, 0.1),
            ];
            left = [:x1_A, :x2_A], right = [:x1_B, :x2_B],
        )
        strat_corr = stratify_stockflow(
            corr_unstrat, [:wild, :adapted];
            stratified_stocks = [:x1_A, :x1_B],
        )
        @test strat_corr.left_ports == [:x1_A_wild, :x1_A_adapted, :x2_A]
        @test strat_corr.right_ports == [:x1_B_wild, :x1_B_adapted, :x2_B]

        patchB_in = open_stock_flow_cospan(
            :patchB,
            [:R, :x1, :x2],
            [(:uptake1, :R, :x1, 0.35), (:uptake2, :R, :x2, 0.35)];
            left = [:x1, :x2], right = [:R],
        )
        strat_patchB = stratify_stockflow(patchB_in, [:wild, :adapted]; stratified_stocks = [:x1])
        two_strain_meta = compose(compose(strat_patch, strat_corr), strat_patchB)
        @test length(two_strain_meta.stock_names) == 8 # exact 8-stock two-strain metacommunity!
        @test is_mass_conserving(two_strain_meta)

        # Trait switching transitions preserve mass conservation
        strat_mut = stratify_stockflow(
            patch, [:wild, :adapted];
            stratified_stocks = [:x1],
            trait_transitions = [(:x1, :wild, :adapted, 0.01)],
        )
        @test size(strat_mut.stoichiometry) == (4, 4)
        @test is_mass_conserving(strat_mut)
    end

    @testset "4. OpenEcoEvoCospan, eco_evo_ode_rhs & coevolutionary_asymmetry_index" begin
        sf = open_stock_flow_cospan(
            :shared_pool,
            [:R, :x1, :x2],
            [(:u1, :R, :x1, 0.35), (:u2, :R, :x2, 0.35)];
            left = [:R], right = [:x1, :x2],
        )
        # Paper 24 co-evolution benchmark: high focal G1 = 0.120 vs low native G2 = 0.028
        F_focal = DirectionalAdaptiveFunctor(
            reshape([0.120], 1, 1), [0.25];
            trait_names = [:z1], environment = :warming, name = :focal,
        )
        F_native = DirectionalAdaptiveFunctor(
            reshape([0.028], 1, 1), [0.25];
            trait_names = [:z2], environment = :warming, name = :native,
        )
        # State-dependent moving-optimum Lande gradients: β_i = 2 σ_i (θ(t) - z_i)
        grad_fn = (x, z, p, t) -> begin
            theta = 0.03 * t
            return [[2.0 * 1.60 * (theta - z[1])], [2.0 * 0.90 * (theta - z[2])]]
        end
        ee = open_eco_evo_cospan(
            sf, [F_focal, F_native];
            species_stocks = [:x1, :x2],
            gradient_map = grad_fn,
            name = :p24_ecoevo,
        )
        @test ee isa OpenEcoEvoCospan
        @test ee isa AbstractOpenEcologicalSystem
        @test ee.species_stocks == [:x1, :x2]
        @test ee.trait_ports == [:x1_z1, :x2_z2]
        @test dom(ee) == EcologyInterface([:R, :x1_z1, :x2_z2])
        @test codom(ee) == EcologyInterface([:x1, :x2, :x1_z1, :x2_z2])
        @test apex(ee) === sf.net
        @test CategoricalEcology.ports(ee).traits == [:x1_z1, :x2_z2]

        # Executable eco_evo_ode_rhs
        rhs! = eco_evo_ode_rhs(ee; rate_law = :linear)
        u_ee = [0.8, 0.7, 0.6, 0.1, 0.05] # [R, x1, x2, z1, z2]
        du_ee = zeros(5)
        rhs!(du_ee, u_ee, nothing, 10.0) # theta = 0.30
        @test sum(du_ee[1:3]) ≈ 0.0 atol = 1.0e-14 # ecological stocks conserved
        @test du_ee[4] ≈ 0.120 * 2.0 * 1.60 * (0.30 - 0.1) atol = 1.0e-14
        @test du_ee[5] ≈ 0.028 * 2.0 * 0.90 * (0.30 - 0.05) atol = 1.0e-14

        # Compose & otimes on OpenEcoEvoCospan
        sf2 = open_stock_flow_cospan(
            :sink, [:x1, :x2, :det], [(:m1, :x1, :det, 0.1), (:m2, :x2, :det, 0.1)];
            left = [:x1, :x2], right = [:det],
        )
        ee2 = open_eco_evo_cospan(sf2, [F_focal]; species_stocks = [:x1], name = :sink_ee)
        ee_comp = compose(ee, ee2)
        @test ee_comp isa OpenEcoEvoCospan
        @test is_mass_conserving(ee_comp.stock_flow)
        @test length(ee_comp.species_stocks) == 2

        ee_par = otimes(ee, ee2)
        @test ee_par isa OpenEcoEvoCospan
        @test length(ee_par.species_stocks) == 3

        # coevolutionary_asymmetry_index on functors and on OpenEcoEvoCospan
        asym_static = coevolutionary_asymmetry_index(
            F_focal, F_native; spillover_sensitivity = 0.85
        )
        @test asym_static.adaptive_variance_focal ≈ 0.120 * 0.25^2 atol = 1.0e-14
        @test asym_static.adaptive_variance_native ≈ 0.028 * 0.25^2 atol = 1.0e-14
        @test asym_static.variance_ratio ≈ 0.120 / 0.028 atol = 1.0e-12
        @test asym_static.asymmetry_index ≈ (0.120 - 0.028) / (0.120 + 0.028) atol = 1.0e-12
        @test asym_static.dominant_species === :focal
        @test asym_static.displacement_risk
        @test asym_static.feedback_amplification ≈ asym_static.asymmetry_index * 0.85 atol = 1.0e-14

        # State-dependent evaluation via OpenEcoEvoCospan
        asym_dyn = coevolutionary_asymmetry_index(
            ee; focal = :x1, native = :x2,
            state = [0.8, 0.7, 0.6], traits = [0.1, 0.05], t = 10.0,
            spillover_sensitivity = 0.35,
        )
        @test asym_dyn.focal_name === :x1
        @test asym_dyn.native_name === :x2
        @test asym_dyn.dominant_species === :x1
        @test asym_dyn.displacement_risk

        # Symmetric species => zero asymmetry index and no displacement risk
        asym_sym = coevolutionary_asymmetry_index(F_native, F_native)
        @test asym_sym.asymmetry_index ≈ 0.0 atol = 1.0e-15
        @test asym_sym.variance_ratio ≈ 1.0 atol = 1.0e-15
        @test asym_sym.dominant_species === :symmetric
        @test !asym_sym.displacement_risk
    end
end

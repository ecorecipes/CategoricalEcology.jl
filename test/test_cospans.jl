using Test
using CategoricalEcology
using Catlab: Catlab
using Catlab.Programs: @relation
using LinearAlgebra
using SparseArrays

@testset "Structured & Decorated Ecological Cospans" begin
    @testset "OpenResistorCospan composition, Kron functoriality & UWD oapply" begin
        # Two 3-node resistor chains: A --(2)--> M --(2)--> B and B --(3)--> N --(6)--> C
        W1 = [
            0.0 2.0 0.0;
            2.0 0.0 2.0;
            0.0 2.0 0.0
        ]
        c1 = open_resistor_cospan(:patch_west, W1, [:A, :M, :B]; left = [:A], right = [:B])

        W2 = [
            0.0 3.0 0.0;
            3.0 0.0 6.0;
            0.0 6.0 0.0
        ]
        c2 = open_resistor_cospan(:patch_east, W2, [:B, :N, :C]; left = [:B], right = [:C])

        @test c1 isa AbstractOpenEcologicalSystem
        @test dom(c1) == EcologyInterface([:A])
        @test codom(c1) == EcologyInterface([:B])
        @test length(feet(c1)) == 2
        @test apex(c1) isa EcologicalGraph

        # Sequential composition: compose(c1, c2) and qualified Catlab.Theories.⋅
        comp = compose(c1, c2)
        @test dom(comp) == EcologyInterface([:A])
        @test codom(comp) == EcologyInterface([:C])
        @test dom(CategoricalEcology.:(⋅)(c1, c2)) == dom(comp)
        @test codom(CategoricalEcology.:(⋅)(c1, c2)) == codom(comp)
        @test dom(Catlab.Theories.:(⋅)(c1, c2)) == dom(comp)
        @test codom(Catlab.Theories.:(⋅)(c1, c2)) == codom(comp)

        # Exact Baez-Fong Kron reduction functoriality:
        # kron(compose(c1, c2)) == kron(compose(kron(c1), kron(c2)))
        k_direct = kron_reduce(comp)
        k_factor = kron_reduce(compose(kron_reduce(c1), kron_reduce(c2)))
        R_direct = effective_resistance_matrix(k_direct)
        R_factor = effective_resistance_matrix(k_factor)
        # Series resistances: (1/2 + 1/2) + (1/3 + 1/6) = 1.0 + 0.5 = 1.5
        @test R_direct[1, 2] ≈ 1.5 atol = 1.0e-12
        @test R_direct ≈ R_factor atol = 1.0e-12

        # Parallel monoidal product otimes and infix ⊗
        par = otimes(c1, c2)
        @test length(dom(par)) == 2
        @test length(codom(par)) == 2
        @test dom(c1 ⊗ c2) == dom(par)
        @test length(dom(c1) ⊗ dom(c2)) == 2

        # Catlab UndirectedWiringDiagram oapply composition
        uwd = @relation (x, z) begin
            west(x, y)
            east(y, z)
        end
        uwd_comp = oapply(uwd, Dict(:west => c1, :east => c2))
        R_uwd = effective_resistance_matrix(kron_reduce(uwd_comp))
        @test R_uwd[1, 2] ≈ 1.5 atol = 1.0e-12

        # Interface mismatch throws CospanInterfaceError
        c_bad = open_resistor_cospan(:two_in, W1, [:A, :M, :B]; left = [:A, :M], right = [:B])
        @test_throws CospanInterfaceError compose(c1, c_bad)
    end

    @testset "OpenReserveCospan & lax monoidal Pareto Minkowski sum" begin
        f1 = [(0.0, 0.0), (10.0, 4.0), (20.0, 7.0)]
        f2 = [(0.0, 0.0), (5.0, 3.0), (15.0, 5.0)]
        conv = pareto_minkowski_sum(f1, f2)
        @test first(conv) == (0.0, 0.0)
        @test last(conv) == (35.0, 12.0)
        # Strictly increasing in both cost and value after pruning
        @test all(conv[i][1] < conv[i + 1][1] for i in 1:(length(conv) - 1))
        @test all(conv[i][2] < conv[i + 1][2] for i in 1:(length(conv) - 1))

        r1 = open_reserve_cospan(:reg1, [:u1, :u2]; left = [:u1], right = [:u2], frontier = f1)
        r2 = open_reserve_cospan(:reg2, [:u2, :u3]; left = [:u2], right = [:u3], frontier = f2)
        rc = compose(r1, r2)
        @test rc.frontier == conv
        rp = otimes(r1, r2)
        @test length(dom(rp)) == 2
        @test rp.frontier == conv
    end

    @testset "OpenStockFlowCospan stoichiometric conservation & composition" begin
        s1 = open_stock_flow_cospan(
            :pool1, [:N, :P, :D],
            [(:uptake, :N, :P, 1.2), (:mort, :P, :D, 0.3)];
            left = [:N], right = [:D]
        )
        s2 = open_stock_flow_cospan(
            :pool2, [:D, :S],
            [(:bury, :D, :S, 0.2)];
            left = [:D], right = [:S]
        )
        @test is_mass_conserving(s1)
        @test is_mass_conserving(s2)
        sc = compose(s1, s2)
        @test is_mass_conserving(sc)
        @test dom(sc) == EcologyInterface([:N])
        @test codom(sc) == EcologyInterface([:S])
        @test apex(sc) isa StockFlowNet

        sp = otimes(s1, s2)
        @test is_mass_conserving(sp)
        @test length(dom(sp)) == 2

        # CategoricalEcology-001: compose must glue only on ports (pushout), keeping
        # clashing interior stock names (:N, :P) distinct rather than merging them
        sa = open_stock_flow_cospan(
            :modA, [:N, :P, :D],
            [(:up, :N, :P, 1.0), (:mort, :P, :D, 0.5)];
            left = [:N], right = [:D]
        )
        sb = open_stock_flow_cospan(
            :modB, [:D_in, :N, :P],
            [(:inflow, :D_in, :N, 0.8), (:grow, :N, :P, 0.4)];
            left = [:D_in], right = [:P]
        )
        sab = compose(sa, sb)
        @test length(sab.stock_names) == 5
        @test is_mass_conserving(sab)
        @test dom(sab) == EcologyInterface([:N])
        @test codom(sab) != EcologyInterface([:P]) # B's :P kept distinct from A's :P
    end

    @testset "OpenWatershedCospan & OpenFireCospan" begin
        w1 = open_watershed_cospan(
            :upper, [:h1, :m1], [(:h1, :m1, 500.0)];
            left = [:h1], right = [:m1]
        )
        w2 = open_watershed_cospan(
            :lower, [:m1, :out], [(:m1, :out, 800.0)];
            left = [:m1], right = [:out]
        )
        wc = compose(w1, w2)
        @test dom(wc) == EcologyInterface([:h1])
        @test codom(wc) == EcologyInterface([:out])
        @test length(wc.edges) == 2

        T1 = [0.0 2.0; 5.0 0.0] # asymmetric wind-driven fire spread
        T2 = [0.0 3.0; 7.0 0.0]
        fc1 = open_fire_cospan(:west_burn, [:a, :b], T1; left = [:a], right = [:b])
        fc2 = open_fire_cospan(:east_burn, [:b, :c], T2; left = [:b], right = [:c])
        fc = compose(fc1, fc2)
        L = as_lawvere_category(fc)
        @test check_lawvere_axioms(L).all_pass
        @test !L.symmetric
        @test L.dist[1, 3] ≈ 5.0 # a -> b -> c downwind
        @test L.dist[3, 1] ≈ 12.0 # c -> b -> a upwind

        # CategoricalEcology-001: watershed and fire compose keep clashing interior nodes distinct
        wa = open_watershed_cospan(:wa, [:head, :mid, :out], [(:head, :mid, 1.0), (:mid, :out, 1.0)]; left = [:head], right = [:out])
        wb = open_watershed_cospan(:wb, [:in, :mid, :sink], [(:in, :mid, 2.0), (:mid, :sink, 2.0)]; left = [:in], right = [:sink])
        wab = compose(wa, wb)
        @test length(wab.node_names) == 5
        @test length(wab.edges) == 4

        Tf = [0.0 1.0 Inf; Inf 0.0 1.0; Inf Inf 0.0]
        fa = open_fire_cospan(:fa, [:ig, :mid, :ex], Tf; left = [:ig], right = [:ex])
        fb = open_fire_cospan(:fb, [:in, :mid, :endp], Tf; left = [:in], right = [:endp])
        fab = compose(fa, fb)
        @test length(fab.node_names) == 5
        Lf = as_lawvere_category(fab)
        @test Lf.dist[1, 5] ≈ 4.0 # ig -> mid -> ex(=in) -> mid_2 -> endp
    end

    @testset "OpenBipartiteCospan composition, Barber modularity audit & feasibility cone" begin
        # Two plant-pollinator sub-webs sharing pollinator :bee1
        W1 = [
            2.0 1.0;
            1.0 2.0
        ]
        b1 = open_bipartite_cospan(
            :meadow_w, W1, [:p1, :p2], [:bee1, :bee2];
            left = [:p1, :p2], right = [:bee1]
        )
        W2 = [
            3.0 1.0;
            0.0 2.0
        ]
        b2 = open_bipartite_cospan(
            :meadow_e, W2, [:p3, :p4], [:bee1, :bee3];
            left = [:bee1], right = [:bee3]
        )

        @test b1 isa AbstractOpenEcologicalSystem
        @test dom(b1) == EcologyInterface([:p1, :p2])
        @test codom(b1) == EcologyInterface([:bee1])
        @test apex(b1) isa EcologicalGraph
        @test length(legs(b1).left) == 2

        # Same-guild sequential gluing on shared pollinator :bee1
        bc = compose(b1, b2)
        @test bc isa OpenBipartiteCospan
        @test length(bc.row_species) == 4
        @test length(bc.col_species) == 3
        @test sum(bc.weights) ≈ sum(W1) + sum(W2) atol = 1.0e-12
        @test dom(bc) == EcologyInterface([:p1, :p2])
        @test codom(bc) == EcologyInterface([:bee3])
        @test dom(CategoricalEcology.:(⋅)(b1, b2)) == dom(bc)

        # Cross-guild bipartite-preserving gluing (b1.col glued to b3.row)
        b3 = open_bipartite_cospan(
            :parasitoids, [4.0 0.0], [:bee1], [:wasp1, :wasp2];
            left = [:bee1], right = [:wasp1]
        )
        bc_cross = compose(b1, b3)
        @test length(bc_cross.row_species) == 4 # :p1, :p2, :wasp1, :wasp2
        @test length(bc_cross.col_species) == 2 # :bee1, :bee2
        @test sum(bc_cross.weights) ≈ sum(W1) + 4.0 atol = 1.0e-12

        # Mixed same-guild and cross-guild gluing violates bipartiteness -> CospanInterfaceError
        b_mix1 = open_bipartite_cospan(
            :m1, [1.0 1.0; 1.0 0.0], [:r1, :r2], [:c1, :c2];
            left = [:r1], right = [:r2, :c1]
        )
        b_mix2 = open_bipartite_cospan(
            :m2, [1.0 0.0; 1.0 1.0], [:r2, :c1], [:d1, :d2];
            left = [:r2, :c1], right = [:d1]
        )
        @test_throws CospanInterfaceError compose(b_mix1, b_mix2)

        # Parallel monoidal product otimes / ⊗
        bp = b1 ⊗ b2
        @test size(bp.weights) == (4, 4)
        @test sum(bp.weights) ≈ sum(W1) + sum(W2) atol = 1.0e-12
        @test length(dom(bp)) == 3
        @test length(codom(bp)) == 2

        # Exact rational Barber null-model balance & modularity audit
        A_rat = Rational{Int}[
            2 // 1 1 // 1 0 // 1;
            1 // 1 2 // 1 0 // 1;
            0 // 1 0 // 1 3 // 1
        ]
        aud_rat = barber_modularity_audit(A_rat, [1, 1, 2], [1, 1, 2])
        @test aud_rat.total_weight == 9 // 1
        @test aud_rat.modularity == 4 // 9
        @test aud_rat.trivial_modularity == 0 // 1
        @test aud_rat.max_row_sum_err == 0 // 1
        @test aud_rat.max_col_sum_err == 0 // 1
        @test aud_rat.null_balanced
        @test aud_rat.in_bounds

        aud_cospan = barber_modularity_audit(b1, [1, 2], [1, 2])
        @test aud_cospan.null_balanced
        @test aud_cospan.in_bounds
        @test abs(aud_cospan.trivial_modularity) <= 1.0e-12

        # Mutualistic feasibility cone & positive conic combination
        cone = mutualistic_feasibility_cone(b1; beta_intra = 1.0, beta_inter = 0.1, gamma0 = 0.2)
        @test cone.is_feasible_linear
        @test cone.is_dynamically_stable
        @test all(>(0.0), cone.equilibrium)
        # Positive conic combination of two feasible growth vectors stays feasible
        r1 = -cone.effective_matrix * [1.0, 2.0, 1.5, 0.5]
        r2 = -cone.effective_matrix * [0.5, 1.0, 2.0, 1.5]
        cone_mix = mutualistic_feasibility_cone(
            cone.effective_matrix;
            r = 0.4 .* r1 .+ 0.6 .* r2
        )
        @test cone_mix.is_feasible_linear
        @test cone_mix.equilibrium ≈
            0.4 .* [1.0, 2.0, 1.5, 0.5] .+ 0.6 .* [0.5, 1.0, 2.0, 1.5] atol = 1.0e-10
    end

    @testset "OpenTransferCospan composition, otimes & Lawvere lift" begin
        t1 = meta_transfer_cospan(
            :taxon_a, :taxon_b;
            mu = 0.5, se = 0.1, tau2 = 0.04,
            shift_lower = -0.2, shift_upper = 0.3, variance_inflation = 1.5
        )
        t2 = meta_transfer_cospan(
            :taxon_b, :taxon_c;
            mu = 0.6, se = 0.12, tau2 = 0.02,
            shift_lower = -0.1, shift_upper = 0.25, variance_inflation = 2.0
        )
        @test t1 isa OpenTransferCospan
        @test dom(t1) == EcologyInterface([:taxon_a])
        @test codom(t1) == EcologyInterface([:taxon_b])
        @test apex(t1) isa EcologicalGraph
        @test feet(t1) == (dom(t1), codom(t1))
        @test legs(t1) == (left = [1], right = [2])
        @test t1.predictive_mean_lower ≈ 0.3
        @test t1.predictive_mean_upper ≈ 0.8

        tc = compose(t1, t2)
        @test tc isa OpenTransferCospan
        @test dom(tc) == EcologyInterface([:taxon_a])
        @test codom(tc) == EcologyInterface([:taxon_c])
        @test tc.shift_lower ≈ -0.3 atol = 1.0e-12
        @test tc.shift_upper ≈ 0.55 atol = 1.0e-12
        @test tc.variance_inflation ≈ 3.0 atol = 1.0e-12
        @test length(tc.node_names) == 3

        tp = t1 ⊗ t2
        @test length(dom(tp)) == 2
        @test length(codom(tp)) == 2
        @test length(tp.node_names) == 4
        @test_throws CospanInterfaceError compose(t1, tp)

        Lt = as_lawvere_category(tc)
        @test check_lawvere_axioms(Lt).all_pass
        @test isfinite(Lt.dist[1, 3])
        @test isinf(Lt.dist[3, 1])
    end

    @testset "Zero LinearAlgebra.⋅ export clash" begin
        @test !(Symbol("⋅") in names(CategoricalEcology))
        @test [1.0, 2.0] ⋅ [3.0, 4.0] == 11.0

        err_file = tempname()
        m = Module(:ClashFreeDotTest)
        dot_val = 0.0
        err_out = ""
        try
            dot_val = open(err_file, "w") do io
                return redirect_stderr(io) do
                    return @test_logs begin
                        Base.eval(m, :(using LinearAlgebra, CategoricalEcology))
                        return Base.eval(m, :([1.0, 2.0] ⋅ [3.0, 4.0]))
                    end
                end
            end
            err_out = read(err_file, String)
        finally
            rm(err_file; force = true)
        end
        @test dot_val == 11.0
        @test isempty(err_out)
    end
end

using Test
using CategoricalEcology
using Catlab.Programs: @relation
using LinearAlgebra
using SparseArrays

@testset "Structured & Decorated Ecological Cospans" begin
    @testset "OpenResistorCospan composition, Kron functoriality & UWD oapply" begin
        # Two 3-node resistor chains: A --(2)--> M --(2)--> B and B --(3)--> N --(6)--> C
        W1 = [0.0 2.0 0.0;
              2.0 0.0 2.0;
              0.0 2.0 0.0]
        c1 = open_resistor_cospan(:patch_west, W1, [:A, :M, :B]; left=[:A], right=[:B])

        W2 = [0.0 3.0 0.0;
              3.0 0.0 6.0;
              0.0 6.0 0.0]
        c2 = open_resistor_cospan(:patch_east, W2, [:B, :N, :C]; left=[:B], right=[:C])

        @test c1 isa AbstractOpenEcologicalSystem
        @test dom(c1) == EcologyInterface([:A])
        @test codom(c1) == EcologyInterface([:B])
        @test length(feet(c1)) == 2
        @test apex(c1) isa EcologicalGraph

        # Sequential composition: compose(c1, c2) and infix ⋅
        comp = compose(c1, c2)
        @test dom(comp) == EcologyInterface([:A])
        @test codom(comp) == EcologyInterface([:C])
        @test dom(CategoricalEcology.:(⋅)(c1, c2)) == dom(comp)
        @test codom(CategoricalEcology.:(⋅)(c1, c2)) == codom(comp)

        # Exact Baez-Fong Kron reduction functoriality:
        # kron(compose(c1, c2)) == kron(compose(kron(c1), kron(c2)))
        k_direct = kron_reduce(comp)
        k_factor = kron_reduce(compose(kron_reduce(c1), kron_reduce(c2)))
        R_direct = effective_resistance_matrix(k_direct)
        R_factor = effective_resistance_matrix(k_factor)
        # Series resistances: (1/2 + 1/2) + (1/3 + 1/6) = 1.0 + 0.5 = 1.5
        @test R_direct[1, 2] ≈ 1.5 atol = 1e-12
        @test R_direct ≈ R_factor atol = 1e-12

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
        @test R_uwd[1, 2] ≈ 1.5 atol = 1e-12

        # Interface mismatch throws CospanInterfaceError
        c_bad = open_resistor_cospan(:two_in, W1, [:A, :M, :B]; left=[:A, :M], right=[:B])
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

        r1 = open_reserve_cospan(:reg1, [:u1, :u2]; left=[:u1], right=[:u2], frontier=f1)
        r2 = open_reserve_cospan(:reg2, [:u2, :u3]; left=[:u2], right=[:u3], frontier=f2)
        rc = compose(r1, r2)
        @test rc.frontier == conv
        rp = otimes(r1, r2)
        @test length(dom(rp)) == 2
        @test rp.frontier == conv
    end

    @testset "OpenStockFlowCospan stoichiometric conservation & composition" begin
        s1 = open_stock_flow_cospan(:pool1, [:N, :P, :D],
                                    [(:uptake, :N, :P, 1.2), (:mort, :P, :D, 0.3)];
                                    left=[:N], right=[:D])
        s2 = open_stock_flow_cospan(:pool2, [:D, :S],
                                    [(:bury, :D, :S, 0.2)];
                                    left=[:D], right=[:S])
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
    end

    @testset "OpenWatershedCospan & OpenFireCospan" begin
        w1 = open_watershed_cospan(:upper, [:h1, :m1], [(:h1, :m1, 500.0)];
                                   left=[:h1], right=[:m1])
        w2 = open_watershed_cospan(:lower, [:m1, :out], [(:m1, :out, 800.0)];
                                   left=[:m1], right=[:out])
        wc = compose(w1, w2)
        @test dom(wc) == EcologyInterface([:h1])
        @test codom(wc) == EcologyInterface([:out])
        @test length(wc.edges) == 2

        T1 = [0.0 2.0; 5.0 0.0] # asymmetric wind-driven fire spread
        T2 = [0.0 3.0; 7.0 0.0]
        fc1 = open_fire_cospan(:west_burn, [:a, :b], T1; left=[:a], right=[:b])
        fc2 = open_fire_cospan(:east_burn, [:b, :c], T2; left=[:b], right=[:c])
        fc = compose(fc1, fc2)
        L = as_lawvere_category(fc)
        @test check_lawvere_axioms(L).all_pass
        @test !L.symmetric
        @test L.dist[1, 3] ≈ 5.0 # a -> b -> c downwind
        @test L.dist[3, 1] ≈ 12.0 # c -> b -> a upwind
    end
end

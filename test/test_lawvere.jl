using Test
using CategoricalEcology

@testset "Lawvere [0, ∞]-Enriched Categories & Leinster Change of Base" begin
    # Asymmetric directed cost matrix (fails triangle before closure, passes after)
    D_raw = [
        0.0 2.0 10.0;
        5.0 0.0 3.0;
        9.0 4.0 0.0
    ]
    L_raw = LawvereCategory([:a, :b, :c], D_raw; name = :raw_fire)
    @test !L_raw.symmetric
    ax_raw = check_lawvere_axioms(L_raw)
    @test !ax_raw.triangle
    @test ax_raw.all_pass isa Bool
    @test !ax_raw.all_pass
    @test triangle_defect(L_raw) ≈ 5.0

    L_closed = tropical_closure(L_raw)
    ax = check_lawvere_axioms(L_closed)
    @test ax.all_pass isa Bool
    @test ax.all_pass
    @test ax.max_triangle_defect == 0.0
    @test !L_closed.symmetric
    @test L_closed.dist[1, 3] ≈ 5.0
    @test L_closed.dist[3, 1] ≈ 9.0

    # Exact rational tropical multiplication
    A = Rational{Int}[0 1 // 2; 2 // 1 0]
    B = Rational{Int}[0 1 // 3; 3 // 2 0]
    C = tropical_compose(A, B)
    @test eltype(C) == Rational{Int}
    @test C == Rational{Int}[0 1 // 3; 3 // 2 0]

    # Leinster change of base and enriched magnitude on symmetric metric space
    D_sym = [
        0.0 1.0 2.0;
        1.0 0.0 1.0;
        2.0 1.0 0.0
    ]
    L_sym = LawvereCategory([:s1, :s2, :s3], D_sym; name = :line3)
    @test L_sym.symmetric
    @test check_lawvere_axioms(L_sym).all_pass
    Z = change_of_base(L_sym; scale = 1.0)
    @test Z[1, 1] == 1.0
    @test Z[1, 3] ≈ exp(-2.0)
    mag = enriched_magnitude(L_sym; scale = 1.0)
    # Exact magnitude of 3-point line {0, 1, 2} at scale 1 is 1 + 2 / (1 + e^-1) - wait:
    # For {0, 1, 2}, w = [1/(1+e^-1), (1-e^-1)/(1+e^-1), 1/(1+e^-1)] -> |L| = (3 - e^-1)/(1 + e^-1)
    # Wait: Z = [1 e^-1 e^-2; e^-1 1 e^-1; e^-2 e^-1 1], row sum of Z*w = 1 =>
    # w1 = w3 = 1/(1 + e^-1), w2 = (1 - e^-1)/(1 + e^-1) -> wait:
    # e^-1 * 1/(1+e^-1) + 1 * (1-e^-1)/(1+e^-1) + e^-1 * 1/(1+e^-1) = (1 + e^-1)/(1 + e^-1) = 1!
    # So |L| = (3 - e^-1) / (1 + e^-1) = 1 + 2 * (1 - e^-1)/(1 + e^-1) ... wait: 2/(1+e^-1) + (1-e^-1)/(1+e^-1) = (3 - e^-1)/(1 + e^-1)
    @test mag ≈ (3.0 - exp(-1.0)) / (1.0 + exp(-1.0)) atol = 1.0e-10
end

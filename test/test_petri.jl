using Test
using CategoricalEcology
using ACSets: add_part!, nparts, parts, subpart
using Catlab: Catlab
using Catlab.Programs: @relation
using JSON

@testset "Native OpenPetriCospan, Mass-Action Semantics & Boolean-Petri Certificates" begin
    @testset "SchPetriNet / PetriNet ACSet, stoichiometry & P-invariants" begin
        # Reversible enzymatic binding: A + B <-> C (with catalyst E reading/restoring)
        pn = PetriNet{Symbol}()
        sA = add_part!(pn, :S; sname = :A)
        sB = add_part!(pn, :S; sname = :B)
        sC = add_part!(pn, :S; sname = :C)
        sE = add_part!(pn, :S; sname = :E)

        t_fwd = add_part!(pn, :T; tname = :bind)
        add_part!(pn, :I; it = t_fwd, is = sA)
        add_part!(pn, :I; it = t_fwd, is = sB)
        add_part!(pn, :I; it = t_fwd, is = sE)
        add_part!(pn, :O; ot = t_fwd, os = sC)
        add_part!(pn, :O; ot = t_fwd, os = sE)

        t_rev = add_part!(pn, :T; tname = :unbind)
        add_part!(pn, :I; it = t_rev, is = sC)
        add_part!(pn, :O; ot = t_rev, os = sA)
        add_part!(pn, :O; ot = t_rev, os = sB)

        S = stoichiometry_matrix(pn)
        @test S == [
            -1 1;
            -1 1;
            1 -1;
            0 0
        ]

        # Exact integer P-invariants: A + C, B + C, and catalyst E
        p_ac = check_pinvariant(pn, [1, 0, 1, 0])
        @test p_ac.all_pass
        @test p_ac.max_defect === 0
        @test p_ac.residual == [0, 0]

        p_e = check_pinvariant(pn, [0, 0, 0, 1])
        @test p_e.all_pass
        @test p_e.max_defect === 0

        # Non-invariant weight vector fails cleanly
        p_bad = check_pinvariant(pn, [1, 0, 0, 0])
        @test !p_bad.all_pass
        @test p_bad.max_defect === 1

        # Exact rational Baez-Pollard mass-action ODE preserves Rational{BigInt}
        rates = Rational{BigInt}[2 // 1, 1 // 3]
        f = mass_action_ode(pn, rates)
        x = Rational{BigInt}[1 // 2, 3 // 4, 1 // 5, 2 // 3]
        dx = f(x)
        @test eltype(dx) === Rational{BigInt}
        # fwd flux = 2 * (1/2) * (3/4) * (2/3) = 1/2; rev flux = (1/3) * (1/5) = 1/15
        # net = 1/2 - 1/15 = 13/30
        @test dx == Rational{BigInt}[-13 // 30, -13 // 30, 13 // 30, 0 // 1]
        @test dx[1] + dx[3] == 0 // 1
        @test dx[2] + dx[3] == 0 // 1
        @test dx[4] == 0 // 1
    end

    @testset "OpenPetriCospan composition, otimes & Catlab UWD oapply" begin
        # Module 1: X -> Y at rate 2//1
        pn1 = PetriNet{Symbol}()
        pX = add_part!(pn1, :S; sname = :X)
        pY1 = add_part!(pn1, :S; sname = :Y)
        t1 = add_part!(pn1, :T; tname = :r1)
        add_part!(pn1, :I; it = t1, is = pX)
        add_part!(pn1, :O; ot = t1, os = pY1)

        # Module 2: Y -> Z at rate 3//2
        pn2 = PetriNet{Symbol}()
        pY2 = add_part!(pn2, :S; sname = :Y)
        pZ = add_part!(pn2, :S; sname = :Z)
        t2 = add_part!(pn2, :T; tname = :r2)
        add_part!(pn2, :I; it = t2, is = pY2)
        add_part!(pn2, :O; ot = t2, os = pZ)

        c1 = open_petri_cospan(pn1, [:X], [:Y]; rates = Rational{Int}[2 // 1], name = :step1)
        c2 = open_petri_cospan(pn2, [1], [2]; rates = Rational{Int}[3 // 2], name = :step2)

        @test c1 isa AbstractOpenEcologicalSystem
        @test c1 isa OpenPetriCospan{Rational{Int}}
        @test dom(c1) == EcologyInterface([:X])
        @test codom(c1) == EcologyInterface([:Y])
        @test feet(c1) == (dom(c1), codom(c1))
        @test legs(c1) == (left = [1], right = [2])
        @test apex(c1) isa PetriNet

        # Sequential compose & qualified Catlab.Theories.⋅
        comp = compose(c1, c2)
        @test comp isa OpenPetriCospan{Rational{Int}}
        @test dom(comp) == EcologyInterface([:X])
        @test codom(comp) == EcologyInterface([:Z])
        @test nparts(apex(comp), :S) == 3
        @test nparts(apex(comp), :T) == 2
        @test check_pinvariant(comp, [1, 1, 1]).all_pass
        @test dom(Catlab.Theories.:(⋅)(c1, c2)) == dom(comp)
        @test codom(Catlab.Theories.:(⋅)(c1, c2)) == codom(comp)

        # Exact mass-action ODE on composed chain X -> Y -> Z
        f_comp = mass_action_ode(comp)
        @test f_comp(Rational{Int}[1 // 1, 2 // 1, 0 // 1]) ==
            Rational{Int}[-2 // 1, -1 // 1, 3 // 1]

        # Parallel monoidal product otimes & ⊗
        par = c1 ⊗ c2
        @test par isa OpenPetriCospan{Rational{Int}}
        @test nparts(apex(par), :S) == 4
        @test nparts(apex(par), :T) == 2
        @test length(dom(par)) == 2
        @test length(codom(par)) == 2
        @test check_pinvariant(par, [1, 1, 0, 0]).all_pass
        @test check_pinvariant(par, [0, 0, 1, 1]).all_pass

        # Catlab UndirectedWiringDiagram oapply composition
        uwd = @relation (x, z) begin
            step1(x, y)
            step2(y, z)
        end
        uwd_comp = oapply(uwd, Dict(:step1 => c1, :step2 => c2))
        @test uwd_comp isa OpenPetriCospan{Rational{Int}}
        @test nparts(apex(uwd_comp), :S) == 3
        @test nparts(apex(uwd_comp), :T) == 2
        @test dom(uwd_comp) == EcologyInterface([:X, :Z])
        @test check_pinvariant(uwd_comp, [1, 1, 1]).all_pass

        # Interface mismatch & invalid port errors
        @test_throws CospanInterfaceError compose(c1, par)
        @test_throws CospanInterfaceError open_petri_cospan(pn1, [:NO_SUCH_PLACE], [:Y])
        @test_throws CospanInterfaceError open_petri_cospan(pn1, [99], [2])
        @test_throws ArgumentError open_petri_cospan(pn1, [:X], [:Y]; rates = [-1.0])
    end

    @testset "Self-loop multi-arc mass action: 1-node NOT equals BooleCube 1 - 2x" begin
        # Manual complementary-place minterm PetriNet for X+ = !X:
        # t0 (row X=0, B=1): X_off + X_off -> X_on + X_off  (multiplicity 2 on X_off!)
        # t1 (row X=1, B=0): X_on + X_on -> X_off + X_on    (multiplicity 2 on X_on!)
        pn = PetriNet{Symbol}()
        p_off = add_part!(pn, :S; sname = :X_off)
        p_on = add_part!(pn, :S; sname = :X_on)

        t0 = add_part!(pn, :T; tname = :X_act_0)
        add_part!(pn, :I; it = t0, is = p_off)
        add_part!(pn, :I; it = t0, is = p_off)
        add_part!(pn, :O; ot = t0, os = p_on)
        add_part!(pn, :O; ot = t0, os = p_off)

        t1 = add_part!(pn, :T; tname = :X_deact_1)
        add_part!(pn, :I; it = t1, is = p_on)
        add_part!(pn, :I; it = t1, is = p_on)
        add_part!(pn, :O; ot = t1, os = p_off)
        add_part!(pn, :O; ot = t1, os = p_on)

        @test check_pinvariant(pn, [1, 1]).all_pass
        f = mass_action_ode(pn, Rational{BigInt}[1 // 1, 1 // 1])
        for x in (0 // 1, 1 // 5, 1 // 2, 3 // 4, 1 // 1)
            dm = f(Rational{BigInt}[1 - x, x])
            @test dm[2] == 1 - 2 * x
            @test dm[1] == -(1 - 2 * x)
        end
        @test f(Rational{BigInt}[1 // 2, 1 // 2]) == Rational{BigInt}[0 // 1, 0 // 1]
    end

    @testset "Extension stubs throw MissingEcologyExtensionError when unloaded" begin
        if Base.get_extension(CategoricalEcology, :CategoricalEcologyLogicalNetworksExt) === nothing
            @test_throws MissingEcologyExtensionError to_petri_net(:dummy)
            @test_throws MissingEcologyExtensionError check_boolecube_petri_commutation(:dummy)
            @test_throws MissingEcologyExtensionError check_sign_functor_naturality(:dummy, :dummy)
            @test_throws MissingEcologyExtensionError to_stockflow_net(:dummy)
        end
    end

    @testset "Live boolean-petri-correspondence/1 certificate round-trips" begin
        lean_bin = joinpath(
            @__DIR__, "..", "proofs", ".lake", "build", "bin",
            "check_certificate"
        )
        has_lean_bin = isfile(lean_bin)

        # 1. Bistable 2-variable AND/OR motif
        tables = [
            Bool[false, false, false, true],
            Bool[false, true, true, true],
        ]
        tau = Rational{Int}[1 // 1, 2 // 1]
        x = Rational{Int}[1 // 3, 3 // 4]
        txt = export_boolean_petri_certificate(tables, tau, x)
        parsed = JSON.parse(txt)
        @test parsed["schema"] == BOOLEAN_PETRI_CERTIFICATE_SCHEMA
        @test parsed["n_vars"] == 2
        @test parsed["petri_rhs"] == ["-1/12", "1/24"]
        @test parsed["boolecube_rhs"] == ["-1/12", "1/24"]
        @test parsed["fixed_points"] == [0, 2, 3]

        # 2. 1-variable NOT oscillator: zero Boolean fixed points, interior equilibrium at 1/2
        txt_not = export_boolean_petri_certificate(
            [Bool[true, false]], Rational{Int}[1 // 1], Rational{Int}[1 // 2]
        )
        parsed_not = JSON.parse(txt_not)
        @test parsed_not["fixed_points"] == Any[]
        @test parsed_not["petri_rhs"] == ["0"]
        @test parsed_not["boolecube_rhs"] == ["0"]

        if has_lean_bin
            for cert_txt in (txt, txt_not)
                p_ok = tempname() * ".json"
                write(p_ok, cert_txt)
                try
                    @test success(Cmd([lean_bin, p_ok]))
                finally
                    rm(p_ok; force = true)
                end
            end
            # Tampered petri_rhs and tampered fixed_points must be rejected by Lean
            for tamper in (
                    d -> (d["petri_rhs"][1] = "0"),
                    d -> (d["boolecube_rhs"][2] = "1/12"),
                    d -> (d["fixed_points"] = [0, 3]),
                    d -> (d["fixed_points"] = [0, 1, 2, 3]),
                    d -> (d["tau"][1] = "0"),
                    d -> (d["test_state"][1] = "2"),
                )
                p_bad = tempname() * ".json"
                obj = JSON.parse(txt)
                tamper(obj)
                write(p_bad, JSON.json(obj))
                try
                    @test !success(ignorestatus(Cmd([lean_bin, p_bad])))
                finally
                    rm(p_bad; force = true)
                end
            end
        end

        # Pre-export validation rejects floating-point & out-of-range inputs
        @test_throws CertificateValidationError export_boolean_petri_certificate(
            tables, [1.0, 2.0], [0.5, 0.5]
        )
        @test_throws CertificateValidationError export_boolean_petri_certificate(
            tables, Rational{Int}[0 // 1, 1 // 1], x
        )
        @test_throws CertificateValidationError export_boolean_petri_certificate(
            tables, tau, Rational{Int}[3 // 2, 1 // 2]
        )
    end
end

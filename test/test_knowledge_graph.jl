using Test
using CategoricalEcology
using ACSets: add_part!, nparts, parts, subpart
using Catlab: Catlab
using Catlab.Programs: @relation

@testset "OpenKnowledgeGraphCospan & EcologicalKnowledgeGraphs Extension Stubs" begin
    @testset "Native OpenKnowledgeGraphCospan construction, composition, otimes & UWD oapply" begin
        # Module 1: Predator -> Grazer -> Producer trophic slice
        c1 = open_knowledge_graph_cospan(
            :trophic_upper,
            [:orca, :grey_seal, :cod],
            [
                (:orca, :feeds_on, :grey_seal, 1.0),
                (:grey_seal, :feeds_on, :cod, 0.8),
            ];
            left = [:orca],
            right = [:cod],
            node_labels = Dict(
                :orca => "Killer Whale",
                :grey_seal => "Grey Seal",
                :cod => "Atlantic Cod",
            ),
            node_kinds = Dict(
                :orca => :Species,
                :grey_seal => :Species,
                :cod => :Species,
            ),
            evidence_ledger = :ev_marine,
            commitment_ledger = :cm_marine,
        )

        # Module 2: Cod -> Herring -> Zooplankton (constructed from raw EcologicalGraph ACSet)
        g2 = EcologicalGraph{Symbol, Float64}()
        n_cod = add_part!(g2, :Node; nname = :cod)
        n_her = add_part!(g2, :Node; nname = :herring)
        n_zoo = add_part!(g2, :Node; nname = :zooplankton)
        add_part!(g2, :Edge; src = n_cod, tgt = n_her, ename = :feeds_on, weight = 0.7)
        add_part!(g2, :Edge; src = n_her, tgt = n_zoo, ename = :feeds_on, weight = 0.9)

        c2 = open_knowledge_graph_cospan(
            g2, [:cod], [:zooplankton];
            name = :trophic_lower,
            node_labels = Dict(
                :cod => "Atlantic Cod",
                :herring => "Atlantic Herring",
                :zooplankton => "Zooplankton",
            ),
            node_kinds = Dict(
                :cod => :Species,
                :herring => :Species,
                :zooplankton => :Species,
            ),
            evidence_ledger = :ev_marine,
            commitment_ledger = :cm_survey,
        )

        @test c1 isa AbstractOpenEcologicalSystem
        @test c1 isa OpenKnowledgeGraphCospan
        @test dom(c1) == EcologyInterface([:orca])
        @test codom(c1) == EcologyInterface([:cod])
        @test feet(c1) == (dom(c1), codom(c1))
        @test CategoricalEcology.ports(c1) == (left = [:orca], right = [:cod])
        @test legs(c1) == (left = [1], right = [3])
        @test apex(c1) isa EcologicalGraph
        @test nparts(apex(c1), :Node) == 3
        @test nparts(apex(c1), :Edge) == 2
        @test c1.edge_relations == [:feeds_on, :feeds_on]
        @test c1.node_labels[:orca] == "Killer Whale"
        @test c1.node_kinds[:orca] === :Species

        # Sequential compose & qualified Catlab.Theories.⋅
        comp = compose(c1, c2)
        @test comp isa OpenKnowledgeGraphCospan
        @test dom(comp) == EcologyInterface([:orca])
        @test codom(comp) == EcologyInterface([:zooplankton])
        @test nparts(apex(comp), :Node) == 5
        @test nparts(apex(comp), :Edge) == 4
        @test comp.edge_relations == fill(:feeds_on, 4)
        @test comp.node_labels[:orca] == "Killer Whale"
        @test comp.node_labels[:herring] == "Atlantic Herring"
        @test comp.node_kinds[:zooplankton] === :Species
        # Identical evidence ledger deduplicates; distinct commitment ledgers both retained
        @test comp.evidence_ledger === :ev_marine
        @test comp.commitment_ledger == (:cm_marine, :cm_survey)
        @test dom(CategoricalEcology.:(⋅)(c1, c2)) == dom(comp)
        @test codom(Catlab.Theories.:(⋅)(c1, c2)) == codom(comp)

        # Parallel monoidal product otimes / ⊗
        par = c1 ⊗ c2
        @test par isa OpenKnowledgeGraphCospan
        @test nparts(apex(par), :Node) == 6
        @test nparts(apex(par), :Edge) == 4
        @test length(dom(par)) == 2
        @test length(codom(par)) == 2
        @test par.evidence_ledger === :ev_marine
        @test par.commitment_ledger == (:cm_marine, :cm_survey)

        # Catlab UndirectedWiringDiagram oapply composition
        uwd = @relation (top, bottom) begin
            upper(top, mid)
            lower(mid, bottom)
        end
        uwd_comp = oapply(uwd, Dict(:upper => c1, :lower => c2))
        @test uwd_comp isa OpenKnowledgeGraphCospan
        @test nparts(apex(uwd_comp), :Node) == 5
        @test nparts(apex(uwd_comp), :Edge) == 4
        @test dom(uwd_comp) == EcologyInterface([:orca, :zooplankton])
        @test uwd_comp.node_labels[:orca] == "Killer Whale"
        @test uwd_comp.evidence_ledger === :ev_marine
        @test uwd_comp.commitment_ledger == (:cm_marine, :cm_survey)

        # Lawvere shortest-path category lift (:unit, :weight, :abs_weight)
        L_unit = as_lawvere_category(comp; edge_cost = :unit)
        @test check_lawvere_axioms(L_unit).all_pass
        @test !L_unit.symmetric
        @test L_unit.dist[1, 5] ≈ 4.0
        @test isinf(L_unit.dist[5, 1])

        L_wt = as_lawvere_category(comp; edge_cost = :weight)
        @test check_lawvere_axioms(L_wt).all_pass
        @test L_wt.dist[1, 5] ≈ 3.4 atol = 1.0e-12

        # Signed weights (bbnet style) work in EcologicalGraph & :unit / :abs_weight Lawvere
        signed_c = open_knowledge_graph_cospan(
            :signed_motif,
            [:pred, :grazer, :algae],
            [
                (:pred, :suppresses, :grazer, -3.0),
                (:grazer, :suppresses, :algae, -4.0),
                (:pred, :facilitates, :algae, 2.0),
            ];
            left = [:pred],
            right = [:algae],
        )
        @test subpart(apex(signed_c), 1, :weight) == -3.0
        @test subpart(apex(signed_c), 1, :ename) === :suppresses
        @test subpart(apex(signed_c), 3, :ename) === :facilitates
        @test check_lawvere_axioms(as_lawvere_category(signed_c; edge_cost = :unit)).all_pass
        @test check_lawvere_axioms(as_lawvere_category(signed_c; edge_cost = :abs_weight)).all_pass
        @test_throws ArgumentError as_lawvere_category(signed_c; edge_cost = :weight)
        @test_throws ArgumentError as_lawvere_category(signed_c; edge_cost = :invalid)

        # Error checks
        @test_throws CospanInterfaceError compose(c1, par)
        @test_throws CospanInterfaceError open_knowledge_graph_cospan(g2, [:missing], [:cod])
        @test_throws ArgumentError open_knowledge_graph_cospan(
            :bad_w, [:a, :b], [(:a, :r, :b, Inf)]
        )
    end

    @testset "Extension stubs throw MissingEcologyExtensionError when unloaded" begin
        if Base.get_extension(CategoricalEcology, :CategoricalEcologyKnowledgeGraphsExt) === nothing
            @test_throws MissingEcologyExtensionError to_ecological_graph(:dummy)
            @test_throws MissingEcologyExtensionError to_open_ecological_graph(:dummy)
            @test_throws MissingEcologyExtensionError open_knowledge_graph_cospan(:dummy)
        end
    end
end

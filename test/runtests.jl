using Test
using CategoricalEcology

@testset "CategoricalEcology.jl" begin
    include("test_cospans.jl")
    include("test_petri.jl")
    include("test_knowledge_graph.jl")
    include("test_lawvere.jl")
    include("test_functors.jl")
    include("test_p2_gaps.jl")
    include("test_conception_presheaf.jl")
    include("test_certificates.jl")
    include("test_aqua.jl")
    include("test_jet.jl")
    include("test_docstrings.jl")
end

using Test
using CategoricalEcology

@testset "Docstring coverage" begin
    owned_undoc = filter(n -> Base.which(CategoricalEcology, n) === CategoricalEcology,
                         Base.Docs.undocumented_names(CategoricalEcology))
    @test isempty(owned_undoc)
end

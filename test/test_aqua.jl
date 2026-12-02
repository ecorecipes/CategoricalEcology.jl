using Test
using Aqua
using CategoricalEcology

@testset "Aqua quality assurance" begin
    Aqua.test_all(CategoricalEcology)
end

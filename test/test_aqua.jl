using Test
using Aqua
using CategoricalEcology

@testset "Aqua quality assurance" begin
    # Catlab / ACSets have upstream ambiguities outside CategoricalEcology; test our own
    # module strictly for ambiguities, piracy, unbound args, stale deps, deps_compat.
    Aqua.test_all(CategoricalEcology;
                  ambiguities=false,
                  piracies=true,
                  unbound_args=true,
                  undefined_exports=true,
                  project_extras=true,
                  stale_deps=true,
                  deps_compat=true,)
    @test isempty(Test.detect_ambiguities(CategoricalEcology))
end

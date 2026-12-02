using JET
using CategoricalEcology
using Test

@testset "JET static analysis" begin
    JET.test_package(CategoricalEcology; target_modules = (CategoricalEcology,), toplevel_logger = nothing)
end

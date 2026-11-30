using Documenter
using CategoricalEcology

DocMeta.setdocmeta!(CategoricalEcology, :DocTestSetup, :(using CategoricalEcology);
                    recursive=true)

makedocs(;
         modules=[CategoricalEcology],
         sitename="CategoricalEcology.jl",
         authors="Simon Frost",
         repo=Documenter.Remotes.GitHub("ecorecipes", "CategoricalEcology.jl"),
         format=Documenter.HTML(;
                                prettyurls=get(ENV, "CI", "false") == "true",
                                canonical="https://ecorecipes.github.io/CategoricalEcology.jl",
                                edit_link="main",),
         pages=["Home" => "index.md",
                "Structured Cospans" => "cospans.md",
                "Lawvere Categories & Functors" => "lawvere.md",
                "Lean 4 Proofs & Certificates" => "certificates.md",
                "API Reference" => "api.md"],
         checkdocs=:exports,
         warnonly=false,)

if !("--no-deploy" in ARGS)
    deploydocs(;
               repo="github.com/ecorecipes/CategoricalEcology.jl.git",
               devbranch="main",)
end

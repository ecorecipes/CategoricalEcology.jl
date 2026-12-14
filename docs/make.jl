using Documenter
using CategoricalEcology

DocMeta.setdocmeta!(
    CategoricalEcology, :DocTestSetup, :(using CategoricalEcology);
    recursive = true
)

function tutorial_pages()
    dir = joinpath(@__DIR__, "src", "tutorials")
    isdir(dir) || return Pair{String, String}[]
    files = sort(filter(f -> endswith(f, ".md"), readdir(dir)))
    return map(files) do f
        title = f
        for line in eachline(joinpath(dir, f))
            m = match(r"^#\s+(.*)", line)
            if m !== nothing
                title = String(strip(m.captures[1]))
                break
            end
        end
        return title => "tutorials/" * f
    end
end

pages = Any["Home" => "index.md"]
tutorials = tutorial_pages()
isempty(tutorials) || push!(pages, "Tutorials" => tutorials)
append!(
    pages,
    Any[
        "Structured Cospans" => "cospans.md",
        "Lawvere Categories & Functors" => "lawvere.md",
        "Lean 4 Proofs & Certificates" => "certificates.md",
        "API Reference" => "api.md",
    ],
)

makedocs(;
    modules = [CategoricalEcology],
    sitename = "CategoricalEcology.jl",
    authors = "Simon Frost",
    repo = Documenter.Remotes.GitHub("ecorecipes", "CategoricalEcology.jl"),
    format = Documenter.HTML(;
        prettyurls = get(ENV, "CI", "false") == "true",
        canonical = "https://ecorecipes.github.io/CategoricalEcology.jl",
        edit_link = "main",
        size_threshold_warn = 250 * 2^10,
        size_threshold = 500 * 2^10,
    ),
    pages = pages,
    checkdocs = :exports,
    warnonly = false,
)

if !("--no-deploy" in ARGS)
    deploydocs(;
        repo = "github.com/ecorecipes/CategoricalEcology.jl.git",
        devbranch = "main",
    )
end

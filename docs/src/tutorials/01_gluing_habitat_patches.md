# Gluing habitat patches: modular landscape connectivity with open resistor networks
Simon Frost

- [An ecological question](#an-ecological-question)
- [1. Intuition on a tiny hand-checkable
  corridor](#1-intuition-on-a-tiny-hand-checkable-corridor)
- [2. Two 2D raster habitat patches
  (`LandscapeConnectivity.jl`)](#2-two-2d-raster-habitat-patches-landscapeconnectivityjl)
- [3. Why this lets ecologists build landscapes from reusable
  pieces](#3-why-this-lets-ecologists-build-landscapes-from-reusable-pieces)
- [References](#references)

## An ecological question

Circuit-theory connectivity models (McRae et al. 2008) represent a
landscape as a network of resistors: easy-to-cross habitat has low
resistance (high conductance) and barriers such as roads or clear-cuts
have high resistance (low conductance). When a regional conservation
team manages a mosaic of adjacent reserves, a practical question arises:

> **Can we summarise each habitat patch once down to its shared boundary
> points, and then glue those simplified patch summaries
> together—obtaining the exact same cross-landscape movement resistance
> as solving the full high-resolution grid?**

If the answer is **yes**, ecologists can build large landscape models
from reusable pieces: when a management plan changes only the eastern
reserve (for example, adding a wildlife corridor or widening a highway),
the western reserve does not need to be re-solved at all.

In `CategoricalEcology.jl`, each habitat patch with labelled entry and
exit boundary points is represented as an **open system** (technically a
*structured cospan*): an interior network together with named left and
right boundary **ports**. Two operations work on open resistance
networks:

- **`compose(c1, c2)` (gluing):** joins the right boundary ports of
  patch `c1` to the left boundary ports of patch `c2`, forming a single
  larger landscape.
- **`kron_reduce(c)` (reduction / black-boxing):** eliminates every
  interior cell by exact Schur-complement (Kron) reduction, leaving a
  smaller equivalent resistor network that connects only the boundary
  ports while preserving all effective resistances between them.

Below we verify—first on a tiny hand-checkable corridor and then on 2D
raster landscapes from `LandscapeConnectivity.jl`—that **reducing then
gluing equals gluing then reducing** exactly, and show how that property
accelerates scenario planning.

## 1. Intuition on a tiny hand-checkable corridor

Consider two simple three-node habitat patches joined at a shared
stepping-stone `:B`:

- **West patch (`:A — :M — :B`):** two links in series, each with
  conductance `2.0` (resistance `1/2 = 0.5`), so total resistance across
  the west patch is `0.5 + 0.5 = 1.0`.
- **East patch (`:B — :N — :C`):** two links in series with conductances
  `3.0` and `6.0` (resistances `1/3` and `1/6`), so total resistance
  across the east patch is `1/3 + 1/6 = 0.5`.

Gluing west and east at `:B` should give a total end-to-end effective
resistance of `1.0 + 0.5 = 1.5`, regardless of whether we eliminate the
interior nodes `:M` and `:N` *before* gluing or *after* gluing:

``` julia
using CategoricalEcology
using LandscapeConnectivity
using LinearAlgebra: norm
using Markdown: Markdown
using Plots

ENV["GKSwstype"] = get(ENV, "GKSwstype", "100")
Plots.default(;
    size = (640, 360), dpi = 200, framestyle = :box,
    titlefontsize = 11, guidefontsize = 10, tickfontsize = 9, legendfontsize = 9,
    left_margin = 4Plots.mm, bottom_margin = 4Plots.mm, linewidth = 2,
)

W_west = [
    0.0 2.0 0.0;
    2.0 0.0 2.0;
    0.0 2.0 0.0
]
W_east = [
    0.0 3.0 0.0;
    3.0 0.0 6.0;
    0.0 6.0 0.0
]

c_west = open_resistor_cospan(:patch_west, W_west, [:A, :M, :B]; left = [:A], right = [:B])
c_east = open_resistor_cospan(:patch_east, W_east, [:B, :N, :C]; left = [:B], right = [:C])

# Route 1: glue the full patches first, then reduce interior nodes (:M, :B, :N)
R_glue_then_reduce = effective_resistance_matrix(kron_reduce(compose(c_west, c_east)))

# Route 2: reduce each patch independently to its ports, glue the reduced patches, then reduce :B
R_reduce_then_glue = effective_resistance_matrix(
    kron_reduce(compose(kron_reduce(c_west), kron_reduce(c_east)))
)

Markdown.parse(
    "| route | effective resistance R(:A, :C) | exact analytical value | max difference |\n" *
    "|:--|:--:|--:|--:|\n" *
    "| Glue then reduce | $(round(R_glue_then_reduce[1, 2]; digits = 6)) | 1.5 | 0.0 |\n" *
    "| Reduce then glue | $(round(R_reduce_then_glue[1, 2]; digits = 6)) | 1.5 | " *
    "$(round(maximum(abs.(R_glue_then_reduce .- R_reduce_then_glue)); sigdigits = 2)) |"
)
```

| route | effective resistance R(:A, :C) | exact analytical value | max difference |
|:---|:--:|---:|---:|
| Glue then reduce | 1.5 | 1.5 | 0.0 |
| Reduce then glue | 1.5 | 1.5 | 8.9e-16 |

## 2. Two 2D raster habitat patches (`LandscapeConnectivity.jl`)

Real landscapes are 2D rasters with multiple parallel movement pathways,
not single 1D chains. Using `LandscapeConnectivity.ResistanceSurface`,
we build two adjacent 3×3 habitat tiles—a western reserve (`s_west`) and
an eastern woodland (`s_east`)—with three shared ports along the
north–south seam between them (`ports = (:west, :east)`):

``` julia
# 3×3 raster resistance tiles (low values = core forest, high values = degraded matrix)
s_west = ResistanceSurface(
    [
        1.0 1.5 1.2;
        2.5 3.0 1.8;
        1.2 1.4 1.0
    ];
    cell_size = 1.0,
)
s_east = ResistanceSurface(
    [
        1.2 4.0 1.5;
        1.8 6.0 2.0;
        1.0 2.5 1.2
    ];
    cell_size = 1.0,
)

p_west = open_resistor_cospan(s_west; name = :west_reserve, ports = (:west, :east))
p_east = open_resistor_cospan(s_east; name = :east_woodland, ports = (:west, :east))

# Glue the full 2D grids first, then Kron-reduce all interior cells
full_landscape = compose(p_west, p_east)
R_direct = effective_resistance_matrix(kron_reduce(full_landscape))

# Reduce each tile separately first, then glue the reduced summaries and reduce the seam
k_west = kron_reduce(p_west)
k_east = kron_reduce(p_east)
R_factor = effective_resistance_matrix(kron_reduce(compose(k_west, k_east)))

max_err = maximum(abs.(R_direct .- R_factor))

Markdown.parse(
    "| quantity | value |\n|:--|:--|\n" *
    "| Nodes in full glued landscape | $(size(full_landscape.conductance, 1)) |\n" *
    "| Nodes in reduced west summary (`k_west`) | $(size(k_west.conductance, 1)) |\n" *
    "| Nodes in reduced east summary (`k_east`) | $(size(k_east.conductance, 1)) |\n" *
    "| Mean west-to-east boundary resistance (glue then reduce) | $(round(sum(R_direct[1:3, 4:6]) / 9; digits = 4)) |\n" *
    "| Mean west-to-east boundary resistance (reduce then glue) | $(round(sum(R_factor[1:3, 4:6]) / 9; digits = 4)) |\n" *
    "| Max entrywise discrepancy `‖R_direct - R_factor‖∞` | $(round(max_err; sigdigits = 3)) |"
)
```

| quantity                                                 | value    |
|:---------------------------------------------------------|:---------|
| Nodes in full glued landscape                            | 15       |
| Nodes in reduced west summary (`k_west`)                 | 6        |
| Nodes in reduced east summary (`k_east`)                 | 6        |
| Mean west-to-east boundary resistance (glue then reduce) | 2.3071   |
| Mean west-to-east boundary resistance (reduce then glue) | 2.3071   |
| Max entrywise discrepancy `‖R_direct - R_factor‖∞`       | 1.78e-15 |

Even with 8-neighbour diagonal connectivity and heterogeneous resistance
across 2D cells, reducing each tile first and gluing the summaries
agrees with solving the full glued landscape to machine precision
(`~1e-15`).

## 3. Why this lets ecologists build landscapes from reusable pieces

The exact identity

$$\mathrm{reduce}(\mathrm{glue}(A, B)) = \mathrm{reduce}(\mathrm{glue}(\mathrm{reduce}(A), \mathrm{reduce}(B)))$$

(known in applied category theory as the *functoriality of black-boxing*
for electrical circuits; Baez & Fong 2018) is not just a mathematical
curiosity—it is a modular workflow guarantee:

1.  **Compute once, reuse everywhere:** The western reserve’s internal
    raster structure can be compressed once into `k_west` (only its
    boundary ports remain), with zero approximation error.
2.  **Swap regional management scenarios cheaply:** To compare three
    land-use options in the eastern tile—keeping the status quo,
    restoring a central wildlife corridor (lowering middle-column
    resistance), or widening a north–south highway barrier (raising
    middle-column resistance)—we only re-reduce the eastern tile and
    glue each option onto the cached `k_west`:

``` julia
scenarios = [
    ("Status quo", s_east),
    (
        "Corridor restoration",
        ResistanceSurface([1.2 1.4 1.5; 1.8 1.5 2.0; 1.0 1.3 1.2]; cell_size = 1.0),
    ),
    (
        "Highway widening",
        ResistanceSurface([1.2 12.0 1.5; 1.8 15.0 2.0; 1.0 10.0 1.2]; cell_size = 1.0),
    ),
]

names_sc = String[]
mean_R = Float64[]
exact_errs = Float64[]

for (label, surf_e) in scenarios
    pe = open_resistor_cospan(surf_e; name = :east_scenario, ports = (:west, :east))
    # Modular evaluation reusing cached k_west
    R_mod = effective_resistance_matrix(kron_reduce(compose(k_west, kron_reduce(pe))))
    # Full-landscape cross-check
    R_full = effective_resistance_matrix(kron_reduce(compose(p_west, pe)))
    push!(names_sc, label)
    push!(mean_R, sum(R_mod[1:3, 4:6]) / 9)
    push!(exact_errs, maximum(abs.(R_mod .- R_full)))
end

p_bar = bar(
    names_sc, mean_R;
    legend = false, color = [:steelblue, :forestgreen, :firebrick],
    ylabel = "Mean west-to-east effective resistance",
    title = "Modular scenario comparison reusing cached west reserve",
)
p_bar
```

![](01_gluing_habitat_patches_files/figure-commonmark/cell-4-output-1.svg)

``` julia
Markdown.parse(
    "| Eastern management scenario | Mean cross-landscape resistance | Modular vs full discrepancy |\n" *
    "|:--|--:|--:|\n" *
    join(
        [
            "| $(names_sc[i]) | $(round(mean_R[i]; digits = 4)) | $(round(exact_errs[i]; sigdigits = 2)) |"
            for i in eachindex(names_sc)
        ],
        "\n",
    )
)
```

| Eastern management scenario | Mean cross-landscape resistance | Modular vs full discrepancy |
|:---|---:|---:|
| Status quo | 2.3071 | 1.8e-15 |
| Corridor restoration | 1.7335 | 2.0e-15 |
| Highway widening | 3.8835 | 7.5e-15 |

Restoring the eastern corridor cuts mean west-to-east effective
resistance substantially, while widening the highway raises it—and every
modular evaluation reusing the cached western patch summary reproduces
the full-landscape solution identically. The same boundary-gluing
principle extends in `CategoricalEcology.jl` to reserve portfolios
(`OpenReserveCospan`), ecosystem stock-flow budgets
(`OpenStockFlowCospan`), watersheds (`OpenWatershedCospan`), fire spread
(`OpenFireCospan`), and ecological knowledge graphs
(`OpenKnowledgeGraphCospan`).

## References

- Baez, J. C. & Fong, B. (2018). A compositional framework for passive
  linear networks. *Theory and Applications of Categories* 33(38),
  1158–1222.
- McRae, B. H., Dickson, B. G., Keitt, T. H. & Shah, V. B. (2008). Using
  circuit theory to model connectivity in ecology, evolution, and
  conservation. *Ecology* 89(10), 2712–2724.

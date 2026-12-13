# Pseudo Proofs: Disk Packings with Radii 1, 2, and 3

This directory contains a self-contained, modular **[Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) (PP)** exposition of *The maximum density of disk packings with radii 1, 2 and 3* (relative to the finite integer-arithmetic certificate verified in [`certificate/`](certificate/run.sh)), covering:

1. **Sharp maximum upper density and strict separation** ([maximum](4_optimum/1_density.md#4_optimum/1_density::thm::maximum), [strict_limit](4_optimum/1_density.md#4_optimum/1_density::thm::strict_limit)): for any packing of the Euclidean plane by closed disks with pairwise disjoint interiors and radii independently chosen from $\{1, 2, 3\}$ (with no prescribed proportions, periodicity, or density limit), the maximum upper density in arbitrary moving square or round windows is

   $$
   D = \frac{7\pi}{24}.
   $$

   The same value is attained as an ordinary limit in all moving square and round windows simultaneously, even when all three radii are required to appear and all closed disks are pairwise disjoint (no tangencies).
2. **Quantitative periodic stability, two-sided defect criterion, and asymptotic frequencies** ([stability](4_optimum/1_density.md#4_optimum/1_density::thm::stability), [bounds](4_optimum/2_stability.md#4_optimum/2_stability::thm::bounds), [criterion](4_optimum/2_stability.md#4_optimum/2_stability::thm::criterion), [frequencies](4_optimum/2_stability.md#4_optimum/2_stability::thm::frequencies), [no_two](4_optimum/2_stability.md#4_optimum/2_stability::cor::no_two)): every saturated periodic completion on a square of side $L > 40$ satisfies $D L^2 - \pi S \ge (M + \Gamma)/10000$. Along any sequence of large square or round windows whose covered fraction tends to $D$, each of the three radii occurs with limiting center density $1/48$ per unit area; omitting radius $2$ forces a strict drop strictly below $D$.
3. **Complete classification of doubly periodic maximizers** ([exact_contacts](4_optimum/3_contacts.md#4_optimum/3_contacts::thm::exact_contacts), [periodic_iff](4_optimum/4_rigidity.md#4_optimum/4_rigidity::thm::periodic_iff), [least_areas](4_optimum/4_rigidity.md#4_optimum/4_rigidity::cor::least_areas), [strict_periodic](4_optimum/4_rigidity.md#4_optimum/4_rigidity::cor::strict_periodic)): up to translation and rotation, doubly periodic optimal packings are precisely the row-shift patterns with periodic sign sequence $\sigma : \mathbb{Z} \to \{-1, 1\}$; when $\sigma$ has least positive period $p \in \mathbb{Z}_{>0}$, the period areas are precisely the positive integer multiples of the least period area $48p$ (with every $p \ge 1$ occurring), and no doubly periodic strict packing can attain $D$.

Every mathematical concept, power-diagram convention, excess profile, vertex transfer, and defect functional is isolated into explicit `def::` anchors with complete `<<` definition-dependency lists across a strictly acyclic 16-module DAG organized into four stages (`1_plane/`, `2_triangles/`, `3_fans/`, `4_optimum/`).

## Module Dependency Graph

Arrows run from an imported prerequisite module to the module that imports it (matching YAML `imports`).

```mermaid
flowchart TD
    packing["1_plane/1_packing.md"]
    strips["1_plane/2_strips.md"]
    power["1_plane/3_power.md"]
    area["1_plane/4_area.md"]
    excess["2_triangles/1_excess.md"]
    arith["2_triangles/2_arithmetic.md"]
    short["2_triangles/3_short.md"]
    side["2_triangles/4_side_bound.md"]
    angles["2_triangles/5_angles.md"]
    transfer["3_fans/1_transfer.md"]
    words["3_fans/2_words.md"]
    edge["3_fans/3_edge.md"]
    density["4_optimum/1_density.md"]
    stability["4_optimum/2_stability.md"]
    contacts["4_optimum/3_contacts.md"]
    rigidity["4_optimum/4_rigidity.md"]

    packing --> strips
    packing --> power
    packing --> area
    power --> area
    packing --> excess
    power --> excess
    excess --> arith
    excess --> short
    arith --> short
    packing --> side
    power --> side
    excess --> side
    arith --> side
    short --> side
    excess --> angles
    side --> angles
    packing --> transfer
    power --> transfer
    excess --> transfer
    short --> transfer
    side --> transfer
    angles --> transfer
    excess --> words
    arith --> words
    transfer --> words
    power --> edge
    excess --> edge
    arith --> edge
    angles --> edge
    transfer --> edge
    words --> edge
    packing --> density
    strips --> density
    power --> density
    area --> density
    excess --> density
    side --> density
    transfer --> density
    words --> density
    edge --> density
    packing --> stability
    power --> stability
    area --> stability
    excess --> stability
    arith --> stability
    transfer --> stability
    density --> stability
    packing --> contacts
    power --> contacts
    excess --> contacts
    transfer --> contacts
    stability --> contacts
    packing --> rigidity
    strips --> rigidity
    density --> rigidity
    stability --> rigidity
    contacts --> rigidity
```

## File Overview

| File | Role | Key Tags |
| :--- | :--- | :--- |
| [1_plane/1_packing.md](1_plane/1_packing.md) | Packings, moving square/round upper density, square-period completion, trimming boundary loss ($24L$), square-to-round transfer | [`def::packing`](1_plane/1_packing.md#1_plane/1_packing::def::packing), [`def::density`](1_plane/1_packing.md#1_plane/1_packing::def::density), [`lem::completion`](1_plane/1_packing.md#1_plane/1_packing::lem::completion), [`lem::trim`](1_plane/1_packing.md#1_plane/1_packing::lem::trim), [`lem::square_to_round`](1_plane/1_packing.md#1_plane/1_packing::lem::square_to_round) |
| [1_plane/2_strips.md](1_plane/2_strips.md) | Row-shift constructions parameterized by sign sequences, density $7\pi/24$ in all moving windows, period-area spectrum $48p$, rectangular example | [`def::rows`](1_plane/2_strips.md#1_plane/2_strips::def::rows), [`lem::row_packing`](1_plane/2_strips.md#1_plane/2_strips::lem::row_packing), [`lem::full_rows`](1_plane/2_strips.md#1_plane/2_strips::lem::full_rows), [`prop::row_density`](1_plane/2_strips.md#1_plane/2_strips::prop::row_density), [`prop::translations`](1_plane/2_strips.md#1_plane/2_strips::prop::translations), [`prop::rectangle`](1_plane/2_strips.md#1_plane/2_strips::prop::rectangle) |
| [1_plane/3_power.md](1_plane/3_power.md) | Power diagram with weights $(r + 1)^2$, tie-breaking perturbation, oriented dual triangulation (darts and full vertex turns), contact preservation, gaps and signed heights | [`def::power`](1_plane/3_power.md#1_plane/3_power::def::power), [`lem::perturb`](1_plane/3_power.md#1_plane/3_power::lem::perturb), [`lem::mesh`](1_plane/3_power.md#1_plane/3_power::lem::mesh), [`lem::contacts`](1_plane/3_power.md#1_plane/3_power::lem::contacts), [`lem::heights`](1_plane/3_power.md#1_plane/3_power::lem::heights) |
| [1_plane/4_area.md](1_plane/4_area.md) | Disjointness of lifted dual faces, winding-number degree count, exact identity $\sum_T A(T) = L^2$ on the period torus | [`lem::disjoint`](1_plane/4_area.md#1_plane/4_area::lem::disjoint), [`lem::winding`](1_plane/4_area.md#1_plane/4_area::lem::winding), [`thm::exact_area`](1_plane/4_area.md#1_plane/4_area::thm::exact_area) |
| [2_triangles/1_excess.md](2_triangles/1_excess.md) | Triangle excess $E(T) = D A(T) - \sum \frac{1}{2} r_i^2 \theta_i$, tight cancellation for $123$ and $233$, exceptional indicator $I(T)$, piecewise-linear side profiles | [`def::triangle`](2_triangles/1_excess.md#2_triangles/1_excess::def::triangle), [`def::excess`](2_triangles/1_excess.md#2_triangles/1_excess::def::excess), [`lem::cancellation`](2_triangles/1_excess.md#2_triangles/1_excess::lem::cancellation), [`def::profiles`](2_triangles/1_excess.md#2_triangles/1_excess::def::profiles) |
| [2_triangles/2_arithmetic.md](2_triangles/2_arithmetic.md) | Directed-rounding integer interval arithmetic, elementary root/angle enclosures, sector bounds, and recursive box subdivision | [`def::intervals`](2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::def::intervals), [`lem::elementary`](2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::lem::elementary), [`lem::sectors`](2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::lem::sectors), [`lem::subdivision`](2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::lem::subdivision) |
| [2_triangles/3_short.md](2_triangles/3_short.md) | Analytic derivative and curvature bounds near contact ($h \le 3/5$), finite knot checks, and short-gap triangle inequality | [`lem::derivatives`](2_triangles/3_short.md#2_triangles/3_short::lem::derivatives), [`lem::curvature`](2_triangles/3_short.md#2_triangles/3_short::lem::curvature), [`lem::knots`](2_triangles/3_short.md#2_triangles/3_short::lem::knots), [`prop::short_bound`](2_triangles/3_short.md#2_triangles/3_short::prop::short_bound) |
| [2_triangles/4_side_bound.md](2_triangles/4_side_bound.md) | Angle lower floors, long-side subdivision ($h > 3/5$) with signed-height constraints, and unified face-supply inequality | [`lem::angle_floor`](2_triangles/4_side_bound.md#2_triangles/4_side_bound::lem::angle_floor), [`lem::long_bound`](2_triangles/4_side_bound.md#2_triangles/4_side_bound::lem::long_bound), [`thm::face_supply`](2_triangles/4_side_bound.md#2_triangles/4_side_bound::thm::face_supply) |
| [2_triangles/5_angles.md](2_triangles/5_angles.md) | Endpoint and opposite angular response functions $\rho^\pm_{ij;k}, \vartheta_{ij;k}$, monotonicity on $[0, 2]$, and simultaneous angle-variation bounds | [`def::responses`](2_triangles/5_angles.md#2_triangles/5_angles::def::responses), [`lem::monotone`](2_triangles/5_angles.md#2_triangles/5_angles::lem::monotone), [`lem::angle_change`](2_triangles/5_angles.md#2_triangles/5_angles::lem::angle_change) |
| [3_fans/1_transfer.md](3_fans/1_transfer.md) | Corner shares $V_i$ and directed edge transfers $W$ redistributing tight excess, marked vertex fans, balance $\Psi_v$ and tight angle defect $\Delta_v$, and edge payments $\psi_{v, e}$ | [`def::shares`](3_fans/1_transfer.md#3_fans/1_transfer::def::shares), [`def::fan`](3_fans/1_transfer.md#3_fans/1_transfer::def::fan), [`lem::balance`](3_fans/1_transfer.md#3_fans/1_transfer::lem::balance), [`def::payment`](3_fans/1_transfer.md#3_fans/1_transfer::def::payment), [`lem::demand`](3_fans/1_transfer.md#3_fans/1_transfer::lem::demand) |
| [3_fans/2_words.md](3_fans/2_words.md) | Transition digraph and potentials $\mu$, zero-defect balance via microradian cycle checks, tail pruning, min-plus matrices $\mathbf{M}_z$, and finite word catalog | [`def::graph`](3_fans/2_words.md#3_fans/2_words::def::graph), [`lem::near_balance`](3_fans/2_words.md#3_fans/2_words::lem::near_balance), [`lem::tail`](3_fans/2_words.md#3_fans/2_words::lem::tail), [`def::matrices`](3_fans/2_words.md#3_fans/2_words::def::matrices), [`prop::word_cover`](3_fans/2_words.md#3_fans/2_words::prop::word_cover) |
| [3_fans/3_edge.md](3_fans/3_edge.md) | Shared-label matching ($\mathcal{A}\text{--}\mathcal{D}$) across the four fans meeting one edge, ratio maximization on gap bands, common-edge inequality, and worked counterexample without label matching | [`def::matching`](3_fans/3_edge.md#3_fans/3_edge::def::matching), [`lem::ratios`](3_fans/3_edge.md#3_fans/3_edge::lem::ratios), [`thm::edge_law`](3_fans/3_edge.md#3_fans/3_edge::thm::edge_law), [`rem::example`](3_fans/3_edge.md#3_fans/3_edge::rem::example) |
| [4_optimum/1_density.md](4_optimum/1_density.md) | Assembly of quantitative periodic stability $D L^2 - \pi S \ge (M + \Gamma)/10000$, uniform square estimate, sharp density $7\pi/24$, bounded contact-removing displacement, and strict-packing attainment | [`thm::stability`](4_optimum/1_density.md#4_optimum/1_density::thm::stability), [`cor::window`](4_optimum/1_density.md#4_optimum/1_density::cor::window), [`thm::maximum`](4_optimum/1_density.md#4_optimum/1_density::thm::maximum), [`lem::spread`](4_optimum/1_density.md#4_optimum/1_density::lem::spread), [`thm::strict_limit`](4_optimum/1_density.md#4_optimum/1_density::thm::strict_limit) |
| [4_optimum/2_stability.md](4_optimum/2_stability.md) | Local defects $\zeta_T, \zeta_v, \zeta_*$, incidence identities, reverse defect bound, two-sided square defect bounds, general equality criterion, limiting center frequencies $1/48$ (square and round), and strict drop without radius $2$ | [`lem::incidence`](4_optimum/2_stability.md#4_optimum/2_stability::lem::incidence), [`lem::reverse_bound`](4_optimum/2_stability.md#4_optimum/2_stability::lem::reverse_bound), [`thm::bounds`](4_optimum/2_stability.md#4_optimum/2_stability::thm::bounds), [`thm::criterion`](4_optimum/2_stability.md#4_optimum/2_stability::thm::criterion), [`thm::frequencies`](4_optimum/2_stability.md#4_optimum/2_stability::thm::frequencies), [`cor::round_frequencies`](4_optimum/2_stability.md#4_optimum/2_stability::cor::round_frequencies), [`cor::no_two`](4_optimum/2_stability.md#4_optimum/2_stability::cor::no_two) |
| [4_optimum/3_contacts.md](4_optimum/3_contacts.md) | Local perfection of doubly periodic maximizers, exact contact stars, rhombus tile completion, and bond turn relations $\mathcal{R}^4 = J^2 = (\mathcal{R} J)^4 = 1$ | [`def::perfect`](4_optimum/3_contacts.md#4_optimum/3_contacts::def::perfect), [`thm::exact_contacts`](4_optimum/3_contacts.md#4_optimum/3_contacts::thm::exact_contacts), [`lem::tile`](4_optimum/3_contacts.md#4_optimum/3_contacts::lem::tile), [`lem::turns`](4_optimum/3_contacts.md#4_optimum/3_contacts::lem::turns) |
| [4_optimum/4_rigidity.md](4_optimum/4_rigidity.md) | Straight $23$-lines, global embedding into the row-shift family, complete classification of doubly periodic maximizers, least period-area spectrum $48p$, and impossibility of doubly periodic strict maximizers | [`lem::straight`](4_optimum/4_rigidity.md#4_optimum/4_rigidity::lem::straight), [`thm::embedding`](4_optimum/4_rigidity.md#4_optimum/4_rigidity::thm::embedding), [`thm::periodic_iff`](4_optimum/4_rigidity.md#4_optimum/4_rigidity::thm::periodic_iff), [`cor::least_areas`](4_optimum/4_rigidity.md#4_optimum/4_rigidity::cor::least_areas), [`cor::strict_periodic`](4_optimum/4_rigidity.md#4_optimum/4_rigidity::cor::strict_periodic) |

## Reading Order

1. [1_plane/1_packing.md](1_plane/1_packing.md) — Packings, windows, completion, trimming loss, and square-to-round transfer.
2. [1_plane/2_strips.md](1_plane/2_strips.md) — Optimal row-shift packings and period areas.
3. [1_plane/3_power.md](1_plane/3_power.md) and [1_plane/4_area.md](1_plane/4_area.md) — Perturbed power diagram, dual triangulation, and exact period area.
4. [2_triangles/1_excess.md](2_triangles/1_excess.md) through [2_triangles/5_angles.md](2_triangles/5_angles.md) — Triangle excess, interval arithmetic, short- and long-side bounds, and angular responses.
5. [3_fans/1_transfer.md](3_fans/1_transfer.md) through [3_fans/3_edge.md](3_fans/3_edge.md) — Excess redistribution, cyclic outer words, and the matched four-fan edge inequality.
6. [4_optimum/1_density.md](4_optimum/1_density.md) — Main density theorem and strict-packing attainment (sufficient for the optimal density alone).
7. [4_optimum/2_stability.md](4_optimum/2_stability.md) through [4_optimum/4_rigidity.md](4_optimum/4_rigidity.md) — Two-sided defect criterion, limiting frequencies $1/48$, binary $\{1, 3\}$ gap, and doubly periodic rigidity.

## Finite Certificate Verifier

All analytic and geometric arguments above use ordinary Euclidean area and calculus. The finite rational and interval inequalities cited in Stages 2 and 3 are verified independently by the standalone C++20/Python driver in [`certificate/`](certificate/run.sh):

```bash
bash certificate/run.sh
```

Requirements: Bash, `sha256sum`, Python 3.10+ (with assertions enabled), and a C++20 compiler supporting signed 128-bit integers. The script builds temporary binaries and removes them on exit; set `OPENMP=0` for a serial run (e.g., `CXX=clang++ OPENMP=0 bash certificate/run.sh`) or `CHECK_UB=1` for an undefined-behavior sanitizer build. The integer data tables are [`certificate/data/geometry.txt`](certificate/data/geometry.txt) (side profiles) and [`certificate/data/fees.txt`](certificate/data/fees.txt) (corner shares and directed transfers), verified against [`certificate/SHA256SUMS`](certificate/SHA256SUMS).

| Check | Source | Scope |
| :--- | :--- | :--- |
| Rational comparisons | [`certificate/local.py`](certificate/local.py) | Derivatives, short knots, corner shares, transfers, and near-contact counts |
| Angle lower bounds | [`certificate/angles.py`](certificate/angles.py) | Corner tests and 729 coefficients with fixed power weights |
| Zero-defect cycles | [`certificate/cycles.py`](certificate/cycles.py) | Microradian counts and three restricted neighbor graphs |
| Worked edge example | [`certificate/example.py`](certificate/example.py) | Unmatched vs. label-matched payments on a shared edge |
| Triangle subdivision | [`certificate/verify_geometry.cpp`](certificate/verify_geometry.cpp), [`certificate/geometry.hpp`](certificate/geometry.hpp) | Short and general boxes, including signed-height constraints |
| Fan enumeration | [`certificate/fees.hpp`](certificate/fees.hpp), [`certificate/fans.hpp`](certificate/fans.hpp) | Transfer symmetries, long cycles, and constrained matrix minima |
| Common-edge check | [`certificate/angles.hpp`](certificate/angles.hpp), [`certificate/verify_fans.cpp`](certificate/verify_fans.cpp) | Whole gap intervals and every label-compatible quadruple |
| Interval arithmetic | [`certificate/interval.hpp`](certificate/interval.hpp) | Directed rounding, square roots, and inverse trigonometric enclosures |

A successful run exits with status `0` and ends with `PASS geometry` (visiting 6,697,592 general-subdivision boxes plus 810 short-gap boxes) and `PASS fans with gain 1/10000` (performing 264,848 list-interval comparisons across the 6,561 radius lists, of which 263,644 are accepted with minimum margin $1{,}015{,}620 \times 10^{-10}$). The Lean 4 formalization in [`../Lean/`](../Lean/README.md) proves the same inequalities independently inside Lean's kernel without relying on this C++/Python verifier.

# `Lean`: Formal Verification of Disk Packings with Radii 1, 2, and 3

This folder contains the standalone Lean 4 package `disk123` (default target `Certified`). It proves unconditionally—without any external oracle, solver premise, `sorry`, `admit`, `native_decide`, or axiom beyond `propext`, `Classical.choice`, and `Quot.sound`—that the maximum upper density of a packing of the Euclidean plane by disks of radii in $\{1, 2, 3\}$ is $7\pi/24$, together with the quantitative stability bounds, limiting center frequencies, strict-separation attainment, binary $\{1, 3\}$ upper bound, and complete classification of doubly periodic maximizers of [`../Paper/main.tex`](../Paper/main.tex) and [`../Pseudo-Proofs/README.md`](../Pseudo-Proofs/README.md).

- The package is self-contained under [`Lean/`](./) on Lean `v4.34.1` (pinned in [`lean-toolchain`](lean-toolchain)) and Mathlib `v4.34.1` (commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, pinned in [`lake-manifest.json`](lake-manifest.json)).
- The certified proof libraries (`Engine`, `Disk123`, `Certified`, `Plans`) comprise **689 `.lean` files (106,827 lines)**; Section 3 gives the full breakdown by library and module.
- A line-by-line map from all 109 semantic anchors of [`../Pseudo-Proofs/`](../Pseudo-Proofs/README.md) to 287 Lean declarations (204 theorems) is maintained in [`docs/correspondence.md`](docs/correspondence.md) and checked automatically by [`tests/Correspondence.lean`](tests/Correspondence.lean).
- Running [`verify.sh`](verify.sh) builds `Certified`, checks all public statements and independent reconstructions, and runs kernel-environment dependency audits (Section 4).

---

## 1. What is proved

The public theorem interface lives in [`Certified.lean`](Certified.lean) (namespace `Disk123.Certified`), together with its companion modules [`Certified/Windows.lean`](Certified/Windows.lean), [`Certified/Equality.lean`](Certified/Equality.lean), [`Certified/Periodic.lean`](Certified/Periodic.lean), and [`Certified/Binary.lean`](Certified/Binary.lean). Two additional test modules ([`tests/BinaryExample.lean`](tests/BinaryExample.lean) and [`tests/Article.lean`](tests/Article.lean)) prove supplementary statements from [`../Paper/main.tex`](../Paper/main.tex).

| Theorem(s) | File | Paper / PP Reference |
| :--- | :--- | :--- |
| `euclidean`, `maximum`, `upper`, `round`, `moving` | [`Certified.lean`](Certified.lean) | Theorem `thm:density` (`4_optimum/1_density::thm::maximum`) |
| `moving_maximum`, `moving_limit`, `round_limit_maximum`, `window_sharp` | [`Certified/Windows.lean`](Certified/Windows.lean) | Uniform moving square and round windows (`4_optimum/1_density::cor::window`, `4_optimum/1_density::thm::maximum`) |
| `strict_limit`, `separated_maximum`, `separated_periodic_lt`, `strict_both`, `bounded_separation` | [`Certified.lean`](Certified.lean), [`Certified/Windows.lean`](Certified/Windows.lean) | Strict packings with no contacts (`4_optimum/1_density::thm::strict_limit`, `4_optimum/4_rigidity::cor::strict_periodic`) |
| `stability`, `periodic_bound`, `periodic_balance` | [`Certified.lean`](Certified.lean), [`Certified/Equality.lean`](Certified/Equality.lean) | Proposition `prop:period-bound` (`4_optimum/1_density::thm::stability`) |
| `bounds`, `criterion`, `along`, `translated_bounds`, `trim_loss`, `Article.defects` | [`Certified.lean`](Certified.lean), [`Certified/Windows.lean`](Certified/Windows.lean), [`tests/Article.lean`](tests/Article.lean) | Proposition `prop:defects` (`4_optimum/2_stability::thm::bounds`, `thm::criterion`) |
| `frequencies`, `round_frequencies`, `row_counts`, `Article.mixed` | [`Certified.lean`](Certified.lean), [`Certified/Windows.lean`](Certified/Windows.lean), [`tests/Article.lean`](tests/Article.lean) | Theorem `thm:frequencies` (`4_optimum/2_stability::thm::frequencies`, `cor::round_frequencies`) |
| `perfect`, `classification`, `periodic_iff`, `perfect_rows`, `periodic_signs` | [`Certified.lean`](Certified.lean), [`Certified/Equality.lean`](Certified/Equality.lean) | Theorem `thm:periodic`, Proposition `prop:embedding` (`4_optimum/4_rigidity::thm::periodic_iff`) |
| `area_list`, `least_spectrum`, `missing_disk` | [`Certified.lean`](Certified.lean), [`Certified/Windows.lean`](Certified/Windows.lean) | Proposition `prop:periods` (`4_optimum/4_rigidity::cor::least_areas`); non-row maximizer |
| `periodic_windows`, `periodic_upper_iff`, `PeriodLimit.bounds`, `Article.Lattice.*` | [`Certified/Periodic.lean`](Certified/Periodic.lean), [`Disk123/Patterns/Uniform.lean`](Disk123/Patterns/Uniform.lean), [`tests/Article.lean`](tests/Article.lean) | Uniform convergence and fundamental parallelograms for doubly periodic packings |
| `no_two`, `ceiling13_lt`, `BinaryExample.construction`, `BinaryExample.strict_interval` | [`Certified/Binary.lean`](Certified/Binary.lean), [`tests/BinaryExample.lean`](tests/BinaryExample.lean) | Corollary `cor:binary` (`4_optimum/2_stability::cor::no_two`) and binary $\{1, 3\}$ interval |

In words:

- **Main density theorem (`euclidean`).** For any set $P \subseteq \mathbb{C} \times \mathbb{R}$ of disks with radii in $\{1, 2, 3\}$ and pairwise disjoint open interiors—with no periodicity, limit existence, or frequency ratio assumed—the set of attainable upper densities in balls $B(0, R)$ as $R \to \infty$ has greatest element $7\pi/24$. The companion theorems extend this to arbitrary moving square and round windows, and to ordinary limits.
- **Strict packings (`strict_limit`, `strict_both`).** The same value $7\pi/24$ remains the greatest attainable density even when all three radii are required to appear, closed disks are pairwise disjoint (forbidding contacts), and an ordinary density limit is required in every moving square and round window simultaneously. By `separated_periodic_lt`, no doubly periodic strict packing can attain $7\pi/24$.
- **Quantitative stability and frequencies (`periodic_bound`, `frequencies`, `round_frequencies`).** Every saturated periodic completion on a square of side $L > 40$ obeys $\pi S + (M + \Gamma)/10000 \le (7\pi/24) L^2$. Along any sequence of large square or round windows (with possibly varying packings and moving centers) whose covered fraction tends to $7\pi/24$, the center count of each radius $r \in \{1, 2, 3\}$ per unit area tends to $1/48$. Omitting radius $2$ forces the upper density strictly below $7\pi/24$ (`no_two`, `ceiling13_lt`).
- **Doubly periodic classification (`periodic_iff`, `area_list`, `least_spectrum`).** A doubly periodic packing attains density $7\pi/24$ if and only if, up to rigid motion, it belongs to the row-shift family `Rows` with a periodic sign sequence; its possible least period areas are precisely $48 p$ for positive integers $p$. Deleting a single disk from any row pattern (`missing_disk`) gives a non-periodic maximizer outside the row family.

Representative top-level statements from [`Certified.lean`](Certified.lean):

```lean
theorem euclidean :
    IsGreatest {δ : ℝ | ∃ P : Set (ℂ × ℝ),
      (∀ d ∈ P, d.2 ∈ ({1,2,3} : Set ℝ)) ∧
      P.PairwiseDisjoint (fun d => interior (Metric.closedBall d.1 d.2)) ∧
      limsup (fun R : ℝ => MeasureTheory.volume.real
        (Metric.closedBall (0:ℂ) R ∩ (⋃ d ∈ P, Metric.closedBall d.1 d.2)) /
        (π*R^2)) atTop = δ} (7*π/24)

theorem strict_limit :
    IsGreatest {δ : ℝ | ∃ P : Set (ℂ × ℝ),
      Prod.snd '' P = ({1,2,3} : Set ℝ) ∧
      P.PairwiseDisjoint (fun d => Metric.closedBall d.1 d.2) ∧
      ∀ loc : ℝ → ℂ, Tendsto (fun R : ℝ => MeasureTheory.volume.real
        (Metric.closedBall (loc R) R ∩ (⋃ d ∈ P, Metric.closedBall d.1 d.2)) / (π*R^2))
        atTop (𝓝 δ)} (7*π/24)

theorem frequencies {ι : Type*} {F : Filter ι} (P : ι → Set Disk) (c : ι → ℂ) (L : ι → ℝ)
    (g : ∀ n, IsPacking (P n)) (large : Tendsto L F atTop)
    (dense : Tendsto (fun n => fraction (P n) (c n) (L n)) F (𝓝 (7*π/24)))
    {r : ℝ} (hr : radius r) :
    Tendsto (fun n => (centerCount (P n) (c n) (L n) r:ℝ)/(L n)^2) F (𝓝 (1/48))

theorem periodic_iff {P : Set Disk} (per : (areas P).Nonempty) :
    IsPacking P ∧ density P = 7*π/24 ↔ ∃ (f : Motion) (u : Rows), P = f.on u.pattern
```

---

## 2. Formalization interface and conventions

**Self-contained Mathlib-only entry points.** `Disk123.Certified.euclidean` and `Disk123.Certified.strict_limit` in [`Certified.lean`](Certified.lean) are stated entirely in standard Mathlib vocabulary (`ℂ`, `Metric.closedBall`, `interior`, `Set.PairwiseDisjoint`, `MeasureTheory.volume.real`, `Filter.limsup`, `Filter.Tendsto`, `IsGreatest`). A reader who trusts Lean and Mathlib needs only to inspect those statements and the axiom audit in [`tests/Audit.lean`](tests/Audit.lean) to verify the main theorem.

**Geometric conventions.**

- **Plane and measure.** The Euclidean plane is $\mathbb{C}$ with its standard Euclidean metric and 2D Lebesgue measure `MeasureTheory.volume`. Squares `square c L` have lower-left corner $c$ and side length $L$ (`c + [0, L]^2`).
- **Contacts vs. strict separation.** `IsPacking` requires pairwise disjoint interiors (allowing boundary tangencies); `Separated` requires pairwise disjoint closed balls. `Disk123.isPacking_iff` proves equivalence between the squared-distance formulation and disjoint interiors.
- **Power-diagram regularity.** The unconditional upper bound uses the power diagram with base weights $(r + 1)^2$ on a finite saturated square period ([`Disk123/Power/Mesh.lean`](Disk123/Power/Mesh.lean)). In [`Disk123/Power/Faces.lean`](Disk123/Power/Faces.lean) (`regular_iff`), regularity for the estimates requires only admissibility, absence of four simultaneous cell minima (`NoFour`), and persistence of each selected face at the original weights; [`Disk123/Power/Generic.lean`](Disk123/Power/Generic.lean) (`regular_exists_strict`) constructs strictly positive perturbations satisfying these hypotheses. An auxiliary support-circle branch ([`Disk123/Angles/Floors.lean`](Disk123/Angles/Floors.lean)) shares the first 13 knots ($h \le 3/5$) via `same_curve` in [`Disk123/Power/Budget.lean`](Disk123/Power/Budget.lean) but is not needed by the main theorem.
- **Finite inequalities checked inside the kernel.** The integer tables in [`Engine/TableData.lean`](Engine/TableData.lean) and [`Engine/PowerData.lean`](Engine/PowerData.lean) are plain data; Lean's kernel proves all required inequalities directly from them. The main reduction [`Power.maximum`](Disk123/Power/Main.lean) takes two hypotheses: [`Certified.Long`](Certified/Long.lean) proves `Power.LongArea` (long-side triangles, gap $> 3/5$) and [`Certified.Edge`](Certified/Edge.lean) proves `Power.EdgeLaw` (four label-matched fans sharing an edge). Neither has any premise about an external program or the C++ verifier in [`../Pseudo-Proofs/certificate/`](../Pseudo-Proofs/certificate/run.sh).
- **Isolation of `Computed`.** The optional library [`Computed.lean`](Computed.lean) (`Computed/`) provides an experimental native-evaluation path (`native_decide`) for twelve finite checks. It is completely outside the dependency closure of `Certified`; [`tests/Audit.lean`](tests/Audit.lean) and [`tests/Correspondence.lean`](tests/Correspondence.lean) explicitly reject any import or transitive reference to `Computed`.

---

## 3. Module structure

The diagram below shows the strictly acyclic dependency structure of the package libraries (`Computed` is shown dashed as an optional branch excluded from `Certified`):

```mermaid
flowchart TD
    engine["Engine"]
    disk123["Disk123"]
    ctri["Certified.Triangles"]
    cfan["Certified.Fans"]
    cint["Certified.Intervals"]
    ptri["Plans.Triangles -> Plans.Long"]
    pfan["Plans.Fans -> Plans.Words"]
    pint["Plans.Intervals -> Plans.Bands"]
    cert["Certified"]
    comp["Computed (optional, outside Certified)"]

    engine --> disk123
    engine --> ctri
    engine --> cfan
    disk123 --> ctri
    disk123 --> cfan
    cfan --> cint
    ctri --> ptri
    cfan --> pfan
    cint --> pint
    disk123 --> cert
    ctri --> cert
    cint --> cert
    ptri --> cert
    pfan --> cert
    pint --> cert
    disk123 -.-> comp
```

### Library and file overview

| Library / Directory | Content | `.lean` files | Lines |
| :--- | :--- | ---: | ---: |
| [`Engine`](Engine.lean) | Fixed-point integer arithmetic, shape/label encodings, power profiles (`PowerData`), transfer tables (`TableData`), matrix/word/edge evaluators (precompiled for generators) | 11 | 734 |
| [`Disk123`](Disk123.lean) | Euclidean foundations, Heron/angle bounds, short-gap calculus, power diagram & exact period area, fans/words/edges, row patterns, moving windows, stability, rigidity (15 subdirs) | 136 | 14,402 |
| [`Certified/Triangles`](Certified/Triangles) | Cover constructors, guided integer tests, mirror symmetries, and real-variable soundness for long triangles | 4 | 273 |
| [`Certified/Fans`](Certified/Fans) | Finite state routes, candidate pools, finite search, and word-request coverage | 6 | 608 |
| [`Certified/Intervals`](Certified/Intervals) | Interval budgets, band data, label-matched upper bounds, and real-gap coverage | 4 | 313 |
| [`Plans/Long`](Plans/Long.lean) + [`Plans/Triangles/`](Plans/Triangles) | Kernel-checked long-triangle subdivision plans (10 root regions, 134 shard modules) | 135 | 28,898 |
| [`Plans/Words`](Plans/Words.lean) + [`Plans/Fans/`](Plans/Fans) | Kernel-checked marked-fan search plans (243 state modules) | 244 | 10,464 |
| [`Plans/Bands`](Plans/Bands.lean) + [`Plans/Intervals/`](Plans/Intervals) | Kernel-checked common-edge interval plans (141 band modules) | 142 | 50,613 |
| [`Certified`](Certified.lean) (top-level & `Long`, `Edge`, `Equality`, `Periodic`, `Windows`, `Binary`) | Assembly of `long_area`, `edge_law`, stability, windows, periodic classification, binary $\{1, 3\}$ bound, and Mathlib-only public theorems | 7 | 522 |
| **Certified proof total** | | **689** | **106,827** |
| [`Computed`](Computed.lean) *(optional)* | Separate `native_decide` experiment (not imported by `Certified`) | 4 | 151 |
| [`tests/`](tests) | Statement, alignment, refinement, kernel axiom audit, independent reconstructions, correspondence audit, and regression suite | 13 | 2,884 |
| [`tools/`](tools) | Certificate data/plan generators (`make_*.py`, `Make*.lean`, `regenerate.sh`) and `leanchecker` replay script (`replay.sh`) | 3 | 115 |

Breakdown of the 15 subdirectories inside [`Disk123/`](Disk123):

| Subdirectory | Role | Files | Lines |
| :--- | :--- | ---: | ---: |
| `Disk123/Foundations` | Heron formula, elementary real/angle bounds, trigonometry | 6 | 1,018 |
| `Disk123/Plane` | Disks, coverage, periods, rectangular lattice, separated packings | 9 | 1,232 |
| `Disk123/Patterns` | Row-shift constructions, sign sequences, period sets, uniform periodic limits | 7 | 932 |
| `Disk123/Power` | Power cells (`powerCell`, `powerFn`, `tiePoint`), tie-breaking regularity, dart atlas (`J`, `nu`, `phi`), signed heights, exact period area | 20 | 2,053 |
| `Disk123/Enclosures` | Integer-to-real enclosure lemmas for roots, areas, and angles | 4 | 395 |
| `Disk123/Short` | Analytic short-gap ($h \le 3/5$) derivative, curvature, and knot bounds | 7 | 640 |
| `Disk123/Long` | Real-variable soundness of the long-side ($h > 3/5$) box test | 4 | 340 |
| `Disk123/Angles` | Angular response monotonicity, angle variation, and auxiliary floors | 4 | 337 |
| `Disk123/Fans` | Corner shares, directed transfers, marked fans (`balance`, `defect`, `shortfall`), angular responses (`rhoMinus`, `rhoPlus`, `vartheta`), vertex payments | 11 | 1,322 |
| `Disk123/Words` | Neighbor graph, zero-defect cycles, tail pruning, matrix minima | 10 | 891 |
| `Disk123/Edges` | Four-fan matching rules, ratio bounds, common-edge inequality | 8 | 655 |
| `Disk123/Incidence` | Dart/face/edge incidence identities and proportion estimates | 6 | 818 |
| `Disk123/Round` | Measurability, square-grid covering, square-to-round transfer | 5 | 596 |
| `Disk123/Stability` | Trimming, completion, boundary loss, total unoriented edge gap (`Gamma`), local/total defects (`faceDefect`, `vertexDefect`, `totalDefect`), two-sided defect criterion, frequencies | 13 | 1,130 |
| `Disk123/Rigidity` | Exact contacts, rhombus tiles, bond maps (`turnR`, `revJ`, `shiftH`, `shiftT`), fundamental parallelogram (`Omega`), rigid motions, row embedding, disk deletion | 21 | 2,025 |

### Reading order

1. [`Certified.lean`](Certified.lean) and [`Certified/Windows.lean`](Certified/Windows.lean) — Public theorem statements (Mathlib-only entry points first).
2. [`Disk123/Plane`](Disk123/Plane) and [`Disk123/Patterns`](Disk123/Patterns) — Packing definitions, density, and row-shift constructions.
3. [`Disk123/Power`](Disk123/Power) — Perturbed power diagram, regularity equivalence, and exact period area.
4. [`Disk123/Foundations`](Disk123/Foundations), [`Disk123/Enclosures`](Disk123/Enclosures), [`Disk123/Short`](Disk123/Short), [`Disk123/Long`](Disk123/Long), and [`Disk123/Angles`](Disk123/Angles) — Local triangle excess and angular response bounds.
5. [`Disk123/Fans`](Disk123/Fans), [`Disk123/Words`](Disk123/Words), and [`Disk123/Edges`](Disk123/Edges) — Vertex redistribution and matched four-fan edge inequality.
6. [`Disk123/Incidence`](Disk123/Incidence), [`Disk123/Round`](Disk123/Round), [`Disk123/Stability`](Disk123/Stability), and [`Disk123/Rigidity`](Disk123/Rigidity) — Stability, frequencies, and periodic classification.
7. [`Engine`](Engine.lean), [`Certified/{Triangles,Fans,Intervals}`](Certified), and [`Plans/{Long,Words,Bands}`](Plans) — Kernel-checked finite inequalities.
8. [`tests/Audit.lean`](tests/Audit.lean) and [`docs/correspondence.md`](docs/correspondence.md) — Axiom/dependency audit and 109-item map to Pseudo-Proofs.

---

## 4. Building and verifying

Requirements: `elan` with the pinned toolchain in [`lean-toolchain`](lean-toolchain) (Lean `v4.34.1`) and the Mathlib revision in [`lake-manifest.json`](lake-manifest.json). On a fresh checkout without a Mathlib cache, run `bash verify.sh --cache` once to fetch Mathlib's `.olean` cache.

### Standard verification suite

Run from `Lean/`:

```bash
bash verify.sh
```

A full clean build spends most of its time kernel-reducing the 521 proof-plan modules in `Plans/`. On machines with limited memory, set `LEAN_NUM_THREADS=2` before running. `verify.sh` runs `lake build Certified` and checks 11 test files against recorded outputs in [`tests/expected/`](tests/expected):

1. [`tests/CheckCertified.lean`](tests/CheckCertified.lean) — Prints public statements, underlying definitions, and `#print axioms`.
2. [`tests/Alignment.lean`](tests/Alignment.lean) — Elaborates expanded statements matching written-proof conventions (lower-left squares, quantifier order, normalizations, and 43 additional axiom checks).
3. [`tests/Refinement.lean`](tests/Refinement.lean) — Verifies the power-diagram regularity equivalence and existence of strict perturbations.
4. [`tests/Audit.lean`](tests/Audit.lean) — Freezes `Disk123.Certified.euclidean` using Mathlib-only syntax and walks the kernel environment (`env.checked.get`) across `euclidean`, 24 core theorems, and 45 supplementary theorems, rejecting any non-theorem root, `isPartial`, `isUnsafe`, unapproved axiom, missing proof plan, or `Computed` import.
5. [`tests/Independent.lean`](tests/Independent.lean) — Independently proves periodic-lift power minima, cell polygon properties, and the four-fan edge inequality with explicit orientation reversal.
6. [`tests/Paths.lean`](tests/Paths.lean) — Proves exact minimization and attainment over outer words.
7. [`tests/Examples.lean`](tests/Examples.lean) — Verifies the unit-center examples and the shared-label counterexample (`11113333` at gap $1/10$).
8. [`tests/Rows.lean`](tests/Rows.lean) — Direct rectangle count and area bounds with explicit linear boundary errors for arbitrary rotations and translations.
9. [`tests/BinaryExample.lean`](tests/BinaryExample.lean) — Proves the exact density $30\pi/(\sqrt{3}(1 + 3\sqrt{5})^2)$ of the binary $\{1, 3\}$ lattice construction and strict separation from the upper bound.
10. [`tests/Article.lean`](tests/Article.lean) — Verifies fundamental parallelograms with explicit padding $2(\lVert u\rVert + \lVert v\rVert)$, mixed square/round window frequency sequences, varying-packing defect criteria, and vertex/incidence inequalities.
11. [`tests/Correspondence.lean`](tests/Correspondence.lean) — Parses [`docs/correspondence.md`](docs/correspondence.md), resolves all 295 source links to 287 declarations (204 theorems), and audits their combined kernel dependency closure.

### Verification summary

| Item | Result |
| :--- | :--- |
| Toolchain | `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Build target | `lake build Certified` (`4,233` jobs, exit `0`, `0` warnings; log in [`logs/FullBuild.log`](logs/FullBuild.log)) |
| `Audit.lean` (`euclidean`) | `1` theorem, `124,062` reachable declarations, `521` proof-plan modules |
| `Audit.lean` (core & supplementary) | `24` core theorems (`124,984` decls) and `45` supplementary theorems (`124,987` decls), all `521` proof plans |
| `Correspondence.lean` | `109` PP anchors, `295` Lean links, `287` declarations (`204` theorems), `125,119` reachable declarations |
| Axiom & safety gate | Strictly `propext`, `Classical.choice`, `Quot.sound`; `0` `isPartial`, `0` `isUnsafe`, `0` dependency on `Computed` |

### Additional checks (kernel replay, negative tests, and certificate regeneration)

All commands below run from `Lean/` and preserve existing build caches:

```bash
# Library check & mutation/rejection regression suite (requires unaltered audit to pass)
lake env lean tests/Check.lean
python3 tests/regression.py

# Kernel replay via leanchecker (re-checks cached .olean declarations in the Lean kernel)
LEAN_NUM_THREADS=1 REPLAY_JOBS=3 bash tools/replay.sh core long words bands
LEAN_NUM_THREADS=1 lake env leanchecker -v --fresh Disk123
LEAN_NUM_THREADS=1 lake env leanchecker -v --fresh Engine
```

To independently verify or regenerate the integer data tables and all 521 proof-plan modules byte for byte in a temporary workspace (Python 3.10+ and Bash):

```bash
python3 tools/make_tables.py
python3 tools/make_power.py
python3 tools/make_nodes.py
bash tools/regenerate.sh
```

The optional native-evaluation experiment `Computed` (outside `Certified`) can be inspected separately with `lake build Computed && lake env lean tests/CheckComputed.lean`.

# The maximum density of disk packings with radii 1, 2 and 3

The [article](main.tex) is a single self-contained English LaTeX document, including the certified numerical coefficient tables in Appendix B ([`sections/tables.tex`](sections/tables.tex)). All figures are drawn from coordinates with TikZ.

The main theorem gives the maximum upper density $7\pi/24$ for moving squares and disks. No proportions or periods are prescribed. The same value is a maximum for ordinary limits, even if contacts are forbidden. The frequency theorem assumes convergence to the maximum along the chosen sequence of windows. The classification by periodic row shifts has the additional hypothesis of double periodicity.

## Reading the argument

| Sections | Subject |
| :-- | :-- |
| [Introduction](sections/introduction.tex) | Main problem, Theorems 1–3, optimal row constructions, related density problems, the $\{1, 3\}$ comparison lattice, and proof overview |
| [Row patterns](sections/rows.tex) | Fivefold coordinates for row patterns, density and frequency limits, saturation, period areas, and single-disk deletion |
| [Power-diagram triangulation](sections/diagram.tex) | Power cells, tie-breaking perturbation, exact area on the period torus, and signed heights |
| [Triangles and angles](sections/triangles.tex) | Excess area, support conditions, gap profiles, short-gap concavity, triangle subdivision, angle floors, and angular responses |
| [Excess redistribution and shared edges](sections/fans.tex) | Corner shares, edge transfers, vertex demands, closed-walk bounds, outer-word minimization, and label-matched four-fan edge inequality |
| [Density, stability, and frequencies](sections/density.tex) | Periodic stability, square completion, proof of Theorem 1, binary $\{1, 3\}$ upper bound, two-sided defect bounds, and proof of Theorem 2 |
| [Doubly periodic maximizers](sections/periods.tex) | Uniform periodic limits, exact contacts, contact rhombi, bond-turn relations, row embedding, and proof of Theorem 3 |
| [Computation and Lean verification](sections/verification.tex) | Linear-programming coefficient search, standalone C++20/Python certificate check, and Lean 4 formalization |
| [Certified arithmetic](sections/arithmetic.tex) | Appendix A: directed-rounding interval arithmetic, elementary enclosures, and signed integer overflow bounds |
| [Certified numerical tables](sections/tables.tex) | Appendix B: complete gap-profile, height-coefficient, and edge-transfer tables |

The first table gives the outcomes reported by the cited study of the 164 compact ternary pairs. The second table gives density information for subsets of the present radii. Its interval for radii one and three has distinct endpoints. The bibliography is in [references.bib](references.bib).

## Typesetting

Run the following command from the directory containing this file with a LaTeX distribution that provides TikZ, `ntheorem`, `authblk`, `natbib`, `needspace`, and `ragged2e`. The article uses BibTeX with `plainnat`.

```bash
latexmk -pdf main.tex
```

The master document reads all section, figure, and table files by relative path. No external graphics, numerical software, or Lean installation are needed for typesetting.

## Reading and checking the Appendix B numerical tables

The first two tables in Appendix B give the 984 coefficients at the 41 knots, Table 5 in Section 5 (`tables/shares.tex`) gives the rational parts of the 18 corner shares, and the remaining six tables in Appendix B give the strict upper triangles for each unordered pair of opposite radii. Row and column reversal negates the transfer. Exchanging the opposite radii also exchanges the last two digits in each endpoint triple. These symmetries recover all $3^8$ directed entries.

With Python 3.10 or later, run

```bash
python3 check_tables.py
```

The [reader](check_tables.py) parses the tables in the [tables directory](tables), reconstructs both integer arrays, checks the examples and symmetries, and compares SHA-256 digests. If it finds the verifier it also compares every byte with the input files. The option `--export recovered` writes the two recovered files to a new directory named `recovered`.

## Running the finite certificate

In the article-only archive, the verifier is in `certificate` alongside this file. In the full project it is in `../Pseudo-Proofs/certificate`. The following commands work in either layout.

```bash
cert=certificate
if [ ! -f "$cert/run.sh" ]; then cert=../Pseudo-Proofs/certificate; fi
python3 check_tables.py --compare "$cert/data"
bash "$cert/run.sh"
```

The verifier requires Bash, Python 3, `sha256sum` and a C++20 compiler with signed 128-bit integers. The default uses GCC and OpenMP. For a serial run use `CXX=clang++ OPENMP=0 bash "$cert/run.sh"`. The additional setting `CHECK_UB=1` enables the undefined-behavior sanitizer. Use Python with assertions enabled.

Check exit status zero and look for `PASS geometry` and `PASS fans with gain 1/10000`. This run checks the finite comparisons in the article. The full project also contains the formal argument from the definitions of packing and density, with its own kernel-checked subdivisions and finite searches. The numbers of boxes visited by the two implementations need not agree.

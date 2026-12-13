---
namespace: 2_triangles/4_side_bound
imports:
  - 1_excess.md
  - 2_arithmetic.md
  - 3_short.md
  - ../1_plane/1_packing.md
  - ../1_plane/3_power.md
---

# The geometric inequality

Retain the squared side lengths $X, Y, Z$ and base power weights $w_i, w_j, w_k$ of [supported](1_excess.md#2_triangles/1_excess::def::supported). The height constraints yield both a polynomial constraint certifying uniform angle lower bounds and a division-free filter for the long-gap subdivision. Throughout this module, a box is a Cartesian product of closed intervals<sup>[intervals](2_arithmetic.md#2_triangles/2_arithmetic::def::intervals)</sup>.

---

<a id="2_triangles/4_side_bound::lem::gram"></a>`lem::gram` << [2_triangles/1_excess::def::supported](1_excess.md#2_triangles/1_excess::def::supported)

**Lemma (A necessary polynomial inequality).**
Set $p = w_i + w_j - X$, $q = w_i + w_k - Z$, and $t = w_j + w_k - Y$. Every supported triangle satisfies

$$
\mathcal{G} = 4 w_i w_j w_k + pqt - w_i t^2 - w_j q^2 - w_k p^2 \ge 0.
$$

**Proof.**

Direct algebraic expansion yields the polynomial identity

$$
\begin{aligned}
4X \mathcal{G}
&= \bigl(4XZ - (X + Z - Y)^2\bigr)\bigl(4X w_i - (X + w_i - w_j)^2\bigr) \\
&\quad - \bigl(2X(Z + w_i - w_k) - (X + w_i - w_j)(X + Z - Y)\bigr)^2.
\end{aligned}
$$

On any supported triangle, the first factor equals $16 A^2$ by Heron's formula, the second factor is at least $(2x H_{ij})^2 = 4X H_{ij}^2$ by [supported](1_excess.md#2_triangles/1_excess::def::supported), and the subtracted square equals $(8Ax H_{ij})^2 = 64 A^2 X H_{ij}^2$. Since $X > 0$, it follows that $\mathcal{G} \ge 0$. $\blacksquare$

---

<a id="2_triangles/4_side_bound::lem::angle_floor"></a>`lem::angle_floor` << [2_triangles/1_excess::def::triangle](1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::supported](1_excess.md#2_triangles/1_excess::def::supported), [2_triangles/1_excess::def::floors](1_excess.md#2_triangles/1_excess::def::floors)

**Lemma (Angle lower bounds).**
For every supported triangle and every tight triangle, the interior angle $\theta_i$ at radius $i$ opposite radii $j, k$ satisfies $\theta_i \ge c_i(j, k)$, where $c_i(j, k)$ is defined in [floors](1_excess.md#2_triangles/1_excess::def::floors).

**Proof.**

Tabulate rational verification parameters $(10^4 \kappa, 100 \lambda)$ by central radius $i$ and unordered opposite pair $jk$:

| $i$ | $11$ | $12$ | $13$ | $22$ | $23$ | $33$ |
| :-- | --: | --: | --: | --: | --: | --: |
| $1$ | 8678, 25 | 8678, 25 | 8678, 25 | 6448, 12 | 5735, 7 | 4266, 7 |
| $2$ | 9444, 25 | 9444, 25 | 9444, 25 | 7518, 10 | 7248, 0 | 5735, 6 |
| $3$ | 9689, 25 | 9689, 25 | 9689, 25 | 8364, 5 | 8080, 0 | 6674, 6 |

For all $18$ entries, the lower cosine polynomial $\mathrm{cs}_5$ from [elementary](2_arithmetic.md#2_triangles/2_arithmetic::lem::elementary) certifies $0 < \kappa \le \cos c_i(j, k)$. By the law of cosines, it therefore suffices to prove

$$
X + Z - Y \le 2\kappa x z.
$$

For tight triangles, direct substitution of $x = i + j$, $y = j + k$, $z = i + k$ certifies this rational inequality across all $18$ cases (checked in `angles.py`). For supported triangles, we split into two regimes:

1. **Large opposite side and special corner.**
   Suppose first that $Y \ge (j + k)^2 + 7$. Because $x^2 + z^2 - 2\kappa xz$ is convex separately in $x$ and $z$, its maximum over $[i + j, i + j + 2] \times [i + k, i + k + 2]$ is attained at one of the four corners. Evaluating all four corners across every ordered triple yields values at most $(j + k)^2 + 7 \le Y$, settling this regime. For the single triple $(i, j, k) = (1, 3, 3)$, the same corner check gives $x^2 + z^2 - 2\kappa xz \le 36 = (j + k)^2 \le Y$ on $[4, 5] \times [4, 6]$ and its transpose, covering all cases with $x \le 5$ or $z \le 5$.

2. **Remaining box via Bernstein expansion.**
   Set $u_0 = i + j$ and $v_0 = i + k$, except that $u_0 = v_0 = 5$ for $(i, j, k) = (1, 3, 3)$. It remains to handle the box

   $$
   \bigl[u_0^2, (i + j + 2)^2\bigr] \times \bigl[(j + k)^2, (j + k)^2 + 7\bigr] \times \bigl[v_0^2, (i + k + 2)^2\bigr]
   $$

   for $(X, Y, Z)$. Consider the polynomial

   $$
   4\kappa^2 XZ - (X + Z - Y)^2 - \lambda \mathcal{G},
   $$

   which has degree at most $2$ in each of $X, Y, Z$. On any interval $[l, r]$, a quadratic $f$ expands in the nonnegative Bernstein basis $(1 - s)^2, 2s(1 - s), s^2$ (with $s = (x - l) / (r - l)$) with coefficients

   $$
   f(l), \qquad 2 f\Bigl(\frac{l + r}{2}\Bigr) - \frac{f(l) + f(r)}{2}, \qquad f(r).
   $$

   Applying this transformation successively in $X, Y, Z$ produces $27$ rational Bernstein coefficients for each of the $27$ ordered triples. All $27 \cdot 27 = 729$ coefficients (verified in `angles.py`) are strictly positive, with minimum $76921 / 390625 > 0$. Since $\lambda \ge 0$ and $\mathcal{G} \ge 0$ by [gram](#2_triangles/4_side_bound::lem::gram), this implies $(X + Z - Y)^2 \le 4\kappa^2 XZ$ and hence $X + Z - Y \le 2\kappa xz$. $\blacksquare$

---

<a id="2_triangles/4_side_bound::lem::long_bound"></a>`lem::long_bound` << [2_triangles/1_excess::def::triangle](1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::supported](1_excess.md#2_triangles/1_excess::def::supported), [2_triangles/1_excess::def::profiles](1_excess.md#2_triangles/1_excess::def::profiles), [2_triangles/1_excess::def::excess](1_excess.md#2_triangles/1_excess::def::excess)

**Lemma (Excess with at least one long side).**
Every supported triangle having at least one gap greater than $3/5$ satisfies $E(T) - E_0(T) \ge \Phi(T)$.

**Proof.**

On side $ij$, set $g_{ij} = i + j + 2$ and define

$$
\tau_{ij} = x\Bigl(Y + Z - X + w_i + w_j - 2 w_k - (i - j) g_{ij} \frac{Z - Y}{X}\Bigr), \qquad
\upsilon_{ij} = \frac{(g_{ij}^2 - X)(X - (i - j)^2)}{4X}.
$$

Since $w_i - w_j = (i - j) g_{ij}$ and $4X w_i - (X + w_i - w_j)^2 = 4X \upsilon_{ij}$, the two conditions in [supported](1_excess.md#2_triangles/1_excess::def::supported) rewrite as $8A H_{ij} = \tau_{ij}$ and

<a id="2_triangles/4_side_bound::ineq::height_filter"></a>`ineq::height_filter`
$$
H_{ij}^2 \le \upsilon_{ij}, \qquad \tau_{ij}^2 \le 64 A^2 \upsilon_{ij},
$$

where the second inequality provides a division-free feasibility filter valid even when the interval enclosure of $A$ contains zero.

For each of the $10$ unordered radius types, `verify_geometry.cpp` recursively subdivides the closed gap cube $[0, 2]^3$ using the directed-rounding dyadic arithmetic of [intervals](2_arithmetic.md#2_triangles/2_arithmetic::def::intervals). Whenever two vertices share the same radius, both [height_filter](#2_triangles/4_side_bound::ineq::height_filter) and $\Phi(T)$ are symmetric under exchanging those two vertices and their opposite gaps; we therefore assume without loss of generality that opposite gaps for equal radii are nondecreasing, discarding any box whose intervals strictly violate that ordering. Any box contained in $[0, 3/5]^3$ is accepted immediately by [short_bound](3_short.md#2_triangles/3_short::prop::short_bound).

On each remaining box, we enclose $A^2$ via the nonnegative part of Heron's product

$$
\frac{(x + y + z)(-x + y + z)(x - y + z)(x + y - z)}{16},
$$

and compute enclosures for $\tau_{ij}$ and the nonnegative part of $\upsilon_{ij}$ on all three sides. If the lower endpoint of $\tau_{ij}^2 - 64 A^2 \upsilon_{ij}$ is strictly positive on any side, [height_filter](#2_triangles/4_side_bound::ineq::height_filter) rules out every supported triangle in the box and the box is discarded. Otherwise we enclose $H_{ij}$ inside $[-\sqrt{\sup \upsilon_{ij}}, \sqrt{\sup \upsilon_{ij}}]$, intersecting with the enclosure of $\tau_{ij} / (8A)$ whenever $\inf A > 0$ (discarding the box if the intersection is empty). No sign of $H_{ij}$ is assumed.

Next, we enclose $\Phi(T)$ by taking the interval hull of the linear interpolants of [profiles](1_excess.md#2_triangles/1_excess::def::profiles) on all knot segments meeting the box. Whenever $\inf A > 0$, we enclose $E(T)$ via [sectors](2_arithmetic.md#2_triangles/2_arithmetic::lem::sectors) and accept the box if the certified lower endpoint of $E(T)$ is at least the upper endpoint of $E_0(T) + \Phi(T)$. (In `verify_geometry.cpp`, accepted boxes are additionally required to pass a direct interval cosine check for the angle floors of [floors](1_excess.md#2_triangles/1_excess::def::floors); this extra check only refines the subdivision and does not enter the derivation of the excess inequality.) Any undecided box is bisected along a longest coordinate interval (breaking ties by first coordinate).

The finite binary subdivision terminates across all $10$ unordered types with the following box counts (including internal nodes and leaves) and maximum depths (from the root cube at depth $0$, against a failure threshold of $69$):

| Type | Boxes | Depth | Type | Boxes | Depth |
| :-- | --: | --: | :-- | --: | --: |
| 111 | 71,791 | 39 | 133 | 776,721 | 46 |
| 112 | 219,991 | 42 | 222 | 8,621 | 25 |
| 113 | 535,177 | 43 | 223 | 17,811 | 26 |
| 122 | 448,337 | 43 | 233 | 20,733 | 26 |
| 123 | 4,591,225 | 44 | 333 | 7,185 | 25 |

Every leaf is either certified or infeasible. By [subdivision](2_arithmetic.md#2_triangles/2_arithmetic::lem::subdivision), the inequality holds for every supported triangle with a gap exceeding $3/5$. $\blacksquare$

---

<a id="2_triangles/4_side_bound::thm::face_supply"></a>`thm::face_supply` << [1_plane/1_packing::def::periods](../1_plane/1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::saturation](../1_plane/1_packing.md#1_plane/1_packing::def::saturation), [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [1_plane/3_power::def::gaps](../1_plane/3_power.md#1_plane/3_power::def::gaps), [2_triangles/1_excess::def::triangle](1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::profiles](1_excess.md#2_triangles/1_excess::def::profiles), [2_triangles/1_excess::def::excess](1_excess.md#2_triangles/1_excess::def::excess)

**Theorem (Sum of geometric contributions).**
In the selected triangulation of a saturated packing of square period $L > 40$, summing once per $L\mathbb{Z}^2$-orbit over all faces $T$ and all unoriented edges $e$ gives

$$
\sum_T E(T) \ge \sum_T E_0(T) + \sum_e F_e(h_e).
$$

**Proof.**

By [support](1_excess.md#2_triangles/1_excess::lem::support), every selected face $T$ is a supported triangle, so either [short_bound](3_short.md#2_triangles/3_short::prop::short_bound) or [long_bound](#2_triangles/4_side_bound::lem::long_bound) yields $E(T) - E_0(T) \ge \Phi(T)$. Summing over all faces per period, each unoriented edge $e$ with endpoint radii $i, j$ and incident faces $T, T'$ contributes the signed-height sum

$$
\eta_{ij}(h_e)\bigl(H_{T, e} + H_{T', e}\bigr) \ge 0
$$

by [heights](../1_plane/3_power.md#1_plane/3_power::lem::heights) and the nonnegativity of $\eta_{ij}$<sup>[profiles](1_excess.md#2_triangles/1_excess::def::profiles)</sup>, while its two gap-profile terms combine into $F_e(h_e)$. Dropping the nonnegative height sums yields the theorem. $\blacksquare$

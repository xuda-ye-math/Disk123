---
namespace: 2_triangles/1_excess
imports:
  - ../1_plane/1_packing.md
  - ../1_plane/3_power.md
---

# Excess area

Keep $D = 7\pi / 24$ from [density](../1_plane/1_packing.md#1_plane/1_packing::def::density). A three-digit string such as $123$ or $233$ denotes an unordered triple of radii in nondecreasing order, with repetitions retained. In formulas, $i, j, k \in \{1, 2, 3\}$ denote the radii of a triangle's vertices in a specified order; when $i, j, k$ also label the corners, the three corners remain distinct even if some radii coincide.

---

<a id="2_triangles/1_excess::def::triangle"></a>`def::triangle` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing)

**Definition (Triangle parameters).**
For ordered corner radii $i, j, k \in \{1, 2, 3\}$, let $x, y, z$ be the side lengths along sides $ij, jk, ki$ (opposite corners $k, i, j$, respectively), and define the **edge gaps**

$$
h_{ij} = x - i - j, \qquad h_{jk} = y - j - k, \qquad h_{ki} = z - k - i.
$$

Whenever all three gaps lie in $[0, 2)$, the strict triangle inequality holds automatically (for instance, $x + z - y \ge 2i - h_{jk} > 0$), so $x, y, z$ determine a nondegenerate Euclidean triangle $T$. Write $A$ for its area and $\theta_i, \theta_j, \theta_k$ for its interior angles in radians. The triangle is called **tight** when all three gaps vanish; a subscript or superscript $0$ denotes tight quantities.

---

<a id="2_triangles/1_excess::def::supported"></a>`def::supported` << [def::triangle](#2_triangles/1_excess::def::triangle)

**Definition (Conditions on heights).**
Set squared side lengths and base power weights

$$
X = x^2, \quad Y = y^2, \quad Z = z^2, \qquad
w_i = (i + 1)^2, \quad w_j = (j + 1)^2, \quad w_k = (k + 1)^2.
$$

Given a real signed height $H_{ij}$ along each side $ij$ (positive toward the opposite vertex $k$), we call the triangle **supported** if its three gaps belong to $[0, 2)$ and its heights satisfy

$$
\begin{aligned}
8 A x H_{ij} &= 2X(Z + w_i - w_k) - (X + w_i - w_j)(X + Z - Y), \\
(2x H_{ij})^2 &\le 4X w_i - (X + w_i - w_j)^2,
\end{aligned}
$$

together with the cyclic permutations of both relations across the other two sides $jk$ and $ki$. Only these algebraic conditions are required in this definition.

---

<a id="2_triangles/1_excess::lem::support"></a>`lem::support` << [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [1_plane/3_power::def::gaps](../1_plane/3_power.md#1_plane/3_power::def::gaps), [def::triangle](#2_triangles/1_excess::def::triangle), [def::supported](#2_triangles/1_excess::def::supported)

**Lemma (From the diagram to the side conditions).**
Every selected face $T$ of the power-diagram triangulation, equipped with its signed heights $H_{ij} = H_{T, ij}$, is a supported triangle.

**Proof.**

By [heights](../1_plane/3_power.md#1_plane/3_power::lem::heights), all three edge gaps lie in $[0, 2)$. Place the vertices of $T$ in local Euclidean coordinates at $(0, 0)$, $(x, 0)$, and $(q_1, q_2)$ with $q_2 > 0$, and let $(p_1, H_{ij})$ be the original tie point $\omega_T$. By [perturb](../1_plane/3_power.md#1_plane/3_power::lem::perturb) and [cells](../1_plane/3_power.md#1_plane/3_power::lem::cells), $\omega_T$ is a tie for the original weights $w_i, w_j, w_k$ with strictly negative power, so $p_1^2 + H_{ij}^2 < w_i$.

Subtracting the original power equalities at $\omega_T$ and using $x q_2 = 2A$ gives

$$
2x p_1 = X + w_i - w_j, \quad
2x q_1 = X + Z - Y, \quad
2(p_1 q_1 + H_{ij} q_2) = Z + w_i - w_k, \quad
x q_2 = 2A.
$$

Eliminating $p_1, q_1, q_2$ produces the first relation of [supported](#2_triangles/1_excess::def::supported), while multiplying $p_1^2 + H_{ij}^2 \le w_i$ by $4X$ and substituting $2x p_1 = X + w_i - w_j$ gives the second. Repeating with each side horizontal verifies all three cyclic permutations. $\blacksquare$

---

<a id="2_triangles/1_excess::def::excess"></a>`def::excess` << [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density), [def::triangle](#2_triangles/1_excess::def::triangle)

**Definition (Excess and exceptional types).**
For a triangle $T$ of corner radii $i, j, k$, define its **excess** $E(T)$, its **exceptional indicator** $I(T)$, and the gain constant $\varepsilon$ by

$$
E(T) = DA - \frac{1}{2}\bigl(i^2 \theta_i + j^2 \theta_j + k^2 \theta_k\bigr), \qquad
I(T) = \begin{cases} 0 & \text{if } T \text{ has unordered type } 123 \text{ or } 233, \\ 1 & \text{otherwise}, \end{cases}
\qquad \varepsilon = \frac{1}{10000}.
$$

Write $E_0(ijk)$ for the excess of the tight triangle of radii $i, j, k$. The disk sectors are attached algebraically to the corners of $T$ whether or not each sector lies wholly inside $T$.

---

<a id="2_triangles/1_excess::lem::cancellation"></a>`lem::cancellation` << [def::triangle](#2_triangles/1_excess::def::triangle), [def::excess](#2_triangles/1_excess::def::excess)

**Lemma (The two tight types).**
For every triple of radii $i, j, k \in \{1, 2, 3\}$, the tight area and tight corner angles satisfy

$$
A_0 = \sqrt{ijk(i + j + k)}, \qquad
\cos\theta_i^0(j, k) = 1 - \frac{2jk}{(i + j)(i + k)}.
$$

Setting $\alpha = \arctan(4/3)$ and $\chi = \frac{5}{2}\alpha - \frac{3\pi}{4}$, we have

$$
E_0(123) = \chi < 0, \qquad E_0(233) = -2\chi.
$$

**Proof.**

Substituting the tight side lengths $x_0 = i + j$, $y_0 = j + k$, and $z_0 = k + i$ into Heron's formula $16 A_0^2 = (x_0 + y_0 + z_0)(-x_0 + y_0 + z_0)(x_0 - y_0 + z_0)(x_0 + y_0 - z_0)$ and into the law of cosines yields both general formulas.

For type $123$, the tight sides are $(3, 4, 5)$ with area $A_0 = 6$ and angles $\pi/2, \alpha, \pi/2 - \alpha$ in increasing order of radius. For type $233$, the tight sides are $(5, 5, 6)$ with area $A_0 = 12$ and angles $\pi - 2\alpha, \alpha, \alpha$. Evaluating [excess](#2_triangles/1_excess::def::excess) with $D = 7\pi / 24$ gives

$$
\begin{aligned}
E_0(123) &= 6D - \frac{1}{2}\Bigl(\frac{\pi}{2} + 4\alpha + 9\Bigl(\frac{\pi}{2} - \alpha\Bigr)\Bigr) = \frac{7\pi}{4} - \frac{5\pi}{2} + \frac{5}{2}\alpha = \chi, \\
E_0(233) &= 12D - \frac{1}{2}\bigl(4(\pi - 2\alpha) + 18\alpha\bigr) = \frac{7\pi}{2} - 2\pi - 5\alpha = -2\chi.
\end{aligned}
$$

Finally, $\cos^2(3\pi/10) = (5 - \sqrt{5})/8 < 9/25 = \cos^2\alpha$ (since $25(5 - \sqrt{5}) < 72$ is equivalent to $53 < 25\sqrt{5}$, i.e., $2809 < 3125$), so $\alpha < 3\pi/10$ and hence $\chi < 0$. $\blacksquare$

---

<a id="2_triangles/1_excess::def::profiles"></a>`def::profiles` << [def::triangle](#2_triangles/1_excess::def::triangle), [def::supported](#2_triangles/1_excess::def::supported)

**Definition (Piecewise linear functions).**
The integer table in `certificate/data/geometry.txt` defines nonnegative piecewise linear functions $f_{ij;k}$ and $\eta_{ij}$ on $[0, 2]$ for every unordered endpoint pair $ij$ and opposite radius $k$. Each of the $41$ rows begins with $100h = 5m$ ($0 \le m \le 40$), followed by the $18$ values $10^5 f_{ij;k}(h)$ (grouped by $ij = 11, 12, 13, 22, 23, 33$ with $k = 1, 2, 3$ in order) and the $6$ values $10^5 \eta_{ij}(h)$ in the same pair order.

Between consecutive knots $h = m/20$, each function is interpolated linearly, and exchanging $i$ and $j$ leaves both functions unchanged.

Every entry is nonnegative, every $f_{ij;k}$ vanishes at $h = 0$, and every $\eta_{ij}$ vanishes identically on $[0, 3/5]$ (as seen directly in the first $13$ rows). For any triangle $T$ with gaps in $[0, 2]$ and arbitrary real heights $H_{ij}, H_{jk}, H_{ki}$, define

$$
\Phi(T) = \sum_{ij \subset T} \bigl(f_{ij;k}(h_{ij}) + \eta_{ij}(h_{ij}) H_{ij}\bigr),
$$

summed over the three sides with their respective opposite radii (requiring support only in results that use the support constraints). For an unoriented edge $e$ with endpoints $i, j$ and opposite radii $k, l$, define the **total edge supply**

$$
F_e(h) = f_{ij;k}(h) + f_{ij;l}(h).
$$

---

<a id="2_triangles/1_excess::def::floors"></a>`def::floors` << [def::triangle](#2_triangles/1_excess::def::triangle)

**Definition (Bounds used for angles).**
For each central radius $i \in \{1, 2, 3\}$ and unordered opposite pair $jk$, define the lower angle bound $c_i(j, k)$ in radians by the following table of $1000 c_i(j, k)$:

| $i$ | $11$ | $12$ | $13$ | $22$ | $23$ | $33$ |
| :-- | --: | --: | --: | --: | --: | --: |
| $1$ | 520 | 520 | 520 | 870 | 960 | 1130 |
| $2$ | 335 | 335 | 335 | 720 | 760 | 960 |
| $3$ | 250 | 250 | 250 | 580 | 630 | 840 |

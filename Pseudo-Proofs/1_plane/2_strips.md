---
namespace: 1_plane/2_strips
imports:
  - 1_packing.md
---

# Rows of disks

In the construction of this module, center coordinates are conveniently expressed in fivefold coordinates $(5x, 5y)$ so that all positions are integers; radii and areas keep their ordinary units unless explicitly scaled. Throughout, we use the definitions of packings, density, and translation periods<sup>[packing](1_packing.md#1_plane/1_packing::def::packing), [density](1_packing.md#1_plane/1_packing::def::density), [periods](1_packing.md#1_plane/1_packing::def::periods)</sup>.

---

<a id="1_plane/2_strips::def::rows"></a>`def::rows` << [1_plane/1_packing::def::packing](1_packing.md#1_plane/1_packing::def::packing)

**Definition (Row pattern).**
Fix an arbitrary two-sided sign sequence $\sigma = (\sigma_n)_{n \in \mathbb{Z}}$ with $\sigma_n \in \{-1, 1\}$, and define integers $o_n$ recursively by $o_0 = 0$ and $o_{n+1} - o_n = 25 + 7\sigma_n$ for all $n \in \mathbb{Z}$. For each $(m, n) \in \mathbb{Z}^2$, place one disk of each radius at the following positions in fivefold coordinates:

$$
\begin{array}{c|cc}
r & 5x & 5y\\ \hline
3 & 50m + o_n & 24n\\
2 & 50m + o_n + 25 & 24n\\
1 & 50m + o_n + 16\sigma_n & 24n + 12
\end{array}
$$

This configuration, together with all of its translates and rotations in $\mathbb{R}^2$, is called a **row pattern**. Choosing any other integer $o_0$ merely translates the configuration. A **positive period** of $\sigma$ is an integer $q > 0$ such that $\sigma_{n+q} = \sigma_n$ for all $n \in \mathbb{Z}$.

---

<a id="1_plane/2_strips::lem::row_packing"></a>`lem::row_packing` << [1_plane/1_packing::def::packing](1_packing.md#1_plane/1_packing::def::packing), [def::rows](#1_plane/2_strips::def::rows)

**Lemma (Separation).**
Every row pattern is a valid packing.

**Proof.**

Because translations and rotations preserve distances, we may work in fivefold coordinates, where the permitted radii are $5$, $10$, and $15$.

1. **Within a single horizontal level.**
   Along a line $5y = 24n$ of large and medium centers, centers of equal radius are spaced by multiples of $50 \ge 30$, while large and medium centers are separated by at least $25 = 15 + 10$. Along a line $5y = 24n + 12$ of small centers, centers are spaced by multiples of $50 > 10$.

2. **Between consecutive larger rows.**
   Two consecutive rows $5y = 24n$ and $5y = 24(n + 1)$ have vertical separation $24$. Since $o_{n+1} - o_n \equiv 25 \pm 7 \pmod{50}$, reducing horizontal offsets modulo $50$ gives horizontal separations at least $18$ between equal radii and at least $7$ between distinct radii. The Euclidean distances therefore satisfy

   $$
   \sqrt{18^2 + 24^2} = 30 = 15 + 15, \qquad \sqrt{7^2 + 24^2} = 25 = 15 + 10.
   $$

3. **Between a small disk and adjacent larger rows.**
   A small center at $5y = 24n + 12$ lies at vertical distance $12$ from both row $n$ and row $n + 1$. Relative to row $n$, its horizontal offset from a large center is $16\sigma_n$ modulo $50$ and from a medium center is $16\sigma_n - 25 \equiv -9\sigma_n \pmod{50}$, giving distances

   $$
   \sqrt{16^2 + 12^2} = 20 = 15 + 5, \qquad \sqrt{9^2 + 12^2} = 15 = 10 + 5.
   $$

   Relative to row $n + 1$, its horizontal offset from a large center is

   $$
   16\sigma_n - (25 + 7\sigma_n) = 9\sigma_n - 25 \equiv -16\sigma_n \pmod{50},
   $$

   and from a medium center is $9\sigma_n \pmod{50}$, yielding the same minimum distances $20$ and $15$.

4. **Remaining pairs.**
   Vertical separation alone suffices for all remaining pairs: distinct lines of small disks are separated vertically by at least $24 > 10$; a small disk and any nonadjacent larger row are separated by at least $36 > 20$; and larger rows separated by two or more steps are separated by at least $48 > 30$.

Every pair of distinct disks therefore has disjoint interiors. $\blacksquare$

---

<a id="1_plane/2_strips::lem::full_rows"></a>`lem::full_rows` << [1_plane/1_packing::def::saturation](1_packing.md#1_plane/1_packing::def::saturation), [def::rows](#1_plane/2_strips::def::rows)

**Lemma (No room for another disk).**
Every row pattern is saturated.

**Proof.**

Undo the rigid motion and suppose for contradiction that a new unit disk can be added without overlapping any existing interior. Work in fivefold coordinates, where the new disk has radius $5$. Choose a row of large centers vertically nearest to the proposed center (taking the upper row in case of a tie), and on that row choose a horizontally nearest large center. In coordinates $(x, y)$ relative to this large center, we have $|x| \le 25$ and $-12 \le y < 12$.

By [row_packing](#1_plane/2_strips::lem::row_packing) and separation from the chosen large center at $(0, 0)$ and the adjacent medium centers at $(\pm 25, 0)$, the coordinates $(x, y)$ satisfy

$$
x^2 + y^2 \ge 400, \qquad (25 - |x|)^2 + y^2 \ge 225.
$$

Since $y^2 \le 144$, the first inequality forces $|x| \ge \sqrt{256} = 16$, while the second forces $25 - |x| \ge \sqrt{81} = 9$, that is, $|x| \le 16$. Equality must hold throughout, giving $|x| = 16$ and $y = -12$ (since $y < 12$).

Let $s \in \{-1, 1\}$ be the shift sign of the strip immediately below the chosen row, so that the large centers on the row below (at $y = -24$) have horizontal coordinates congruent to $-(25 + 7s) \pmod{50}$. The small centers in this strip lie at horizontal coordinates congruent to $-(25 + 7s) + 16s = -25 + 9s \equiv -16s \pmod{50}$. Thus the candidate $(-16s, -12)$ is already occupied by a small center. For the opposite candidate $(16s, -12)$, the horizontal offset to a large center on the row below is

$$
16s - (-25 - 7s) = 25 + 23s \equiv -2s \pmod{50},
$$

since $25 + 23 = 48 \equiv -2 \pmod{50}$ for $s = 1$ and $25 - 23 = 2 \equiv -2s \pmod{50}$ for $s = -1$. Choosing the nearest large center on the row below gives horizontal distance $2$ and squared distance $2^2 + 12^2 = 148 < 400$, contradicting separation. Hence no unit disk can be added. $\blacksquare$

---

<a id="1_plane/2_strips::prop::row_density"></a>`prop::row_density` << [1_plane/1_packing::def::packing](1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](1_packing.md#1_plane/1_packing::def::density), [def::rows](#1_plane/2_strips::def::rows)

**Proposition (Coverage in every large window).**
For every row pattern $P$, the covered fraction $\delta_P(W)$ converges to $D = 7\pi / 24$ uniformly over all moving square windows $W = Q(c, L)$ as $L \to \infty$ and all moving round windows $W = B(c, R)$ as $R \to \infty$. Along every such family, the center density $N_r(P, W) / |W|$ converges to $1/48$ for each $r \in \{1, 2, 3\}$.

**Proof.**

Return to ordinary coordinates and tile $\mathbb{R}^2$ by the half-open rectangles

$$
[10m, 10m + 10) \times \left[\frac{24}{5} n, \frac{24}{5}(n + 1)\right) \qquad (m, n \in \mathbb{Z}),
$$

moving this tiling rigidly with the row pattern. Each tile has area $48$, diameter $\sqrt{10^2 + (24/5)^2} < 12$, and contains exactly one center of each radius, since each of the three families in [rows](#1_plane/2_strips::def::rows) repeats horizontally with period $10$.

Every tile intersecting the boundary of $Q(c, L)$ or $B(c, R)$ lies inside a strip of width $12$ on either side of that boundary, whose area is $O(L)$ or $O(R)$ uniformly in $c$. Because the tiles are pairwise disjoint, dividing the number of tiles inside the window by $|W|$ shows that $N_r(P, W) / |W| = 1/48 + O(L^{-1})$ for squares and $1/48 + O(R^{-1})$ for disks, uniformly in $c$.

Similarly, replacing each disk of radius $r$ by a point mass of weight $\pi r^2$ at its center changes $|W \cap U(P)|$ only for disks whose centers lie within distance $3$ of $\partial W$, hence only within tiles lying at distance at most $15$ from $\partial W$. By [row_packing](#1_plane/2_strips::lem::row_packing) and [finite](1_packing.md#1_plane/1_packing::lem::finite), the covered fraction in $W$ therefore satisfies

$$
\delta_P(W) = \frac{\pi(1^2 + 2^2 + 3^2)}{48} + o(1) = \frac{7\pi}{24} + o(1) = D + o(1)
$$

uniformly in $c$. $\blacksquare$

---

<a id="1_plane/2_strips::prop::translations"></a>`prop::translations` << [1_plane/1_packing::def::periods](1_packing.md#1_plane/1_packing::def::periods), [def::rows](#1_plane/2_strips::def::rows)

**Proposition (All period areas).**
A row pattern with sign sequence $\sigma$ is doubly periodic if and only if $\sigma$ has a positive period. In all cases, its set of period areas is

$$
\{48q : q \in \mathbb{Z},\ q > 0,\ \sigma_{n+q} = \sigma_n \text{ for all } n \in \mathbb{Z}\}.
$$

In particular, when $\sigma$ has least positive period $p > 0$, the period areas are precisely the positive integer multiples of the least period area $48p$.

**Proof.**

Undo the rigid motion and work in fivefold coordinates. Any translation period $(a, b)$ must preserve the set of radius-$3$ centers. Because those centers lie on the horizontal lines $5y = 24n$, we have $b = 24q$ for some integer $q$, and horizontal invariance along every row is equivalent to the congruences

$$
a \equiv o_{n+q} - o_n \pmod{50} \qquad (n \in \mathbb{Z}).
$$

In particular $a$ is an integer. Subtracting the congruence at $n$ from the one at $n + 1$ yields

$$
(o_{n+q+1} - o_{n+q}) - (o_{n+1} - o_n) = 7(\sigma_{n+q} - \sigma_n) \equiv 0 \pmod{50}.
$$

Because $\sigma_{n+q} - \sigma_n \in \{-2, 0, 2\}$, this forces $\sigma_{n+q} = \sigma_n$ for all $n \in \mathbb{Z}$. Conversely, whenever $\sigma_{n+q} = \sigma_n$ for all $n$, the difference $o_{n+q} - o_n$ is independent of $n$, and translating by $(o_q - o_0, 24q)$ preserves all three families of centers in [rows](#1_plane/2_strips::def::rows).

The admissible vertical shifts $q$ therefore form a subgroup of $\mathbb{Z}$. If this subgroup is trivial, every period is a multiple of $(50, 0)$, so the packing is not doubly periodic and its set of period areas is empty. Otherwise, let $p > 0$ be the least positive period of $\sigma$. The full period lattice in fivefold coordinates is generated by

$$
(50, 0), \qquad (o_p - o_0, 24p),
$$

whose determinant is $1200p$. Dividing by $25$ to return to ordinary coordinates gives the fundamental (least) period area $48p$. The absolute determinants of pairs of linearly independent periods are precisely the positive integer multiples $48kp$ ($k \ge 1$), which coincide with the multiples $48q$ over all positive periods $q$ of $\sigma$. $\blacksquare$

---

<a id="1_plane/2_strips::cor::spectrum"></a>`cor::spectrum` << [1_plane/1_packing::def::periods](1_packing.md#1_plane/1_packing::def::periods), [def::rows](#1_plane/2_strips::def::rows), [1_plane/1_packing::def::density](1_packing.md#1_plane/1_packing::def::density)

**Corollary (Examples for every least area).**
For every positive integer $p$, there exists a doubly periodic packing of density $D$ whose sign sequence has least positive period $p$ and whose least period area is $48p$. There also exists a row pattern of density $D$ that is not doubly periodic.

**Proof.**

By [row_packing](#1_plane/2_strips::lem::row_packing) and [row_density](#1_plane/2_strips::prop::row_density), every row pattern is a packing of density $D$. For $p = 1$, choose the constant sign sequence $\sigma_n = 1$. For $p > 1$, set $\sigma_n = -1$ when $p \mid n$ and $\sigma_n = 1$ otherwise; a shift preserves $\sigma$ if and only if it preserves $p\mathbb{Z}$, so the least positive period is $p$ and [translations](#1_plane/2_strips::prop::translations) gives least period area $48p$.

Setting $\sigma_0 = -1$ and $\sigma_n = 1$ for $n \ne 0$ gives a sign sequence with no positive period, hence a row pattern with only horizontal periods. $\blacksquare$

---

<a id="1_plane/2_strips::prop::rectangle"></a>`prop::rectangle` << [1_plane/1_packing::def::packing](1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](1_packing.md#1_plane/1_packing::def::density), [1_plane/1_packing::def::periods](1_packing.md#1_plane/1_packing::def::periods)

**Proposition (A rectangular example).**
In ordinary coordinates, repeating disks of radii $3, 2, 1$ placed at $(0, 0)$, $(3, 4)$, and $(0, 4)$, respectively, by the rectangular period lattice $\mathbb{Z}(6, 0) + \mathbb{Z}(0, 8)$ yields a packing of density $D$.

**Proof.**

Equal-sized centers lie on translates of the lattice $\mathbb{Z}(6, 0) + \mathbb{Z}(0, 8)$ and are therefore at distance at least $6$ from one another. Between unlike sizes, the minimum center-to-center distances are $\sqrt{3^2 + 4^2} = 5$ between radii $3$ and $2$, $4$ between radii $3$ and $1$, and $3$ between radii $2$ and $1$, so all disks have disjoint interiors.

Each half-open $6 \times 8$ period rectangle of area $48$ contains exactly one center of each radius, and as in [row_density](#1_plane/2_strips::prop::row_density), boundary tiles contribute $o(1)$ per unit area, giving limiting density $(1 + 4 + 9)\pi / 48 = 7\pi / 24 = D$. (Equivalently, this is the constant-sign row pattern $\sigma_n \equiv 1$ rotated so that the positively oriented orthogonal periods $(18, -24)$ and $(32, 24)$ in fivefold coordinates become $(6, 0)$ and $(0, 8)$.) $\blacksquare$

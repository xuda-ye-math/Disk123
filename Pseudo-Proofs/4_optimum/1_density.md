---
namespace: 4_optimum/1_density
imports:
  - ../1_plane/1_packing.md
  - ../1_plane/3_power.md
  - ../2_triangles/1_excess.md
  - ../1_plane/4_area.md
  - ../3_fans/1_transfer.md
  - ../3_fans/2_words.md
  - ../3_fans/3_edge.md
  - ../2_triangles/4_side_bound.md
  - ../1_plane/2_strips.md
---

# The maximum density

We now combine the geometric triangle estimates and vertex-fan bounds over a saturated square period, then transfer the resulting inequality to arbitrary finite windows anywhere in the plane<sup>[packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [density](../1_plane/1_packing.md#1_plane/1_packing::def::density)</sup>.

---

<a id="4_optimum/1_density::def::defects"></a>`def::defects` << [1_plane/1_packing::def::periods](../1_plane/1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::saturation](../1_plane/1_packing.md#1_plane/1_packing::def::saturation), [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [1_plane/3_power::def::gaps](../1_plane/3_power.md#1_plane/3_power::def::gaps), [2_triangles/1_excess::def::excess](../2_triangles/1_excess.md#2_triangles/1_excess::def::excess)

**Definition (Defects per square period).**
For a saturated packing of square period $L > 40$ equipped with a selected power-diagram triangulation, define the per-period sums

$$
S = \sum_v r_v^2, \qquad M = \sum_T I(T), \qquad \Gamma = \sum_e h_e,
$$

where vertices $v$, faces $T$, and unoriented edges $e$ are each counted once per $L\mathbb{Z}^2$-orbit.

---

<a id="4_optimum/1_density::thm::stability"></a>`thm::stability` << [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density), [1_plane/1_packing::def::periods](../1_plane/1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::saturation](../1_plane/1_packing.md#1_plane/1_packing::def::saturation), [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [def::defects](#4_optimum/1_density::def::defects), [2_triangles/1_excess::def::excess](../2_triangles/1_excess.md#2_triangles/1_excess::def::excess)

**Theorem (Quantitative periodic bound).**
For every saturated packing of square period $L > 40$ and every selected triangulation,

$$
D L^2 - \pi S = \sum_T E(T) \ge \varepsilon (M + \Gamma) = \frac{M + \Gamma}{10000}.
$$

**Proof.**

Summing $E(T) = D A(T) - \frac{1}{2}\sum_{v \in T} r_v^2 \theta_v$ over all faces per period yields $D L^2$ from the area sum by [exact_area](../1_plane/4_area.md#1_plane/4_area::thm::exact_area), while the interior angles around every vertex $v$ sum to $2\pi$ by [mesh](../1_plane/3_power.md#1_plane/3_power::lem::mesh), leaving $-\pi S$.

At every vertex $v$ per period, summing $\psi_{v, e}(h_e)$ over the radial and opposite edges of one planar lift of the fan around $v$ gives a nonnegative total: for $\Delta_v \ne 0$ this is [demand](../3_fans/1_transfer.md#3_fans/1_transfer::lem::demand), whereas for $\Delta_v = 0$ we have $\Psi_v \ge 0$ by [near_balance](../3_fans/2_words.md#3_fans/2_words::lem::near_balance) and $\psi_{v, e} = 0$ by [payment](../3_fans/1_transfer.md#3_fans/1_transfer::def::payment). Thus every vertex satisfies

<a id="4_optimum/1_density::ineq::paid"></a>`ineq::paid`
$$
\Psi_v + \sum_e \psi_{v, e}(h_e) \ge 0.
$$

Along every unoriented edge $e$, the four incident geometric fans are compatible and admissible by [matched](../3_fans/3_edge.md#3_fans/3_edge::lem::matched), so [edge_law](../3_fans/3_edge.md#3_fans/3_edge::thm::edge_law) applies. Combining [face_supply](../2_triangles/4_side_bound.md#2_triangles/4_side_bound::thm::face_supply), [balance](../3_fans/1_transfer.md#3_fans/1_transfer::lem::balance), and [edge_law](../3_fans/3_edge.md#3_fans/3_edge::thm::edge_law) yields

$$
\begin{aligned}
D L^2 - \pi S
&\ge \sum_T E_0(T) + \sum_e F_e(h_e) \\
&\ge \varepsilon M + \sum_v \Psi_v + \sum_e F_e(h_e) \\
&\ge \varepsilon(M + \Gamma) + \sum_v \biggl(\Psi_v + \sum_e \psi_{v, e}(h_e)\biggr).
\end{aligned}
$$

In the final step, the four payments $\psi_{i, e}, \psi_{j, e}, \psi_{k, e}, \psi_{l, e}$ on each edge $e$ are regrouped to their respective vertices $i, j, k, l$. Because the two incident faces lie on opposite sides of $e$, these four vertices are distinct in $\mathbb{R}^2$, and since every edge has length strictly less than $10$<sup>[cells](../1_plane/3_power.md#1_plane/3_power::lem::cells)</sup>, their pairwise distances are strictly less than $20 < 40 < L$; hence they lie in four distinct $L\mathbb{Z}^2$-orbits.

Likewise, all endpoints of radial and opposite edges of a vertex's lifted star lie within distance less than $10$ of the center (giving diameter less than $20 < L$), so no two such edges can differ by a nonzero period translation, and degree at least $3$<sup>[mesh](../1_plane/3_power.md#1_plane/3_power::lem::mesh)</sup> ensures the cyclic list of opposite edges contains no repeated unoriented edge. Dropping the nonnegative vertex sum via [paid](#4_optimum/1_density::ineq::paid) completes the proof. $\blacksquare$

---

<a id="4_optimum/1_density::cor::window"></a>`cor::window` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density), [1_plane/1_packing::def::trimming](../1_plane/1_packing.md#1_plane/1_packing::def::trimming), [def::defects](#4_optimum/1_density::def::defects)

**Corollary (Uniform square estimate).**
For every packing $P$, every corner $c \in \mathbb{R}^2$, every $L > 40$, and every choice of trimming completion and selected triangulation,

$$
D L^2 - |Q(c, L) \cap U(P)| \ge \pi b + \frac{M + \Gamma}{10000} - 24L.
$$

In particular, $\delta_P(Q(c, L)) \le D + 24 / L$ uniformly in $P$ and $c$.

**Proof.**

By [trim](../1_plane/1_packing.md#1_plane/1_packing::lem::trim), $|Q(c, L) \cap U(P)| \le \pi(S - b) + 24L$, so

$$
D L^2 - |Q(c, L) \cap U(P)| \ge D L^2 - \pi S + \pi b - 24L.
$$

Substituting [stability](#4_optimum/1_density::thm::stability) gives the first inequality, and dropping the nonnegative terms $\pi b$ and $(M + \Gamma) / 10000$ and dividing by $L^2$ gives the uniform upper bound. $\blacksquare$

---

<a id="4_optimum/1_density::thm::maximum"></a>`thm::maximum` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density)

**Theorem (Sharp density for radii one, two and three).**
For either window shape (squares $Q(c, L)$ or closed disks $B(c, R)$) and every choice of window positions $c$ depending arbitrarily on the size parameter, the maximum upper density over all packings with radii in $\{1, 2, 3\}$ is

$$
D = \frac{7\pi}{24}.
$$

The same value is the maximum among ordinary limits, with no proportions of the three radii prescribed.

**Proof.**

By [window](#4_optimum/1_density::cor::window), $\delta_P(Q(c, L)) \le D + 24 / L$ uniformly in $c$, which immediately gives the upper bound $D$ for all moving square windows and, via [square_to_round](../1_plane/1_packing.md#1_plane/1_packing::lem::square_to_round), for all moving round windows as well. Conversely, by [row_packing](../1_plane/2_strips.md#1_plane/2_strips::lem::row_packing) and [row_density](../1_plane/2_strips.md#1_plane/2_strips::prop::row_density), any fixed row pattern is a valid packing whose covered fraction converges to $D$ as an ordinary limit across all moving square and round windows simultaneously (including fixed-origin squares defining $\overline{\delta}(P)$ and origin-centered round windows). $\blacksquare$

---

<a id="4_optimum/1_density::lem::spread"></a>`lem::spread` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density)

**Lemma (A bounded displacement removing contacts).**
For every packing $P$, there exists a strict packing $P'$ with the same multiset of radii such that, for every $c \in \mathbb{R}^2$ and every $L > 40$,

$$
\bigl||Q(c, L) \cap U(P)| - |Q(c, L) \cap U(P')|\bigr| \le 36L.
$$

**Proof.**

Construct $P'$ by moving each center $(x, y)$ to $(x + \arctan x, y + \arctan y)$ while keeping its radius unchanged. Strict monotonicity of $\arctan$ strictly increases every nonzero coordinate difference in absolute value and preserves zero differences, so the Euclidean distance between any two distinct centers strictly increases and all closed disks become pairwise disjoint. Moreover, every coordinate shifts by strictly less than $\pi / 2 < 2$.

Consider the inner square obtained by removing a strip of width $9$ from each side of $Q(c, L)$. Any disk of $P$ intersecting this inner square has its center within distance $3$ of the inner square, shifts by at most $2$ in each coordinate, and has radius at most $3$; since $3 + 2 + 3 < 9$, the displaced disk lies wholly inside $Q(c, L)$.

Summing disk areas via [finite](../1_plane/1_packing.md#1_plane/1_packing::lem::finite) shows that $|Q(c, L) \cap U(P')|$ is at least the covered area of $P$ inside the inner square, which differs from $|Q(c, L) \cap U(P)|$ by at most the border area $L^2 - (L - 18)^2 \le 36L$. Because the inverse displacement also shifts every coordinate by less than $2$, reversing the roles of $P$ and $P'$ yields the opposite inequality with the same bound. $\blacksquare$

---

<a id="4_optimum/1_density::thm::strict_limit"></a>`thm::strict_limit` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density)

**Theorem (Simultaneous strict separation and attainment).**
There exists a single strict packing using all three radii whose covered fraction converges to $D = 7\pi / 24$ in every family of moving square windows and every family of moving round windows. In particular, $D$ is the maximum achievable ordinary limit among strict packings using all three radii.

**Proof.**

Apply [spread](#4_optimum/1_density::lem::spread) to any row pattern<sup>[rows](../1_plane/2_strips.md#1_plane/2_strips::def::rows)</sup>. The resulting strict packing $P'$ uses all three radii, and its covered fraction in every square $Q(c, L)$ ($L > 40$) differs from that of the row pattern by at most $36 / L$. By [row_density](../1_plane/2_strips.md#1_plane/2_strips::prop::row_density), $\delta_{P'}(Q(c, L)) \to D$ uniformly in $c$ as $L \to \infty$, and [square_to_round](../1_plane/1_packing.md#1_plane/1_packing::lem::square_to_round) extends this uniform limit to all moving round windows $B(c, R)$. Optimality follows directly from [maximum](#4_optimum/1_density::thm::maximum). $\blacksquare$

---
namespace: 4_optimum/2_stability
imports:
  - 1_density.md
  - ../1_plane/3_power.md
  - ../2_triangles/1_excess.md
  - ../2_triangles/2_arithmetic.md
  - ../3_fans/1_transfer.md
  - ../1_plane/1_packing.md
  - ../1_plane/4_area.md
---

# Equality along large windows

Retain a saturated $L\mathbb{Z}^2$-periodic packing ($L > 40$) and its per-period quantities $S, M, \Gamma$<sup>[defects](1_density.md#4_optimum/1_density::def::defects)</sup>. Combining local incidence bounds with a reverse upper estimate on $D L^2 - \pi S$ yields a two-sided characterization of equality along arbitrary growing windows, asymptotic center frequencies for all three radii, and a strict upper bound when radius $2$ is omitted.

---

<a id="4_optimum/2_stability::def::burden"></a>`def::burden` << [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [1_plane/3_power::def::gaps](../1_plane/3_power.md#1_plane/3_power::def::gaps), [2_triangles/1_excess::def::excess](../2_triangles/1_excess.md#2_triangles/1_excess::def::excess), [4_optimum/1_density::def::defects](1_density.md#4_optimum/1_density::def::defects)

**Definition (Contributions at a vertex).**
Define the **local face defect** $\zeta_T$, the **vertex defect** $\zeta_v$, and the **total defect** $\zeta_*$ by

$$
\zeta_T = I(T) + 1000 \sum_{e \subset T} h_e, \qquad
\zeta_v = \sum_{T \ni v} \zeta_T, \qquad
\zeta_* = \sum_v \zeta_v = 3M + 6000 \Gamma,
$$

where the last equality counts three vertices per face and two faces per unoriented edge. Let $a_v$ denote the number of faces of type $123$ incident to $v$, $n_r$ the number of centers of radius $r \in \{1, 2, 3\}$ per period, and $n = n_1 + n_2 + n_3$.

---

<a id="4_optimum/2_stability::lem::incidence"></a>`lem::incidence` << [2_triangles/1_excess::def::triangle](../2_triangles/1_excess.md#2_triangles/1_excess::def::triangle), [def::burden](#4_optimum/2_stability::def::burden)

**Lemma (Counts at a vertex with small gaps).**
If $\zeta_v < 1$, then the counts of incident faces of types $(123, 233)$ at $v$ are $(4, 0)$, $(4, 2)$, and $(4, 4)$ for radii $r_v = 1, 2, 3$, respectively. Consequently, at every vertex $v$,

$$
|a_v - 4| \le 21 \zeta_v, \qquad a_v \ge 4 - 4 \zeta_v.
$$

**Proof.**

Suppose $\zeta_v < 1$. Then every face incident to $v$ has type $123$ or $233$, and every side of every such face has gap at most $h_0 = 1/1000$.

Fix an incident face with corner radius $i = r_v$ and remaining radii $j, k$, put $x_0 = i + j$, $y_0 = j + k$, $z_0 = k + i$, and write $q_0 = \cos\theta_i^0 = (x_0^2 + z_0^2 - y_0^2) / (2 x_0 z_0)$. Direct evaluation verifies $x_0 - q_0 z_0 \ge 0$ and $z_0 - q_0 x_0 \ge 0$ at every corner of a $123$ or $233$ triangle. Denoting the three edge gaps by $h_1, h_2, h_3 \in [0, h_0]$ (with $h_2$ opposite corner $i$), the law of cosines rearranges to

$$
\begin{aligned}
2(x_0 + h_1)(z_0 + h_3)(\cos\theta_i - q_0)
&= 2(x_0 - q_0 z_0) h_1 + 2(z_0 - q_0 x_0) h_3 \\
&\quad + h_1^2 + h_3^2 - 2 q_0 h_1 h_3 - 2 y_0 h_2 - h_2^2.
\end{aligned}
$$

Because $0 \le h_1^2 + h_3^2 - 2 q_0 h_1 h_3 \le (h_1 + h_3)^2$, this yields the bracket

$$
q_0 - \frac{2 y_0 h_0 + h_0^2}{2 x_0 z_0}
\le \cos\theta_i \le
q_0 + \frac{2(1 - q_0)(x_0 + z_0) h_0 + 4 h_0^2}{2 x_0 z_0}.
$$

Dividing the endpoints in the following table by $20000$ and checking $\mathrm{cs}_7$ at each left endpoint and $\mathrm{cs}_6$ at each right endpoint via [sectors](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::lem::sectors) (reproduced in `local.py`) certifies every listed angle enclosure for $20000 \theta_i$:

| $i$ | $20000 \theta_i$ for $123$ | $20000 \theta_i$ for $233$ |
| :-- | :-- | :-- |
| $1$ | $[31404, 31425]$ | absent |
| $2$ | $[18540, 18553]$ | $[25734, 25746]$ |
| $3$ | $[12845, 12895]$ | $[18525, 18570]$ |

By [replay](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::rem::replay), $2\pi \cdot 20000$ lies strictly between $125663$ and $125664$. Since $11 \cdot 12845 > 125664$, at most $10$ faces can meet $v$. Testing all pairs of nonnegative counts summing to at most $10$ against the requirement that the sum of lower endpoints be at most $125663$ and the sum of upper endpoints be at least $125664$ leaves uniquely $(4, 0)$, $(4, 2)$, and $(4, 4)$ for $i = 1, 2, 3$.

When $\zeta_v < 1$, we thus have $a_v = 4$, so both inequalities hold trivially. When $\zeta_v \ge 1$, both inequalities follow from $0 \le a_v \le 25$ by [balance](../3_fans/1_transfer.md#3_fans/1_transfer::lem::balance). $\blacksquare$

---

<a id="4_optimum/2_stability::lem::proportions"></a>`lem::proportions` << [4_optimum/1_density::def::defects](1_density.md#4_optimum/1_density::def::defects), [def::burden](#4_optimum/2_stability::def::burden)

**Lemma (Incidence estimate).**
For every $r \in \{1, 2, 3\}$,

$$
4|14 n_r - S| \le 273 \zeta_*, \qquad 14n - 3S \le 205 \zeta_*.
$$

**Proof.**

On every face of type $123$, the three corner values of $14 \mathbf{1}_{\{r_v = r\}} - r_v^2$ sum to $14 - (1 + 4 + 9) = 0$, so summing over all $123$ faces gives $\sum_v a_v (14 \mathbf{1}_{\{r_v = r\}} - r_v^2) = 0$. Since $|14 \mathbf{1}_{\{r_v = r\}} - r_v^2| \le 13$, applying [incidence](#4_optimum/2_stability::lem::incidence) yields

$$
4|14 n_r - S| = \biggl|\sum_v (4 - a_v)\bigl(14 \mathbf{1}_{\{r_v = r\}} - r_v^2\bigr)\biggr| \le 13 \cdot 21 \sum_v \zeta_v = 273 \zeta_*.
$$

Summing this bound over $r \in \{1, 2, 3\}$ and using $3 \cdot 273 / 4 = 204.75 < 205$ gives the second inequality. $\blacksquare$

---

<a id="4_optimum/2_stability::lem::reverse_bound"></a>`lem::reverse_bound` << [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density), [1_plane/1_packing::def::periods](../1_plane/1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::saturation](../1_plane/1_packing.md#1_plane/1_packing::def::saturation), [4_optimum/1_density::def::defects](1_density.md#4_optimum/1_density::def::defects), [def::burden](#4_optimum/2_stability::def::burden)

**Lemma (Reverse estimate for the excess).**
For every saturated $L\mathbb{Z}^2$-periodic packing ($L > 40$),

$$
D L^2 - \pi S \le 1000 \zeta_* \le 6000000(M + \Gamma).
$$

**Proof.**

For each triangle $T$, set $A_* = 12 - 6 \mathbf{1}_{\{T \text{ has type } 123\}}$. We first claim that

<a id="4_optimum/2_stability::ineq::face_error"></a>`ineq::face_error (?)`
$$
A(T) \le A_* + 1000 \zeta_T.
$$

In Heron's product $16 A^2 = (x + y + z)(-x + y + z)(x - y + z)(x + y - z)$, each of the four factors belongs to $[0, 24]$ for both the tight and actual side lengths, and changes by at most $\sum_{e \subset T} h_e$ between them. Adjusting one factor at a time gives $16(A^2 - A_0^2) \le 4 \cdot 24^3 \sum_{e \subset T} h_e$.

For types $123$ and $233$, [cancellation](../2_triangles/1_excess.md#2_triangles/1_excess::lem::cancellation) gives $A_0 = 6 = A_*$ and $A_0 = 12 = A_*$, respectively; for any exceptional type, $16 A_0^2 \le 16 \cdot 27 \cdot 9 < 10^5$. Thus $16(A^2 - A_*^2) \le 10^5 \zeta_T$ in every case. Whenever $A > A_*$, dividing by $16(A + A_*) \ge 192$ yields $A - A_* \le (10^5 / 192) \zeta_T \le 1000 \zeta_T$, proving [face_error](#4_optimum/2_stability::ineq::face_error) (the case $A \le A_*$ is immediate).

Summing [face_error](#4_optimum/2_stability::ineq::face_error) over all $6n$ triangle corners per period (counting each face three times) and applying [exact_area](../1_plane/4_area.md#1_plane/4_area::thm::exact_area) together with $a_v \ge 4 - 4\zeta_v$ from [incidence](#4_optimum/2_stability::lem::incidence) yields

$$
3 L^2 \le 72n - 6 \sum_v a_v + 1000 \zeta_* \le 48n + 1024 \zeta_*.
$$

Substituting $L^2 \le 16n + \frac{1024}{3} \zeta_*$ into $D L^2 - \pi S$ and invoking $14n - 3S \le 205 \zeta_*$ from [proportions](#4_optimum/2_stability::lem::proportions) gives

$$
D L^2 - \pi S
\le \pi \biggl(\frac{7}{24} \cdot \frac{16 \cdot 205}{14} + \frac{7 \cdot 1024}{72}\biggr) \zeta_*
= \pi \biggl(\frac{205}{3} + \frac{7 \cdot 1024}{72}\biggr) \zeta_*
\le 1000 \zeta_*.
$$

Finally, substituting $\zeta_* = 3M + 6000 \Gamma \le 6000(M + \Gamma)$ yields the second inequality. $\blacksquare$

---

<a id="4_optimum/2_stability::def::score"></a>`def::score` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density), [1_plane/1_packing::def::saturation](../1_plane/1_packing.md#1_plane/1_packing::def::saturation), [1_plane/1_packing::def::trimming](../1_plane/1_packing.md#1_plane/1_packing::def::trimming), [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [4_optimum/1_density::def::defects](1_density.md#4_optimum/1_density::def::defects)

**Definition (A choice of defects in each window).**
Given a packing $P$, for every $L > 40$ select a trimming completion of $Q(0, L)$ and a selected triangulation of that completion (which exist by [trim](../1_plane/1_packing.md#1_plane/1_packing::lem::trim) and [perturb](../1_plane/3_power.md#1_plane/3_power::lem::perturb)). For any fixed family of such choices, define the normalized defect score

$$
s(L) = \frac{b_L + M_L + \Gamma_L}{L^2} \qquad (L > 40),
$$

and set $s(L) = 0$ for $0 < L \le 40$.

---

<a id="4_optimum/2_stability::thm::bounds"></a>`thm::bounds` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density), [1_plane/1_packing::def::saturation](../1_plane/1_packing.md#1_plane/1_packing::def::saturation), [1_plane/1_packing::def::trimming](../1_plane/1_packing.md#1_plane/1_packing::def::trimming), [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [4_optimum/1_density::def::defects](1_density.md#4_optimum/1_density::def::defects)

**Theorem (Two-sided window bound).**
For every packing $P$, every corner $c \in \mathbb{R}^2$, every $L > 40$, and every unit-disk completion from [completion](../1_plane/1_packing.md#1_plane/1_packing::lem::completion) and every selected triangulation from [perturb](../1_plane/3_power.md#1_plane/3_power::lem::perturb) of the trimmed square $Q(c, L)$,

$$
\pi b + \frac{M + \Gamma}{10000} - 24L
\le D L^2 - |Q(c, L) \cap U(P)|
\le \pi b + 6000000(M + \Gamma).
$$

**Proof.**

The lower bound is [window](1_density.md#4_optimum/1_density::cor::window). For the upper bound, [trim](../1_plane/1_packing.md#1_plane/1_packing::lem::trim) gives $|Q(c, L) \cap U(P)| \ge \pi(S - b)$, so $D L^2 - |Q(c, L) \cap U(P)| \le D L^2 - \pi S + \pi b$; applying [reverse_bound](#4_optimum/2_stability::lem::reverse_bound) completes the proof. $\blacksquare$

---

<a id="4_optimum/2_stability::thm::criterion"></a>`thm::criterion` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density), [1_plane/1_packing::def::saturation](../1_plane/1_packing.md#1_plane/1_packing::def::saturation), [1_plane/1_packing::def::trimming](../1_plane/1_packing.md#1_plane/1_packing::def::trimming), [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [4_optimum/1_density::def::defects](1_density.md#4_optimum/1_density::def::defects), [def::score](#4_optimum/2_stability::def::score)

**Theorem (Equality criterion).**
For any packing $P$ and any fixed family of choices in [score](#4_optimum/2_stability::def::score),

$$
\overline{\delta}(P) = D \quad \Longleftrightarrow \quad \liminf_{L \to \infty} s(L) = 0.
$$

More generally, along any sequence of packings $P_m$ and squares $Q(c_m, L_m)$ with $L_m \to \infty$ (with arbitrary unit-disk completions from [completion](../1_plane/1_packing.md#1_plane/1_packing::lem::completion) and triangulations from [perturb](../1_plane/3_power.md#1_plane/3_power::lem::perturb)), $\delta_{P_m}(Q(c_m, L_m)) \to D$ if and only if $(b + M + \Gamma) / L_m^2 \to 0$.

**Proof.**

Dividing [bounds](#4_optimum/2_stability::thm::bounds) by $L^2$ gives, for every $L > 40$,

$$
\frac{b + M + \Gamma}{10000 L^2} - \frac{24}{L}
\le D - \delta_P(Q(c, L))
\le \frac{6000000(b + M + \Gamma)}{L^2}.
$$

Since $b, M, \Gamma \ge 0$, squeezing in either direction establishes the sequential equivalence immediately. Specializing to $c = 0$ and a fixed packing $P$, $s(L)$ is nonnegative and bounded for large $L$, so $\liminf_{L \to \infty} s(L) = 0$ if and only if $\liminf_{L \to \infty} (D - \delta_P(Q(0, L))) = 0$, which is equivalent to $\overline{\delta}(P) = D$. $\blacksquare$

---

<a id="4_optimum/2_stability::thm::frequencies"></a>`thm::frequencies` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density)

**Theorem (Number of centers in nearly optimal squares).**
Let $P_m$ be packings and $Q(c_m, L_m)$ be squares with $L_m \to \infty$ and $\delta_{P_m}(Q(c_m, L_m)) \to D$. Then for each $r \in \{1, 2, 3\}$,

$$
\lim_{m \to \infty} \frac{N_r(P_m, Q(c_m, L_m))}{L_m^2} = \frac{1}{48}.
$$

**Proof.**

Rotating each pair $(P_m, W_m)$ if necessary aligns every square window with the coordinate axes as $Q(c_m, L_m)$, and discarding finitely many terms ensures $L_m > 40$. For each remaining $m$, choose a unit-disk completion from [completion](../1_plane/1_packing.md#1_plane/1_packing::lem::completion) and a selected triangulation from [perturb](../1_plane/3_power.md#1_plane/3_power::lem::perturb) of the trimmed square $Q(c_m, L_m)$.

By [criterion](#4_optimum/2_stability::thm::criterion), $b + M + \Gamma = o(L_m^2)$, hence $\zeta_* = o(L_m^2)$ by [burden](#4_optimum/2_stability::def::burden) and $S / L_m^2 \to D / \pi = 7/24$ by [trim](../1_plane/1_packing.md#1_plane/1_packing::lem::trim). Applying [proportions](#4_optimum/2_stability::lem::proportions) gives $n_r / L_m^2 \to (7/24) / 14 = 1/48$ for each $r \in \{1, 2, 3\}$. Because $N_r(P_m, Q(c_m, L_m))$ differs from $n_r$ by at most $b + 24 L_m / \pi$ by [trim](../1_plane/1_packing.md#1_plane/1_packing::lem::trim), dividing by $L_m^2$ yields $N_r(P_m, Q(c_m, L_m)) / L_m^2 \to 1/48$. $\blacksquare$

---

<a id="4_optimum/2_stability::cor::round_frequencies"></a>`cor::round_frequencies` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density)

**Corollary (Number of centers in nearly optimal round windows).**
Let $P_m$ be packings and $B(c_m, R_m)$ be closed disks with $R_m \to \infty$ and $\delta_{P_m}(B(c_m, R_m)) \to D$. Then for each $r \in \{1, 2, 3\}$,

$$
\lim_{m \to \infty} \frac{N_r(P_m, B(c_m, R_m))}{\pi R_m^2} = \frac{1}{48}.
$$

**Proof.**

Fix $r \in \{1, 2, 3\}$ and any tolerance $\eta > 0$. We first observe that there exist $s_0 > 40$ and $\delta_0 > 0$ such that for every packing $P$ and every square $Q(c, s)$ of side $s \ge s_0$ with $\delta_P(Q(c, s)) \ge D - \delta_0$, one has $|N_r(P, Q(c, s)) / s^2 - 1/48| \le \eta$. Otherwise, there would exist counterexamples of sides $s_k \ge k$ with covered fractions at least $D - 1/k$; since [window](1_density.md#4_optimum/1_density::cor::window) bounds their covered fractions above by $D + 24 / s_k$, their covered fractions would tend to $D$, contradicting [frequencies](#4_optimum/2_stability::thm::frequencies).

Discarding finitely many indices so that $s_m = \sqrt{R_m} > \max(40, s_0)$, let $\mathcal{Q}_m$ be the collection of closed tiles in an axis-aligned square grid of side $s_m$ intersecting $B(c_m, R_m)$. Their total area $|\mathcal{Q}_m| s_m^2$ lies between $\pi R_m^2$ and $\pi(R_m + \sqrt{2} s_m)^2$. Since $\bigcup \mathcal{Q}_m$ covers $B(c_m, R_m)$ and every tile has covered fraction at most $D + 24 / s_m$ by [window](1_density.md#4_optimum/1_density::cor::window), the average covered fraction over $\mathcal{Q}_m$ tends to $D$.

Hence the fraction of tiles in $\mathcal{Q}_m$ with covered fraction below $D - \delta_0$ tends to $0$. On all remaining tiles, $N_r / s_m^2$ stays within $\eta$ of $1/48$, while even on exceptional tiles the disjoint open unit disks around centers bound $N_r / s_m^2$ by $(s_m + 2)^2 / (\pi s_m^2) = O(1)$.

Summing tile counts over $\mathcal{Q}_m$ overcounts centers on shared grid lines and includes centers outside $B(c_m, R_m)$. Within each tile, open unit disks around boundary centers lie in a strip of area $O(s_m)$, contributing $O(s_m)$ boundary centers per tile and $O(R_m^2 / s_m) = o(R_m^2)$ in total. Centers in $\bigcup \mathcal{Q}_m \setminus B(c_m, R_m)$ have their open unit disks inside the annulus $B(c_m, R_m + \sqrt{2} s_m + 1) \setminus B(c_m, R_m - 1)$ of area $O(R_m s_m) = o(R_m^2)$. Dividing by $\pi R_m^2$ therefore yields

$$
\limsup_{m \to \infty} \biggl|\frac{N_r(P_m, B(c_m, R_m))}{\pi R_m^2} - \frac{1}{48}\biggr| \le \eta.
$$

Letting $\eta \to 0$ proves the corollary. (For any mixed sequence of squares and disks, applying [frequencies](#4_optimum/2_stability::thm::frequencies) and this corollary to each infinite subsequence of a fixed shape yields the same limit $1/48$.) $\blacksquare$

---

<a id="4_optimum/2_stability::cor::no_two"></a>`cor::no_two` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density)

**Corollary (An upper bound without the middle radius).**
If a packing $P$ uses only radii $1$ and $3$, then its upper density in any family of moving square or round windows satisfies

$$
\limsup \delta_P(W) \le D_{13} = \frac{45000\pi}{45000\pi + 1} D < D.
$$

**Proof.**

For any $c \in \mathbb{R}^2$ and $L > 40$, trim $Q(c, L)$ and form a completion via [completion](../1_plane/1_packing.md#1_plane/1_packing::lem::completion). Because completion adds only unit disks, the completed periodic packing still contains no disk of radius $2$. Every face of its triangulation is therefore exceptional<sup>[excess](../2_triangles/1_excess.md#2_triangles/1_excess::def::excess)</sup>, giving $M = 2n$ by [exact_area](../1_plane/4_area.md#1_plane/4_area::thm::exact_area), where $n$ is the number of centers per period. Since $S \le 9n$, [stability](1_density.md#4_optimum/1_density::thm::stability) yields

$$
D L^2 \ge \pi S + \frac{2n}{10000} \ge \biggl(\pi + \frac{1}{45000}\biggr) S,
$$

so $\pi S \le D_{13} L^2$. Combining this with $|Q(c, L) \cap U(P)| \le \pi S + 24L$ from [trim](../1_plane/1_packing.md#1_plane/1_packing::lem::trim) gives $\delta_P(Q(c, L)) \le D_{13} + 24 / L$ uniformly in $c$. Passing to the upper limit establishes the square bound, and [square_to_round](../1_plane/1_packing.md#1_plane/1_packing::lem::square_to_round) (with $D_0 = D_{13}$) gives the same upper bound for moving round windows. $\blacksquare$

For comparison from below, place disks of radius $3$ on a triangular lattice of spacing $a = 1 + 3\sqrt{5} > 6$, and inside each elementary equilateral triangle place three unit disks whose centers form a concentric inverted equilateral triangle of side $2$ with one vertex pointing toward each side midpoint. The distance $t$ from each unit center to the nearest side satisfies

$$
t = \frac{a - 4}{2\sqrt{3}} > 1, \qquad \frac{a^2}{4} + t^2 = 16,
$$

so each unit disk stays inside its elementary triangle and touches the two large disks on that side. Its distance to the opposite large center satisfies $\sqrt{3} a / 2 - t > 4$, the large disks are disjoint since $a > 6$, and each large disk lies inside the union of its six incident triangles because their altitude satisfies $\sqrt{3} a / 2 > 3$. Thus all disks have pairwise disjoint interiors, and each lattice cell of area $\sqrt{3} a^2 / 2$ holds one large disk and six unit disks, achieving density

$$
\frac{30\pi}{\sqrt{3}(1 + 3\sqrt{5})^2} < D_{13} < D.
$$

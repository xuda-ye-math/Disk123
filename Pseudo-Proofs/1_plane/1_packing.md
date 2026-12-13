---
namespace: 1_plane/1_packing
imports: []
---

# Packings and windows

Throughout the proof, we work in the Euclidean plane $\mathbb{R}^2$ equipped with the Euclidean norm $\|\cdot\|$ and planar Lebesgue measure $|\cdot|$. Write $[x, y] = x_1 y_2 - x_2 y_1$ for the two-dimensional determinant of vectors $x, y \in \mathbb{R}^2$. Moving windows may translate arbitrarily as their size grows, and every single-window bound below holds uniformly in window position.

---

<a id="1_plane/1_packing::def::packing"></a>`def::packing`

**Definition (Disks and separation).**
A disk is a pair $(p, r)$ with center $p \in \mathbb{R}^2$ and radius $r \in \{1, 2, 3\}$, representing the closed disk $B(p, r) = \{q \in \mathbb{R}^2 : \|q - p\| \le r\}$. A **packing** $P$ is a set of disks with pairwise disjoint interiors; some radii in $\{1, 2, 3\}$ may be omitted. Equivalently, every pair of distinct disks $(p_i, r_i), (p_j, r_j) \in P$ satisfies

$$
\|p_i - p_j\| \ge r_i + r_j.
$$

Equality is called a **contact** (or **tangency**). A **strict packing** consists of pairwise disjoint closed disks, which is equivalent to all pairwise inequalities being strict. Both equivalences follow from the triangle inequality in one direction and from testing the point dividing the segment between $p_i$ and $p_j$ in the ratio $r_i : r_j$ in the other.

---

<a id="1_plane/1_packing::def::density"></a>`def::density` << [def::packing](#1_plane/1_packing::def::packing)

**Definition (Upper density and center counts).**
For a packing $P$, write $U(P) = \bigcup_{(p, r) \in P} B(p, r)$ for the union of its disks. For any bounded measurable window $W \subset \mathbb{R}^2$ of positive area $|W|$, the **covered fraction** of $P$ in $W$ is

$$
\delta_P(W) = \frac{|W \cap U(P)|}{|W|},
$$

and for each $r \in \{1, 2, 3\}$, $N_r(P, W)$ denotes the number of disks of radius $r$ in $P$ whose centers lie in $W$. We measure asymptotic density along two families of growing windows: axis-aligned closed squares $Q(c, L) = c + [0, L]^2$ of side length $L > 0$, and closed disks $B(c, R)$ of center $c \in \mathbb{R}^2$ and radius $R > 0$. Set

$$
\overline{\delta}(P) = \limsup_{L \to \infty} \delta_P(Q(0, L)), \qquad D = \frac{7\pi}{24}.
$$

In a family of moving square or round windows, the position $c$ may depend arbitrarily on the size parameter $L$ or $R$; the corresponding **upper density** is $\limsup \delta_P(W)$ as $L \to \infty$ or $R \to \infty$, without assuming that an ordinary limit exists.

---

<a id="1_plane/1_packing::lem::finite"></a>`lem::finite` << [def::packing](#1_plane/1_packing::def::packing), [def::density](#1_plane/1_packing::def::density)

**Lemma (Bounded windows).**
Only finitely many disks of a packing $P$ intersect any bounded set $W \subset \mathbb{R}^2$. In particular, $P$ is countable, $U(P)$ is measurable, and for every bounded measurable window $W$,

$$
|W \cap U(P)| = \sum_{(p, r) \in P} |W \cap B(p, r)|,
$$

where the sum has only finitely many nonzero terms.

**Proof.**

Because every disk in $P$ has radius at most $3$, the centers of all disks meeting a bounded set $W$ lie within distance $3$ of $W$. Because distinct disks have disjoint interiors and radii at least $1$, the open unit disks centered at these centers are pairwise disjoint and contained in a bounded neighborhood of $W$ of finite area $M_W$. Any finite subfamily therefore has cardinality at most $M_W / \pi$, proving finiteness.

Exhausting $\mathbb{R}^2$ by bounded squares shows that $P$ is countable, hence $U(P)$ is a countable union of closed sets and therefore measurable. Distinct closed disks in $P$ overlap only on circle boundaries, which have planar Lebesgue measure zero (each circle is covered by annuli of arbitrarily small area). Finite additivity of Lebesgue measure therefore yields the area sum. $\blacksquare$

---

<a id="1_plane/1_packing::def::periods"></a>`def::periods` << [def::packing](#1_plane/1_packing::def::packing)

**Definition (Translation periods).**
A **period** of a packing $P$ is a translation vector $t \in \mathbb{R}^2$ preserving $P$ together with the radii of its disks. A packing $P$ is **doubly periodic** if its group of periods contains two linearly independent vectors $u, v \in \mathbb{R}^2$; the absolute determinant $|[u, v]| > 0$ of any pair of linearly independent periods is called a **period area**. A packing has **square period** $L > 0$ if it is invariant under $L\mathbb{Z}^2$. In all sums over one square period, centers are represented once per $L\mathbb{Z}^2$-orbit by their unique representative in $[0, L)^2$.

---

<a id="1_plane/1_packing::def::saturation"></a>`def::saturation` << [def::packing](#1_plane/1_packing::def::packing), [def::periods](#1_plane/1_packing::def::periods)

**Definition (Saturation).**
A packing $P$ is **saturated** if no disk of radius $1$ can be added without overlapping the interior of an existing disk; equivalently, every point $q \in \mathbb{R}^2$ satisfies $\|q - p_i\| < r_i + 1$ for at least one disk $(p_i, r_i) \in P$. For a packing of square period $L > 40$, a **completion** is a saturated packing of the same square period $L$ obtained by adjoining finitely many $L\mathbb{Z}^2$-orbits of unit disks.

---

<a id="1_plane/1_packing::lem::completion"></a>`lem::completion` << [def::packing](#1_plane/1_packing::def::packing), [def::density](#1_plane/1_packing::def::density), [def::periods](#1_plane/1_packing::def::periods), [def::saturation](#1_plane/1_packing::def::saturation)

**Lemma (Finite completion).**
Every packing $P$ of square period $L > 40$ admits a completion of the same square period. Moreover, for any $L\mathbb{Z}^2$-periodic packing with representative set $s$ in $[0, L)^2$, the covered area in the period square is

$$
|[0, L)^2 \cap U(P)| = \pi \sum_{(p, r) \in s} r^2.
$$

**Proof.**

By [finite](#1_plane/1_packing::lem::finite), the set $s$ of representatives in $[0, L)^2$ is finite. For any single orbit $(p + L\mathbb{Z}^2, r)$, intersecting all translates $B(p + t, r)$ ($t \in L\mathbb{Z}^2$) with $[0, L)^2$ and translating each piece back by $-t$ partitions $B(p, r)$ into pairwise disjoint measurable pieces, because $[0, L)^2 - L\mathbb{Z}^2$ partitions $\mathbb{R}^2$. Since distinct disks overlap only on sets of measure zero, summing over all orbits gives the stated area formula. Because each disk has area at least $\pi$, the number of orbits is bounded above by $L^2 / \pi$.

If a point $q \in \mathbb{R}^2$ violates saturation, then $\|q - p_i\| \ge r_i + 1$ for every $(p_i, r_i) \in P$. By $L\mathbb{Z}^2$-invariance of $P$, the same separation holds for every translate $q + t$ ($t \in L\mathbb{Z}^2$), and distinct translates are separated by at least $L > 2$. Hence the entire $L\mathbb{Z}^2$-orbit of the unit disk $B(q, 1)$ can be adjoined to $P$, increasing the integer number of orbits by $1$. Since the orbit count cannot exceed $L^2 / \pi$, this process terminates in finitely many steps at a saturated packing. $\blacksquare$

---

<a id="1_plane/1_packing::def::trimming"></a>`def::trimming` << [def::packing](#1_plane/1_packing::def::packing), [def::density](#1_plane/1_packing::def::density), [def::saturation](#1_plane/1_packing::def::saturation)

**Definition (Trimming a square).**
Given a packing $P$, a corner $c \in \mathbb{R}^2$, and a side length $L > 40$, **trimming** $P$ to $Q(c, L)$ consists of translating $P$ and $Q(c, L)$ by $-c$, retaining precisely those disks wholly contained in $[0, L]^2$, repeating the retained disks periodically by $L\mathbb{Z}^2$, and choosing a completion of this periodic packing. Write $b$ for the number of added $L\mathbb{Z}^2$-orbits of unit disks and $S = \sum_v r_v^2$ for the sum of squared radii per period in the resulting completed packing.

---

<a id="1_plane/1_packing::lem::trim"></a>`lem::trim` << [def::packing](#1_plane/1_packing::def::packing), [def::density](#1_plane/1_packing::def::density), [def::periods](#1_plane/1_packing::def::periods), [def::saturation](#1_plane/1_packing::def::saturation), [def::trimming](#1_plane/1_packing::def::trimming)

**Lemma (Boundary loss).**
For every packing $P$, every $c \in \mathbb{R}^2$, and every $L > 40$, trimming produces a valid saturated $L\mathbb{Z}^2$-periodic packing satisfying

$$
0 \le |Q(c, L) \cap U(P)| - \pi(S - b) \le 24L.
$$

Moreover, at most $24L / \pi$ disks of $P$ with centers in $Q(c, L)$ are discarded during trimming.

**Proof.**

Every disk retained inside $[0, L]^2$ has its open interior contained in $(0, L)^2$, so its $L\mathbb{Z}^2$-translates have pairwise disjoint interiors and form a valid $L\mathbb{Z}^2$-periodic packing. By [completion](#1_plane/1_packing::lem::completion), a finite completion exists, and the retained disks contribute total area $\pi(S - b)$ inside $Q(c, L)$.

Since every retained disk lies entirely in $Q(c, L)$, its area is part of $|Q(c, L) \cap U(P)|$, giving the lower bound $0 \le |Q(c, L) \cap U(P)| - \pi(S - b)$. Conversely, any disk of $P$ that meets $Q(c, L)$ without being wholly contained in it has diameter at most $6$, so its intersection with $Q(c, L)$ lies inside four boundary strips of length $L$ and width $6$ along the sides of $Q(c, L)$. These four strips have total area at most $24L$, which gives the upper bound by [finite](#1_plane/1_packing::lem::finite).

Finally, any discarded disk whose center lies in $Q(c, L)$ has radius at most $3$ and therefore has its center within distance $3$ of some side of $Q(c, L)$. Its open unit disk then lies inside one of four rectangles along the sides of $Q(c, L)$, each of length $L + 2$ and width $5$ (with inward normal coordinate in $[-1, 4]$). Because these open unit disks are pairwise disjoint and the four rectangles have total area $20(L + 2) \le 24L$ for $L > 40$, at most $24L / \pi$ such centers can be discarded. $\blacksquare$

---

<a id="1_plane/1_packing::lem::square_to_round"></a>`lem::square_to_round` << [def::packing](#1_plane/1_packing::def::packing), [def::density](#1_plane/1_packing::def::density)

**Lemma (Changing the shape of a window).**
Let $P$ be a packing and $D_0 \ge 0$. Suppose there exists a function $e(L) \to 0$ as $L \to \infty$ such that $\delta_P(Q(c, L)) \le D_0 + e(L)$ uniformly in $c \in \mathbb{R}^2$ for all sufficiently large $L$. Then every moving round upper density of $P$ is at most $D_0$.

If instead $|\delta_P(Q(c, L)) - D_0| \le e(L)$ uniformly in $c$ for all sufficiently large $L$, then $\delta_P(B(c, R)) \to D_0$ uniformly in $c \in \mathbb{R}^2$ as $R \to \infty$.

**Proof.**

Fix a large tile side $s > 0$ and tile $\mathbb{R}^2$ by axis-aligned closed squares of side $s$. Each tile has diagonal $\sqrt{2} s$, and tile boundaries have measure zero. For any center $c \in \mathbb{R}^2$ and radius $R > \sqrt{2} s$, every tile intersecting $B(c, R)$ is contained in $B(c, R + \sqrt{2} s)$, while the tiles wholly contained in $B(c, R)$ cover $B(c, R - \sqrt{2} s)$.

If every tile satisfies $\delta_P(Q) \le D_0 + |e(s)|$, summing covered areas over all tiles meeting $B(c, R)$ and dividing by $|B(c, R)| = \pi R^2$ gives

$$
\delta_P(B(c, R)) \le (D_0 + |e(s)|) \frac{\pi (R + \sqrt{2} s)^2}{\pi R^2} = (D_0 + |e(s)|) \left(1 + \frac{\sqrt{2} s}{R}\right)^2.
$$

Similarly, if the two-sided bound holds, put $a_- = \max(0, D_0 - |e(s)|) \ge 0$; summing over all tiles wholly contained in $B(c, R)$ yields

$$
\delta_P(B(c, R)) \ge a_- \left(1 - \frac{\sqrt{2} s}{R}\right)^2.
$$

Both inequalities are independent of $c$, and $a_- \to D_0$ as $s \to \infty$ for every $D_0 \ge 0$. Taking $R \to \infty$ first and then $s \to \infty$ (or directly setting $s = \sqrt{R}$ and letting $R \to \infty$) yields both conclusions. $\blacksquare$

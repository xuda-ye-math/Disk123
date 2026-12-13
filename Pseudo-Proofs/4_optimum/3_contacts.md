---
namespace: 4_optimum/3_contacts
imports:
  - ../1_plane/1_packing.md
  - ../2_triangles/1_excess.md
  - 2_stability.md
  - ../3_fans/1_transfer.md
  - ../1_plane/3_power.md
---

# Contacts in a periodic maximizer

In a doubly periodic packing<sup>[packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [periods](../1_plane/1_packing.md#1_plane/1_packing::def::periods)</sup>, the period lattice need not be a square grid. By averaging the local vertex defect over lattice translates inside a large square, we isolate a defect-free copy of every disk whose exact local contact geometry is inherited by the original packing. All contact statements below refer to actual disks in $\mathbb{R}^2$ (identified with $\mathbb{C}$ once bonds are introduced).

---

<a id="4_optimum/3_contacts::def::perfect"></a>`def::perfect` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [2_triangles/1_excess::def::triangle](../2_triangles/1_excess.md#2_triangles/1_excess::def::triangle)

**Definition (Local contact property).**
A positively oriented triple of pairwise tangent disks of unordered type $123$ or $233$ is called a **good corner**. A packing $P$ is **perfect** if every disk in $P$ is the first vertex of at least one good corner and every ordered pair of mutually tangent disks in $P$ forms the first two vertices of a good corner.

---

<a id="4_optimum/3_contacts::thm::exact_contacts"></a>`thm::exact_contacts` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::periods](../1_plane/1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density), [def::perfect](#4_optimum/3_contacts::def::perfect)

**Theorem (Local exactness).**
Every doubly periodic packing $P$ attaining upper density $D$ (in any family of moving square or round windows) is perfect.

**Proof.**

Let $u_1, u_2 \in \mathbb{R}^2$ be two linearly independent periods of $P$, let $\Omega = \{s u_1 + t u_2 : s, t \in [0, 1)\}$ be their half-open fundamental parallelogram, and set the periodic density $d_P = |\Omega \cap U(P)| / |\Omega|$ and padding $K_0 = 2(\|u_1\| + \|u_2\|)$.

Tiling $\mathbb{R}^2$ by lattice translates $\Omega + m u_1 + n u_2$ ($m, n \in \mathbb{Z}$), each tile has diameter at most $K_0 / 2$ and covered fraction $d_P$. For any $c \in \mathbb{R}^2$ and $L > K_0$, the tiles wholly contained in $Q(c, L)$ cover its concentric subsquare of side $L - K_0$, while the tiles intersecting $Q(c, L)$ lie inside its concentric supersquare of side $L + K_0$, giving

$$
d_P (L - K_0)^2 \le |Q(c, L) \cap U(P)| \le d_P (L + K_0)^2.
$$

Thus $\delta_P(Q(c, L)) \to d_P$ uniformly in $c$, and by [square_to_round](../1_plane/1_packing.md#1_plane/1_packing::lem::square_to_round) (with $D_0 = d_P$) also $\delta_P(B(c, R)) \to d_P$ uniformly in $c$. Since $P$ attains upper density $D$, we have $d_P = D$ and in particular $\delta_P(Q(0, L)) \to D$ as $L \to \infty$.

Fix a disk $a \in P$. For each $L > 40$, trim $Q(0, L)$, choose a completion, and select a triangulation as in [score](2_stability.md#4_optimum/2_stability::def::score). At each center $v$ per period, define $\widetilde{\zeta}_v$ to be $\zeta_v$<sup>[burden](2_stability.md#4_optimum/2_stability::def::burden)</sup> plus the number of neighbors of $v$ added during completion. Because every added disk has degree at most $25$ by [balance](../3_fans/1_transfer.md#3_fans/1_transfer::lem::balance), [criterion](2_stability.md#4_optimum/2_stability::thm::criterion) yields

$$
\sum_v \widetilde{\zeta}_v \le 3M + 6000 \Gamma + 25b = o(L^2).
$$

Each lattice tile $\Omega + m u_1 + n u_2$ contains exactly one translate of $a$. Applying the inner-square covering bound to $[13, L - 13]^2$ shows that for $L > 26 + K_0$, at least $(L - 26 - K_0)^2 / |\Omega|$ copies of $a$ have centers inside $[13, L - 13]^2$. Every such copy lies wholly inside $[10, L - 10]^2$ and therefore survives trimming. Since there are $\Theta(L^2)$ such copies, the minimum of $\widetilde{\zeta}_v$ over them tends to $0$ as $L \to \infty$.

By [finite](../1_plane/1_packing.md#1_plane/1_packing::lem::finite), all disks of $P$ whose centers lie within distance $10$ of the center of $a$ form a fixed finite set. Choose $\delta_0 \in (0, 1]$ strictly smaller than every strictly positive pairwise gap between disks in this finite set (setting $\delta_0 = 1$ if no positive gaps occur), and pick $L$ large enough that some copy $a'$ in $[13, L - 13]^2$ satisfies $\widetilde{\zeta}_{a'} < \delta_0$.

Because $\delta_0 \le 1$, the copy $a'$ has no added neighbor in the completed triangulation, every face incident to $a'$ has type $123$ or $233$, and every edge of every incident face has gap strictly below $\delta_0 / 1000 < \delta_0$. By [heights](../1_plane/3_power.md#1_plane/3_power::lem::heights), every incident edge has length strictly less than $8$, so all neighbors of $a'$ in its planar lift have centers in $[5, L - 5]^2$ and belong to the original packing $P$; by the choice of $\delta_0$, every gap on every face incident to $a'$ vanishes identically.

By [mesh](../1_plane/3_power.md#1_plane/3_power::lem::mesh), the star of $a'$ is nonempty, so $a'$ starts at least one good corner. Moreover, any disk of $P$ tangent to $a'$ has center within distance $6$ of $a'$ and therefore lies wholly inside $[4, L - 4]^2$, surviving trimming; by [contacts](../1_plane/3_power.md#1_plane/3_power::lem::contacts) this contact is a selected edge, and by [mesh](../1_plane/3_power.md#1_plane/3_power::lem::mesh) it carries a left face in the star of $a'$. Translating back to $a$ verifies both conditions of [perfect](#4_optimum/3_contacts::def::perfect) at $a$. $\blacksquare$

---

<a id="4_optimum/3_contacts::def::bond"></a>`def::bond` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [def::perfect](#4_optimum/3_contacts::def::perfect)

**Definition (Directed contacts of type $23$).**
Identify $\mathbb{R}^2$ with $\mathbb{C}$ so that rotations act by complex multiplication. A **bond** $e$ in a packing $P$ is an ordered pair of mutually tangent disks of radii $2$ and $3$ (in either order), with starting center $a(e) \in \mathbb{C}$ and displacement $x(e) \in \mathbb{C}$ (of modulus $5$). Write $J$ for bond reversal (swapping the two disks). Set the unit complex turn factors

$$
\gamma_+ = \frac{7 + 24\mathrm{i}}{25}, \qquad \gamma_- = \frac{-7 + 24\mathrm{i}}{25}.
$$

For any displacement $x$ of modulus $5$, the two candidate left-turn vectors $y_\pm = \gamma_\pm x$ satisfy $\|y_\pm\| = 5$, $[x, y_\pm] = 24$, and $x \cdot y_\pm = \pm 7$.

---

<a id="4_optimum/3_contacts::lem::tile"></a>`lem::tile` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [def::perfect](#4_optimum/3_contacts::def::perfect), [def::bond](#4_optimum/3_contacts::def::bond)

**Lemma (Completion to a rhombus).**
In a perfect packing $P$, for every bond $e$ with starting center $a$ and displacement $x$, exactly one of $y_+$ and $y_-$ is the displacement of a bond starting at $a$.

Writing $y$ for that displacement, the four centers $a$, $a + x$, $a + y$, and $a + x + y$ form a rhombus with diagonals of lengths $6$ and $8$ whose opposite vertices carry equal radii; whenever the endpoints of the short diagonal have radius $2$, its midpoint is the center of a unit disk in $P$.

**Proof.**

By [perfect](#4_optimum/3_contacts::def::perfect), $e$ extends to a good corner on its left.

1. **Third disk of radius $1$.**
   Applying [perfect](#4_optimum/3_contacts::def::perfect) to the opposite sides of both contacts with this unit disk yields two further good corners around the unit disk; each must have type $123$ and right angle $\pi / 2$ at the unit center by [cancellation](../2_triangles/1_excess.md#2_triangles/1_excess::lem::cancellation). Successive right angles place the two new centers as the reflections of $a$ and $a + x$ through the unit center. The four centers therefore form a rhombus whose diagonals have lengths $2 \cdot 3 = 6$ (joining the two radius-$2$ centers) and $2 \cdot 4 = 8$ (joining the two radius-$3$ centers), with the unit disk centered at the midpoint of the short diagonal.

2. **Third disk of radius $3$.**
   The good corner has type $233$ with sides $(5, 5, 6)$. Applying [perfect](#4_optimum/3_contacts::def::perfect) on the opposite side of the contact between the two radius-$3$ disks yields a second $233$ triangle sharing that side. Together they form a rhombus whose short diagonal of length $6$ joins the two radius-$3$ centers and whose long diagonal of length $2\sqrt{25 - 9} = 8$ joins the two radius-$2$ centers.

In either case, the second bond $y$ starting at $a$ satisfies $\|y\| = 5$, $\|x \pm y\| \in \{6, 8\}$ (distinct), and $[x, y] = 24$, hence $x \cdot y = \pm 7$ and $y \in \{y_+, y_-\}$. Finally, $\|y_+ - y_-\| = 14/5 < 4$, whereas distinct disks of radii at least $2$ have centers at distance at least $4$; thus $y$ is unique. $\blacksquare$

---

<a id="4_optimum/3_contacts::def::turn"></a>`def::turn` << [def::bond](#4_optimum/3_contacts::def::bond), [def::perfect](#4_optimum/3_contacts::def::perfect)

**Definition (Turning at the initial vertex).**
In a perfect packing $P$, define $\mathcal{R} e$ to be the unique left-turn bond starting at $a(e)$ with displacement $y$ selected by [tile](#4_optimum/3_contacts::lem::tile). Compositions of bond maps act from right to left.

---

<a id="4_optimum/3_contacts::lem::turns"></a>`lem::turns` << [def::perfect](#4_optimum/3_contacts::def::perfect), [def::bond](#4_optimum/3_contacts::def::bond), [def::turn](#4_optimum/3_contacts::def::turn)

**Lemma (Relations of turns and reversals).**
On the set of bonds of a perfect packing, $\mathcal{R}$ and $J$ are permutations satisfying

$$
\mathcal{R}^4 = J^2 = (\mathcal{R} J)^4 = 1.
$$

**Proof.**

Clearly $J^2 = 1$. To prove $\mathcal{R}^4 = 1$, suppose the first $j$ applications of $\mathcal{R}$ to a bond $e$ multiply its displacement $k$ times by $\gamma_+$ and $j - k$ times by $\gamma_-$. Then the squared distance between the endpoints of $e$ and $\mathcal{R}^j e$ is

$$
\|x(\mathcal{R}^j e) - x(e)\|^2 = 50\bigl(1 - \operatorname{Re}(\gamma_+^k \gamma_-^{j-k})\bigr).
$$

Because both endpoints carry disks of the same radius (either $2$ or $3$), this squared distance must be either $0$ or at least $16$. At $j = 4$, the balanced choice $k = 2$ gives $0$ since $\gamma_+ \gamma_- = -1$, whereas $k \in \{1, 3\}$ gives $196 / 25 \in (0, 16)$.

Choosing $\gamma_-$ four times already yields $7744 / 625 \in (0, 16)$ at $j = 3$, while choosing $\gamma_+$ four times followed by either $\gamma_+$ or $\gamma_-$ yields $224676 / 390625$ or $7744 / 625$ at $j = 5$, both in $(0, 16)$. Only $k = 2$ at $j = 4$ is possible, proving $\mathcal{R}^4 = 1$ (and in particular invertibility of $\mathcal{R}$).

For the third relation, label the four vertices of the rhombus of [tile](#4_optimum/3_contacts::lem::tile) by $p_0 = a$, $p_1 = a + x$, $p_2 = a + y$, and $p_3 = a + x + y$. Applying $J\mathcal{R}$ successively to $p_0 \to p_1$ produces the four-cycle

$$
p_0 \to p_1 \;\longmapsto\; p_2 \to p_0 \;\longmapsto\; p_3 \to p_2 \;\longmapsto\; p_1 \to p_3 \;\longmapsto\; p_0 \to p_1,
$$

because at each corner the indicated rhombus side has determinant $+24$ with the preceding bond and therefore coincides with the unique left turn $\mathcal{R}$. Thus $(J\mathcal{R})^4 = 1$, and conjugating by $J$ gives $(\mathcal{R} J)^4 = 1$. $\blacksquare$

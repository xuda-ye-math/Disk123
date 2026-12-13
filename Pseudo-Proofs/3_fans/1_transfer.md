---
namespace: 3_fans/1_transfer
imports:
  - ../1_plane/3_power.md
  - ../2_triangles/1_excess.md
  - ../2_triangles/3_short.md
  - ../1_plane/1_packing.md
  - ../2_triangles/4_side_bound.md
  - ../2_triangles/5_angles.md
---

# Vertex balances

Throughout this module, we work with the selected power-diagram triangulation<sup>[diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram)</sup> and its abstract counterpart. A **fan** records the cyclic neighborhood of faces around a vertex; we also consider abstract fans with arbitrary cyclic words over $\{1, 2, 3\}$. Radii label positions around a vertex, so equal letters need not represent the same geometric disk.

---

<a id="3_fans/1_transfer::def::shares"></a>`def::shares` << [2_triangles/1_excess::def::triangle](../2_triangles/1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::excess](../2_triangles/1_excess.md#2_triangles/1_excess::def::excess)

**Definition (Corner shares and transfers).**
Let $\chi = E_0(123) = \frac{5}{2}\arctan(4/3) - \frac{3\pi}{4}$ as in [cancellation](../2_triangles/1_excess.md#2_triangles/1_excess::lem::cancellation). Define rational numbers $V_i^*(j, k)$ (symmetric in the unordered pair $jk$) by dividing the entries of the following table by $10^5$:

| $i$ | $11$ | $12$ | $13$ | $22$ | $23$ | $33$ |
| :-- | --: | --: | --: | --: | --: | --: |
| $1$ | 538 | $-1232$ | $-1852$ | $-1530$ | $-4971$ | $-8942$ |
| $2$ | 2589 | 949 | 4256 | 2166 | 298 | $-5222$ |
| $3$ | $-653$ | 715 | 475 | 5114 | 2611 | 4627 |

Define the **corner share** $V_i(j, k)$ by setting

$$
V_2(1, 3) = V_2^*(1, 3) + \chi, \qquad V_2(3, 3) = V_2^*(3, 3) - 2\chi,
$$

and $V_i(j, k) = V_i^*(j, k)$ for all remaining pairs.

Along an edge $e = ij$ with opposite radii $k$ and $l$ in the two incident faces, let $a, b, c, d$ denote the radii opposite the four bounding sides $ik, il, jk, jl$, respectively. We assign a rational **edge transfer**

$$
W = W(i, j, k, l, a, b, c, d),
$$

credited positively to endpoint $i$ and negatively ($-W$) to endpoint $j$. In `certificate/data/fees.txt`, the first three rows reproduce the table of $10^5 V_i^*(j, k)$, and the remaining $3^8 = 6561$ integers list $10^5 W(i, j, k, l, a, b, c, d)$ in lexicographic order of $(i, j, k, l, a, b, c, d)$ (with $d$ varying fastest through $1, 2, 3$).

---

<a id="3_fans/1_transfer::lem::allocation"></a>`lem::allocation` << [2_triangles/1_excess::def::excess](../2_triangles/1_excess.md#2_triangles/1_excess::def::excess), [def::shares](#3_fans/1_transfer::def::shares)

**Lemma (Total shares).**
For every triangle $T$ of corner radii $i, j, k \in \{1, 2, 3\}$,

$$
V_i(j, k) + V_j(k, i) + V_k(i, j) \le E_0(ijk) - \varepsilon I(T).
$$

Furthermore, for every $8$-tuple $(i, j, k, l, a, b, c, d) \in \{1, 2, 3\}^8$, the transfer function satisfies the symmetries

$$
W(i, j, k, l, a, b, c, d) = W(i, j, l, k, b, a, d, c) = -W(j, i, k, l, c, d, a, b).
$$

**Proof.**

For type $123$, the rational numerators $10^5 V^*$ sum to $-4971 + 4256 + 715 = 0$, leaving exactly $\chi = E_0(123)$ by [cancellation](../2_triangles/1_excess.md#2_triangles/1_excess::lem::cancellation). For type $233$, the rational numerators sum to $-5222 + 2 \cdot 2611 = 0$, leaving exactly $-2\chi = E_0(233)$. On each of the $8$ exceptional types, all three corner shares are rational; subtracting their sum from the certified lower enclosure on $E_0(ijk)$ produced at $m = 0$ by the procedure of [knots](../2_triangles/3_short.md#2_triangles/3_short::lem::knots) yields a minimum margin of

$$
\frac{73719311}{600000000000} > \frac{1}{10000} = \varepsilon.
$$

For the transfer symmetries, each tuple $(s_1, \dots, s_8) \in \{1, 2, 3\}^8$ sits at zero-based index $\sum_{r=1}^{8} (s_r - 1) 3^{8 - r}$ in the transfer array (after skipping the $18$ corner-share entries at the start of `certificate/data/fees.txt`). Iterating over all $6561$ indices in `local.py` verifies both identities exactly. $\blacksquare$

---

<a id="3_fans/1_transfer::def::fan"></a>`def::fan` << [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [2_triangles/1_excess::def::triangle](../2_triangles/1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::floors](../2_triangles/1_excess.md#2_triangles/1_excess::def::floors), [def::shares](#3_fans/1_transfer::def::shares)

**Definition (Cyclic data).**
A **fan** at a vertex $v$ of **degree** $\ell \ge 3$ is a triple $(i, w, u)$ consisting of a central radius $i \in \{1, 2, 3\}$ and two cyclic words $w = (w_0, \dots, w_{\ell-1})$ and $u = (u_0, \dots, u_{\ell-1})$ over $\{1, 2, 3\}$, with indices taken modulo $\ell$.

In a geometric fan of the triangulation, $w_z$ is the radius of the $z$th neighbor of $v$ in cyclic order and $u_z$ is the radius across the outer edge joining neighbors $z$ and $z + 1$. Define the radial edge transfer $W_z$, the **vertex balance** $\Psi_v$, the **tight angle defect** $\Delta_v$, and the **shortfall** $L_v$ by

$$
\begin{aligned}
W_z &= W(i, w_z, w_{z-1}, w_{z+1}, w_{z-2}, w_{z+2}, u_{z-1}, u_z), \\
\Psi_v &= \sum_{z=0}^{\ell-1} \bigl(V_i(w_z, w_{z+1}) + W_z\bigr), \\
\Delta_v &= 2\pi - \sum_{z=0}^{\ell-1} \theta_i^0(w_z, w_{z+1}), \qquad L_v = [-\Psi_v]_+ = \max(0, -\Psi_v).
\end{aligned}
$$

An abstract fan is **admissible** if $\sum_{z=0}^{\ell-1} c_i(w_z, w_{z+1}) \le 2\pi$; no additional constraints are placed on the outer word $u$.

---

<a id="3_fans/1_transfer::lem::balance"></a>`lem::balance` << [1_plane/1_packing::def::periods](../1_plane/1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::saturation](../1_plane/1_packing.md#1_plane/1_packing::def::saturation), [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [2_triangles/1_excess::def::excess](../2_triangles/1_excess.md#2_triangles/1_excess::def::excess), [def::shares](#3_fans/1_transfer::def::shares), [def::fan](#3_fans/1_transfer::def::fan)

**Lemma (Balances on a diagram).**
Every geometric fan in the selected triangulation of a saturated $L\mathbb{Z}^2$-periodic packing ($L > 40$) is admissible and has degree $\ell \le 25$. Both $\Psi_v$ and $\Delta_v$ are invariant under reversing the cyclic orientation of the fan. Summing once per $L\mathbb{Z}^2$-orbit over all faces $T$ and all vertices $v$, with $M = \sum_T I(T)$, we have

$$
\sum_T E_0(T) \ge \varepsilon M + \sum_v \Psi_v.
$$

**Proof.**

By [mesh](../1_plane/3_power.md#1_plane/3_power::lem::mesh), the actual face angles around $v$ sum to $2\pi$ and $\ell \ge 3$. By [support](../2_triangles/1_excess.md#2_triangles/1_excess::lem::support) and [angle_floor](../2_triangles/4_side_bound.md#2_triangles/4_side_bound::lem::angle_floor), each face angle satisfies $\theta_z \ge c_i(w_z, w_{z+1})$, so every geometric fan is admissible. Since every entry in [floors](../2_triangles/1_excess.md#2_triangles/1_excess::def::floors) is at least $1/4$, admissibility forces $\ell \le \lfloor 8\pi \rfloor = 25$.

Reversing the cyclic orientation exchanges the two sides of each radial edge, which preserves every $W_z$ by the first symmetry in [allocation](#3_fans/1_transfer::lem::allocation) and therefore leaves both $\Psi_v$ and $\Delta_v$ unchanged. By the second symmetry in [allocation](#3_fans/1_transfer::lem::allocation), the two opposite transfers along every unoriented edge cancel when summed over all vertices per period. Every triangle corner contributes its share $V_i(j, k)$ once, so summing the face inequality of [allocation](#3_fans/1_transfer::lem::allocation) over all faces per period gives the stated bound. $\blacksquare$

---

<a id="3_fans/1_transfer::rem::unit_center"></a>`rem::unit_center` << [def::shares](#3_fans/1_transfer::def::shares), [def::fan](#3_fans/1_transfer::def::fan)

**Remark (One tight fan).**
At a unit center ($i = 1$), the fan $w = 2323$, $u = 3333$ occurring in the rectangular packing has four tight right angles ($\Delta_v = 0$). In units of $10^{-5}$, its four corner shares are each $-4971$, and its four radial transfers are $3442$ twice and $6500$ twice, so $\Psi_v = 0$ as well.

By contrast, rearranging the same neighbors to $w = 2233$ with $u = 3333$ gives a negative balance $\Psi_v = -2078 / 10^5$, while its tight angle sum $\arccos(1/9) + \pi + \arccos(-1/8)$ strictly exceeds $2\pi$ ($\Delta_v < 0$), forcing positive edge gaps on incident edges to shrink the angles.

---

<a id="3_fans/1_transfer::def::payment"></a>`def::payment` << [def::fan](#3_fans/1_transfer::def::fan), [2_triangles/5_angles::def::responses](../2_triangles/5_angles.md#2_triangles/5_angles::def::responses)

**Definition (Payments for one edge).**
Consider an edge $e = ij$ with opposite vertices $k, l$ and trial gap $h \in [0, 2]$. For any vertex $v$, define its single-edge angular response bound $g_{v, e}(h) \ge 0$ according to its role relative to $e$ and the sign of its tight angle defect $\Delta_v$:

| Role of $v$ | $\Delta_v < 0$ | $\Delta_v > 0$ |
| :-- | :-- | :-- |
| Endpoint $i$ | $\rho^-_{ij;k}(h) + \rho^-_{ij;l}(h)$ | $\rho^+_{ij;k}(h) + \rho^+_{ij;l}(h)$ |
| Opposite vertex $k$ | $0$ | $\vartheta_{ij;k}(h)$ |

For endpoint $j$, interchange $i$ and $j$; for opposite vertex $l$, interchange $k$ and $l$; set $g_{v, e}(h) = 0$ whenever $\Delta_v = 0$ or $v \notin \{i, j, k, l\}$. Define the nonnegative **edge payment** of vertex $v$ on edge $e$ by

$$
\psi_{v, e}(h) =
\begin{cases}
\min\bigl(L_v,\; L_v g_{v, e}(h) / |\Delta_v|\bigr), & \Delta_v \ne 0, \\
0, & \Delta_v = 0.
\end{cases}
$$

The same formula applies to an abstract fan once a neighbor is marked for the endpoint role or a consecutive pair of neighbors is marked for the opposite role.

---

<a id="3_fans/1_transfer::lem::demand"></a>`lem::demand` << [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [1_plane/3_power::def::gaps](../1_plane/3_power.md#1_plane/3_power::def::gaps), [def::fan](#3_fans/1_transfer::def::fan), [def::payment](#3_fans/1_transfer::def::payment)

**Lemma (A nonzero defect).**
In every geometric fan with $\Delta_v \ne 0$, summing over the radial and opposite edges of one planar lift of the fan (counting each edge once) gives

$$
\sum_e g_{v, e}(h_e) \ge |\Delta_v|, \qquad \Psi_v + \sum_e \psi_{v, e}(h_e) \ge 0.
$$

**Proof.**

Because the actual interior angles around $v$ sum to $2\pi$ by [mesh](../1_plane/3_power.md#1_plane/3_power::lem::mesh), the net angle change $\sum_{z=0}^{\ell-1} (\theta_z - \theta_z^0)$ equals $\Delta_v$. Every incident face is supported by [support](../2_triangles/1_excess.md#2_triangles/1_excess::lem::support). If $\Delta_v > 0$, summing the angle-increase bound of [angle_change](../2_triangles/5_angles.md#2_triangles/5_angles::lem::angle_change) over all incident faces counts each radial edge twice (once from each incident face) and each opposite edge once; if $\Delta_v < 0$, summing the angle-decrease bound involves only the radial edges. In both cases this yields $\sum_e g_{v, e}(h_e) \ge |\Delta_v|$.

Dividing by $|\Delta_v|$ shows that the nonnegative ratios $g_{v, e}(h_e) / |\Delta_v|$ sum to at least $1$. Truncating each ratio at $1$ preserves the sum being at least $1$, since either no term is truncated or a single truncated term already equals $1$. Multiplying by $L_v = [-\Psi_v]_+$ gives $\sum_e \psi_{v, e}(h_e) \ge L_v \ge -\Psi_v$, proving the second inequality. $\blacksquare$

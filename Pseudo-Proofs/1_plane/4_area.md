---
namespace: 1_plane/4_area
imports:
  - 1_packing.md
  - 3_power.md
---

# Area on the period quotient

Retain a saturated packing $P$ of square period $L > 40$ and its selected power-diagram triangulation<sup>[periods](1_packing.md#1_plane/1_packing::def::periods), [saturation](1_packing.md#1_plane/1_packing::def::saturation), [diagram](3_power.md#1_plane/3_power::def::diagram)</sup>. Sums over darts, edges, or faces run over one representative per $L\mathbb{Z}^2$-orbit. For a dart $\vec{e}$, write $T_{\vec{e}}$ for the selected face to its left, $A(T_{\vec{e}})$ for the Euclidean area of $T_{\vec{e}}$, and $v_{\vec{e}}$ for the geometric displacement vector of a planar lift of $\vec{e}$.

---

<a id="1_plane/4_area::lem::disjoint"></a>`lem::disjoint` << [1_plane/3_power::def::diagram](3_power.md#1_plane/3_power::def::diagram), [1_plane/3_power::def::power](3_power.md#1_plane/3_power::def::power)

**Lemma (Disjoint face interiors).**
Distinct selected triangles in $\mathbb{R}^2$ have disjoint interiors, including distinct $L\mathbb{Z}^2$-translates of the same face orbit.

**Proof.**

Let $q$ be the auxiliary tie point of a selected triangle $T$ and $\lambda_T$ the common auxiliary power at $q$. Define the affine function

$$
\ell_T(x) = 2 q \cdot x - \|q\|^2 + \lambda_T.
$$

By [power](3_power.md#1_plane/3_power::def::power) and [perturb](3_power.md#1_plane/3_power::lem::perturb), we have $\ell_T(p_i) \le \|p_i\|^2 - \widetilde{w}_i$ for every lifted center $p_i$, with equality if and only if $p_i$ is one of the three vertices of $T$. For any distinct selected triangle $T'$, it follows that $\ell_{T'} \le \ell_T$ at all three vertices of $T$, with strict inequality at some vertex. Because every interior point $x$ of $T$ is a strictly positive barycentric combination of its three vertices, affinity forces $\ell_{T'}(x) < \ell_T(x)$ throughout the interior of $T$. Reversing the roles of $T$ and $T'$ shows that their open interiors cannot intersect. $\blacksquare$

---

<a id="1_plane/4_area::lem::area_ceiling"></a>`lem::area_ceiling` << [1_plane/1_packing::def::periods](1_packing.md#1_plane/1_packing::def::periods), [1_plane/3_power::def::diagram](3_power.md#1_plane/3_power::def::diagram)

**Lemma (Area from above).**
Summing over all darts $\vec{e}$ modulo $L\mathbb{Z}^2$,

$$
0 < \sum_{\vec{e}} A(T_{\vec{e}}) \le 3L^2.
$$

**Proof.**

A saturated packing cannot be empty, so by [mesh](3_power.md#1_plane/3_power::lem::mesh) there is at least one dart and every face has strictly positive area, yielding positivity on the left.

Each planar triangle occurs as $T_{\vec{e}}$ for exactly three darts (the $3$-cycle of $\phi$). By [disjoint](#1_plane/4_area::lem::disjoint), the sum of the indicator functions of the open interiors of $T_{\vec{e}}$ over all dart representatives and all their $L\mathbb{Z}^2$-translates is at most $3$ everywhere in $\mathbb{R}^2$. Integrating over $[0, L)^2$ and noting that the $L\mathbb{Z}^2$-translates of each open triangle partition its area across $[0, L)^2$ (with triangle boundaries having measure zero) yields the upper bound $3L^2$. $\blacksquare$

---

<a id="1_plane/4_area::def::crossings"></a>`def::crossings` << [1_plane/1_packing::def::periods](1_packing.md#1_plane/1_packing::def::periods), [1_plane/3_power::def::diagram](3_power.md#1_plane/3_power::def::diagram)

**Definition (Period crossings).**
For each dart $\vec{e}$ modulo $L\mathbb{Z}^2$, let $p_{\vec{e}} \in [0, L)^2$ be the representative of its initial center. Define its integer **crossing vector** $u_{\vec{e}} \in \mathbb{Z}^2$ by

$$
v_{\vec{e}} = p_{\phi(\vec{e})} - p_{\vec{e}} + L u_{\vec{e}}.
$$

Dart reversal negates the crossing vector ($u_{J\vec{e}} = -u_{\vec{e}}$), and the three crossing vectors around any face sum to zero because every lifted triangle closes.

---

<a id="1_plane/4_area::lem::winding"></a>`lem::winding` << [1_plane/3_power::def::diagram](3_power.md#1_plane/3_power::def::diagram), [def::crossings](#1_plane/4_area::def::crossings)

**Lemma (Cancellation of boundary contributions).**
The integer $N_* = \sum_{\vec{e}} [u_{\vec{e}}, u_{\phi(\vec{e})}]$ is divisible by $6$ and satisfies

$$
2 \sum_{\vec{e}} A(T_{\vec{e}}) = L^2 N_*.
$$

**Proof.**

Define on darts modulo $L\mathbb{Z}^2$ the antisymmetric quantity

$$
g_{\vec{e}} = [p_{\vec{e}} + p_{\phi(\vec{e})}, v_{\vec{e}}] - [p_{\vec{e}}, p_{\phi(\vec{e})}].
$$

For a single face $T_{\vec{e}}$, label its three cyclic vertices by $j = 0, 1, 2$ modulo $3$, with representatives $p_j$, crossing vectors $u_j$, and differences $s_j = p_{j+1} - p_j$. Expanding $v_j = s_j + L u_j$ gives $g_j = [p_j, p_{j+1}] + L[p_j + p_{j+1}, u_j]$. Using $u_2 = -u_0 - u_1$ and $s_0 + s_1 + s_2 = 0$, the sums of the constant and linear terms in $L$ simplify to

$$
\begin{aligned}
\sum_{j=0}^{2} [p_j, p_{j+1}] &= [s_0, s_1], \\
\sum_{j=0}^{2} [p_j + p_{j+1}, u_j] &= [p_1 - p_2, u_0] + [p_1 - p_0, u_1] = [u_0, s_1] + [s_0, u_1].
\end{aligned}
$$

Expanding $2 A(T_{\vec{e}}) = [v_{\vec{e}}, v_{\phi(\vec{e})}] = [s_0 + L u_0, s_1 + L u_1]$ therefore yields

<a id="1_plane/4_area::eq::triangle_area"></a>`eq::triangle_area`
$$
2 A(T_{\vec{e}}) = L^2 [u_{\vec{e}}, u_{\phi(\vec{e})}] + g_{\vec{e}} + g_{\phi(\vec{e})} + g_{\phi^2(\vec{e})}.
$$

Because $g_{J\vec{e}} = -g_{\vec{e}}$ and $\phi$ permutes the darts<sup>[mesh](3_power.md#1_plane/3_power::lem::mesh)</sup>, summing [triangle_area](#1_plane/4_area::eq::triangle_area) over all darts modulo $L\mathbb{Z}^2$ cancels the $g$-terms completely and gives $2 \sum_{\vec{e}} A(T_{\vec{e}}) = L^2 N_*$.

Around each $3$-cycle of $\phi$, the three crossing vectors sum to zero, so the three determinants $[u_{\vec{e}}, u_{\phi(\vec{e})}]$ coincide; thus $3$ divides $N_*$. For parity, set $\psi_*(x) = x_1 x_2$ on $\mathbb{Z}^2$. Whenever $x + y + z = 0$, direct expansion gives

$$
[x, y] = 2 x_1 y_2 + \psi_*(x) + \psi_*(y) - \psi_*(z).
$$

Applying this identity to $(u_{\vec{e}}, u_{\phi(\vec{e})}, u_{\phi^2(\vec{e})})$ and summing over all darts modulo $2$ yields $N_* \equiv \sum_{\vec{e}} \psi_*(u_{\vec{e}}) \pmod{2}$. Since $J$ pairs the darts without fixed points and $\psi_*(-u) = \psi_*(u)$, the sum is even. Hence $6$ divides $N_*$. $\blacksquare$

---

<a id="1_plane/4_area::thm::exact_area"></a>`thm::exact_area` << [1_plane/1_packing::def::periods](1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::saturation](1_packing.md#1_plane/1_packing::def::saturation), [1_plane/3_power::def::diagram](3_power.md#1_plane/3_power::def::diagram)

**Theorem (Total area).**
Counting the selected faces once per $L\mathbb{Z}^2$-period, their Euclidean areas satisfy

$$
\sum_T A(T) = L^2,
$$

and the closed selected triangles form a triangulation of $\mathbb{R}^2$ (covering the plane with pairwise disjoint interiors and containing no additional disk centers on their edges). If there are $n$ disk centers per period, then there are $2n$ faces and $3n$ unoriented edges per period.

**Proof.**

By [area_ceiling](#1_plane/4_area::lem::area_ceiling) and [winding](#1_plane/4_area::lem::winding), the integer $N_*$ satisfies $0 < N_* \le 6$ and $6 \mid N_*$, which forces $N_* = 6$. Hence $\sum_{\vec{e}} A(T_{\vec{e}}) = 3L^2$. Because each face is counted by three darts, dividing by $3$ gives $\sum_T A(T) = L^2$.

To see that the selected triangles triangulate $\mathbb{R}^2$, observe that every selected edge has length strictly less than $10$<sup>[cells](3_power.md#1_plane/3_power::lem::cells)</sup>. Combined with local finiteness of centers<sup>[finite](1_packing.md#1_plane/1_packing::lem::finite)</sup>, this implies that the family of closed selected triangles is locally finite, so their union is closed in $\mathbb{R}^2$. Any uncovered point would therefore admit an open disk disjoint from all triangles; together with [disjoint](#1_plane/4_area::lem::disjoint), this would force $\sum_T A(T) < L^2$, a contradiction.

Moreover, no non-vertex center $p_m$ can lie on an edge $p_i p_j$ of a selected triangle $T$. Writing $p_m = (1 - t) p_i + t p_j$ with $t \in (0, 1)$, the affine function $\ell_T$ from [disjoint](#1_plane/4_area::lem::disjoint) satisfies $\ell_T(p_m) < \|p_m\|^2 - \widetilde{w}_m$ and equals $\|p\|^2 - \widetilde{w}$ at $p_i$ and $p_j$, which implies

$$
(1 - t)(\|p_i\|^2 - \widetilde{w}_i) + t(\|p_j\|^2 - \widetilde{w}_j) < \|p_m\|^2 - \widetilde{w}_m.
$$

On the other hand, evaluating the constant collinear combination of [perturb](3_power.md#1_plane/3_power::lem::perturb) at $q = p_m$ yields

$$
(\|p_m\|^2 - \widetilde{w}_m) - (1 - t)(\|p_i\|^2 - \widetilde{w}_i) - t(\|p_j\|^2 - \widetilde{w}_j)
= \widetilde{\varphi}_m(p_m) - (1 - t)\widetilde{\varphi}_i(p_m) - t\widetilde{\varphi}_j(p_m) < 0,
$$

a contradiction.

For the face and edge counts, summing all interior angles of all faces per period yields $\pi$ times the number of faces on the one hand, and $2\pi n$ on the other hand by [mesh](3_power.md#1_plane/3_power::lem::mesh). Thus there are $2n$ faces per period. Since each face has $3$ darts and each unoriented edge has $2$ darts, there are $3n$ unoriented edges per period. $\blacksquare$

---
namespace: 1_plane/3_power
imports:
  - 1_packing.md
---

# The power diagram

Throughout this module, fix a saturated packing $P$ of square period $L > 40$<sup>[packing](1_packing.md#1_plane/1_packing::def::packing), [periods](1_packing.md#1_plane/1_packing::def::periods), [saturation](1_packing.md#1_plane/1_packing::def::saturation)</sup>. All geometric constructions take place in the full Euclidean plane $\mathbb{R}^2$ using all $L\mathbb{Z}^2$-translates of every disk, while sums per period count centers, edges, and faces once per $L\mathbb{Z}^2$-orbit. Local finiteness follows from [finite](1_packing.md#1_plane/1_packing::lem::finite).

---

<a id="1_plane/3_power::def::power"></a>`def::power` << [1_plane/1_packing::def::packing](1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::periods](1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::saturation](1_packing.md#1_plane/1_packing::def::saturation)

**Definition (Power cells and ties).**
Attach to each disk center $p_i$ of radius $r_i$ the **base weight** $w_i = (r_i + 1)^2$. Its **power function** $\varphi_i$ and **power cell** $\mathcal{V}_i$ are

$$
\varphi_i(q) = \|q - p_i\|^2 - w_i, \qquad
\mathcal{V}_i = \bigl\{q \in \mathbb{R}^2 : \varphi_i(q) \le \varphi_j(q) \text{ for all } j\bigr\}.
$$

A set of centers **ties** at $q$ if their power functions simultaneously attain the common minimum $\min_j \varphi_j(q)$. To break quadruple ties, we also consider **perturbed weights** $\widetilde{w}_i = w_i + \xi_i$ with $0 < \xi_i < 1$ constant along each $L\mathbb{Z}^2$-orbit, and write $\widetilde{\varphi}_i$ and $\widetilde{\mathcal{V}}_i$ for the resulting auxiliary power functions and cells. Any three noncollinear centers have a unique **equal-power point** where their three power functions agree, whether or not that common value is minimal.

---

<a id="1_plane/3_power::lem::cells"></a>`lem::cells` << [1_plane/1_packing::def::packing](1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::saturation](1_packing.md#1_plane/1_packing::def::saturation), [def::power](#1_plane/3_power::def::power)

**Lemma (Bounded polygons).**
Every power cell $\mathcal{V}_i$ and every auxiliary cell $\widetilde{\mathcal{V}}_i$ is a bounded convex polygon containing $p_i$ in its interior. Moreover, $\mathcal{V}_i$ lies in the open disk of radius $r_i + 1$ about $p_i$, and $\widetilde{\mathcal{V}}_i$ lies in the open disk of radius $5$ about $p_i$.

**Proof.**

By [finite](1_packing.md#1_plane/1_packing::lem::finite) and boundedness of the weights, only finitely many centers can have bounded power at a given point $q \in \mathbb{R}^2$, so the minimum $\min_j \varphi_j(q)$ is always attained. Saturation makes this minimum strictly negative, so every $q \in \mathcal{V}_i$ satisfies $\|q - p_i\|^2 < w_i = (r_i + 1)^2$. The same reasoning gives $\|q - p_i\|^2 < w_i + \xi_i < 17 < 25$ for every $q \in \widetilde{\mathcal{V}}_i$, establishing both containment bounds.

Fix $i$ and set $u = q - p_i$ and $d_j = p_j - p_i$. The defining inequality $\widetilde{\varphi}_i(q) \le \widetilde{\varphi}_j(q)$ rearranges to the linear half-plane constraint $2 u \cdot d_j \le a_{ij}$, where separation $\|d_j\| \ge r_i + r_j$ and $|\xi_i - \xi_j| < 1$ yield, for every $j \ne i$,

$$
a_{ij} = \|d_j\|^2 + \widetilde{w}_i - \widetilde{w}_j > 2 r_i^2 + 2 r_i + 2(r_i - 1) r_j - 1 \ge 2 r_i^2 + 1.
$$

The same strict lower bound holds for the unperturbed weights. Every point on the circle $\|u\| = 5$ violates some constraint $2 u \cdot d_j \le a_{ij}$ strictly. By compactness of the circle, finitely many open half-planes $2 u \cdot d_j > a_{ij}$ cover it, and convexity then forces the intersection of the corresponding closed half-planes to lie inside the open disk $\|u\| < 5$.

Adjoin the finitely many constraints coming from all centers $p_j$ with $\|d_j\| < 10$; this gives a bounded convex polygon inside $\|u\| < 5$. For any point $q$ with $\|q - p_i\| < 5$, saturation provides a center within distance $5$ of $q$ (hence within distance $10$ of $p_i$) with negative auxiliary power at $q$, whereas every center with $\|d_j\| \ge 10$ lies at distance greater than $5$ from $q$ and therefore has positive auxiliary power at $q$.

Thus the finite intersection coincides with $\widetilde{\mathcal{V}}_i$. Since $a_{ij} > 0$ for all $j \ne i$, the origin $u = 0$ lies strictly inside every defining half-plane, so $p_i$ lies in the interior of $\widetilde{\mathcal{V}}_i$. The proof for $\mathcal{V}_i$ is identical. $\blacksquare$

---

<a id="1_plane/3_power::lem::perturb"></a>`lem::perturb` << [1_plane/1_packing::def::periods](1_packing.md#1_plane/1_packing::def::periods), [def::power](#1_plane/3_power::def::power)

**Lemma (Choice of auxiliary weights).**
There exist $L\mathbb{Z}^2$-periodic increments $\xi_i \in (0, 1)$ such that at most three auxiliary cells $\widetilde{\mathcal{V}}_i$ meet at any point of $\mathbb{R}^2$, and every triple of centers that ties for the auxiliary weights also ties for the original weights (possibly at a different point).

**Proof.**

Begin with the uniform choice $\xi_i = 1/2$ for all orbits, which shifts all power functions by the same constant and therefore leaves the tie structure identical to that of the original weights. By [cells](#1_plane/3_power::lem::cells), any centers participating in an auxiliary tie lie at pairwise distance strictly less than $10$. Because $L > 40$, distinct centers in any tuple of diameter less than $10$ belong to distinct $L\mathbb{Z}^2$-orbits, and by local finiteness only finitely many triples and quadruples of diameter less than $10$ occur up to $L\mathbb{Z}^2$-translation.

First, three collinear centers can never tie for either the original or the auxiliary weights. Indeed, if $p_k = (1 - t) p_i + t p_j$ with $t \in (0, 1)$, then the quadratic terms cancel in the combination

$$
\widetilde{\varphi}_k(q) - (1 - t)\widetilde{\varphi}_i(q) - t\widetilde{\varphi}_j(q),
$$

leaving an expression independent of $q$. A common tie would force this constant to vanish, contradicting the strict inequality $\widetilde{\varphi}_k(p_k) < \min\bigl(\widetilde{\varphi}_i(p_k), \widetilde{\varphi}_j(p_k)\bigr)$ from [cells](#1_plane/3_power::lem::cells).

Restrict now to the finitely many $L\mathbb{Z}^2$-orbits of noncollinear triples $(p_i, p_j, p_k)$ of pairwise distance strictly less than $10$. Subtracting one power equation from the other two gives two linear equations with independent normals, so the unique equal-power point depends affinely on $(\xi_i, \xi_j, \xi_k)$.

If such a triple fails to tie at $\xi \equiv 1/2$, then some disk $(p_m, r_m) \in P$ has center $p_m$ satisfying $\widetilde{\varphi}_m(q) < \widetilde{\varphi}_i(q)$ at its equal-power point $q$. Because $q$ depends affinely on $(\xi_i, \xi_j, \xi_k)$ and the quadratic term $\|q\|^2$ cancels in $\widetilde{\varphi}_m(q) - \widetilde{\varphi}_i(q)$, this power difference depends affinely (hence continuously) on $\xi$, so the strict inequality persists on an open neighborhood of $\xi \equiv 1/2$.

Intersecting these finitely many open neighborhoods yields an open set $U \subset (0, 1)^n$ (where $n$ is the number of $L\mathbb{Z}^2$-orbits of centers) on which no triple of diameter less than $10$ that failed to tie originally can acquire an auxiliary tie.

Finally, for every surviving noncollinear triple $(p_i, p_j, p_k)$ of diameter less than $10$ and every fourth center $p_m$ at distance less than $10$ from $p_i, p_j, p_k$ (necessarily in a fourth distinct $L\mathbb{Z}^2$-orbit since $L > 40$), equating $\widetilde{\varphi}_m$ with the common auxiliary power at the equal-power point of $(p_i, p_j, p_k)$ cuts out a proper affine hyperplane in the orbit-increment space, because $\xi_m$ varies independently of $(\xi_i, \xi_j, \xi_k)$.

Choosing $(\xi_i)$ in $U$ outside these finitely many proper hyperplanes eliminates all quadruple ties while ensuring that every auxiliary triple tie also ties for the original weights. $\blacksquare$

---

<a id="1_plane/3_power::def::diagram"></a>`def::diagram` << [def::power](#1_plane/3_power::def::power)

**Definition (Selected edges and faces).**
Fix periodic increments $\xi_i \in (0, 1)$ satisfying [perturb](#1_plane/3_power::lem::perturb). Two distinct centers $p_i, p_j$ ($i \ne j$) are **neighbors**, joined by a **selected edge**, whenever $\widetilde{\mathcal{V}}_i \cap \widetilde{\mathcal{V}}_j \ne \emptyset$. Three distinct centers forming an auxiliary three-way tie define a **selected face** $T$, and we write $\omega_T$ for their tie point under the original unperturbed weights $w_i$.

An oriented edge is called a **dart** $\vec{e}$, and we write $J$ for dart reversal. Whenever the rays from every center to its neighbors have distinct directions, write $\nu$ for counterclockwise succession around the initial vertex of a dart and set $\phi = \nu^{-1} J$.

---

<a id="1_plane/3_power::lem::mesh"></a>`lem::mesh` << [1_plane/1_packing::def::periods](1_packing.md#1_plane/1_packing::def::periods), [def::diagram](#1_plane/3_power::def::diagram)

**Lemma (Cyclic order and face walks).**
Around every center $p_i$, the rays to its neighbors have distinct directions (so $\nu$ and $\phi$ are well-defined), and $p_i$ has degree at least $3$. Every dart $\vec{e}$ has a unique face on its left, whose third vertex is the tip of $\nu(\vec{e})$, and the next dart along the positively oriented boundary of that left face is $\phi(\vec{e}) = \nu^{-1} J(\vec{e})$. In particular, $\phi^3$ is the identity, the face angles around every vertex sum to $2\pi$, and $J, \nu, \phi$ induce permutations of the finite quotient modulo $L\mathbb{Z}^2$ preserving local cyclic orders and face incidences.

**Proof.**

Every ray emitted from $p_i$ hits the boundary of the bounded polygon $\widetilde{\mathcal{V}}_i$<sup>[cells](#1_plane/3_power::lem::cells)</sup>, so $p_i$ has at least one neighbor. Fix a dart $\vec{e}$ from $p_i$ to $p_j$, choose $q = p_i + u \in \widetilde{\mathcal{V}}_i \cap \widetilde{\mathcal{V}}_j$, and move along the equal-power line in the counterclockwise normal direction $v = (-d_{j,2}, d_{j,1})$ to $d_j = p_j - p_i$. Using the finite half-plane system $2 u' \cdot d_k \le a_{ik}$ from [cells](#1_plane/3_power::lem::cells), the maximal forward parameter remaining inside $\widetilde{\mathcal{V}}_i$ is

$$
t_{\max} = \min_{v \cdot d_k > 0} \frac{a_{ik} - 2 u \cdot d_k}{2 v \cdot d_k}.
$$

Boundedness of $\widetilde{\mathcal{V}}_i$ ensures that the indexing set is nonempty. At $q + t_{\max} v$, a third cell $\widetilde{\mathcal{V}}_k$ becomes active with $[d_j, d_k] = v \cdot d_k > 0$, and $p_k$ is unique by [perturb](#1_plane/3_power::lem::perturb). Any third center tying to the left along this equal-power line must attain this same upper endpoint, yielding a unique left face $(p_i, p_j, p_k)$; moving along $-v$ yields a unique right face.

At the vertex $q + t_{\max} v$, both linear functionals $u' \mapsto 2 u' \cdot d_j$ and $u' \mapsto 2 u' \cdot d_k$ achieve their maxima over $\widetilde{\mathcal{V}}_i$. Any vector $d_m$ in the closed positive cone spanned by $d_j$ and $d_k$ is a nonnegative linear combination of $d_j$ and $d_k$, so $u' \mapsto 2 u' \cdot d_m$ also attains its maximum over $\widetilde{\mathcal{V}}_i$ at $q + t_{\max} v$.

If a fourth neighbor $p_m$ lay in that closed sector, its constraint (which is active somewhere on $\widetilde{\mathcal{V}}_i$) would also be active at $q + t_{\max} v$, producing four cells at one point and contradicting [perturb](#1_plane/3_power::lem::perturb). This rules out both an intervening neighbor inside the sector and a second neighbor along either bounding ray. Thus consecutive neighbors around $p_i$ have distinct directions separated by angles strictly between $0$ and $\pi$ summing to $2\pi$, forcing degree at least $3$ and proving that $p_k$ is the tip of $\nu(\vec{e})$.

Cycling the positively oriented triple $(p_i, p_j, p_k)$ around the same auxiliary tie shows that at $p_j$ the counterclockwise successor of $p_k$ is $p_i$, so the dart from $p_j$ to $p_k$ equals $\nu^{-1} J(\vec{e}) = \phi(\vec{e})$. Repeating twice closes the $3$-cycle $\phi^3(\vec{e}) = \vec{e}$.

Finally, because every edge has length strictly less than $10$ by [cells](#1_plane/3_power::lem::cells) and $L > 40$, no two neighbors of a vertex belong to the same $L\mathbb{Z}^2$-orbit, so $J, \nu, \phi$ induce permutations of the finite quotient modulo $L\mathbb{Z}^2$ preserving local cyclic orders and face incidences. $\blacksquare$

---

<a id="1_plane/3_power::lem::contacts"></a>`lem::contacts` << [1_plane/1_packing::def::packing](1_packing.md#1_plane/1_packing::def::packing), [def::power](#1_plane/3_power::def::power), [def::diagram](#1_plane/3_power::def::diagram)

**Lemma (Persistence of contacts).**
Every pair of mutually tangent disks in $P$ is joined by a selected edge.

**Proof.**

Suppose $\|p_i - p_j\| = r_i + r_j =: d$, and set $a_{ik} = \|p_i - p_k\|^2 + \widetilde{w}_i - \widetilde{w}_k$ as in [cells](#1_plane/3_power::lem::cells). Put $t = a_{ij} / (2 d^2)$. Because $a_{ij} > 0$, $a_{ji} > 0$, and $a_{ij} + a_{ji} = 2 d^2$, we have $0 < t < 1$. At the point $q = (1 - t) p_i + t p_j$, the auxiliary powers of $p_i$ and $p_j$ agree. For any other center $p_k$, the affine identity for power differences together with the lower bound $a_{ik} > 2 r_i^2 + 1$ from [cells](#1_plane/3_power::lem::cells) gives

$$
\begin{aligned}
\widetilde{\varphi}_k(q) - \widetilde{\varphi}_i(q)
&= (1 - t) a_{ik} + t a_{jk} - 2t(1 - t) d^2 \\
&\ge (1 - t)(2 r_i^2 + 1) + t(2 r_j^2 + 1) - 2t(1 - t)(r_i + r_j)^2 \\
&= 1 + 2\bigl((1 - t) r_i - t r_j\bigr)^2 > 0.
\end{aligned}
$$

Hence $q \in \widetilde{\mathcal{V}}_i \cap \widetilde{\mathcal{V}}_j$, so $p_i$ and $p_j$ are joined by a selected edge. $\blacksquare$

---

<a id="1_plane/3_power::def::gaps"></a>`def::gaps` << [def::diagram](#1_plane/3_power::def::diagram)

**Definition (Gaps and signed heights).**
For a selected edge $e$ with endpoint radii $i, j$ and Euclidean length $|e|$, define its **gap** by $h_e = |e| - i - j$. In a selected face $T$ incident to $e$, let $H_{T, e}$ be the signed distance from the original tie point $\omega_T$ to the line through $e$, taken positive on the side containing the third vertex of $T$. Note that $H_{T, e}$ may be negative.

---

<a id="1_plane/3_power::lem::heights"></a>`lem::heights` << [def::power](#1_plane/3_power::def::power), [def::diagram](#1_plane/3_power::def::diagram), [def::gaps](#1_plane/3_power::def::gaps)

**Lemma (Compatibility across a side).**
For every unoriented selected edge $e$ with incident faces $T$ and $T'$,

$$
0 \le h_e < 2, \qquad H_{T, e} + H_{T', e} \ge 0.
$$

**Proof.**

Separation of the two endpoint disks gives $h_e \ge 0$. By [perturb](#1_plane/3_power::lem::perturb), $\omega_T$ is an original tie point of the three vertices of $T$, so [cells](#1_plane/3_power::lem::cells) gives distances strictly less than $i + 1$ and $j + 1$ from $\omega_T$ to the two endpoints of $e$. The triangle inequality yields $|e| < i + j + 2$, hence $h_e < 2$.

To prove the height inequality, rotate and translate so that $e$ lies on the horizontal axis with $T$ in the upper half-plane and $T'$ in the lower half-plane. Both original tie points $\omega_T$ and $\omega_{T'}$ lie on the same vertical equal-power line for the two endpoints of $e$.

The power inequality from the third vertex of $T$ bounds the vertical coordinate along this line from above and is tight at $\omega_T$. Since $\omega_{T'}$ satisfies the same constraint, its vertical coordinate is at most that of $\omega_T$. Because $H_{T, e}$ is the vertical coordinate of $\omega_T$ whereas $H_{T', e}$ is the negative vertical coordinate of $\omega_{T'}$, subtracting gives $H_{T, e} + H_{T', e} \ge 0$ (including the degenerate case $\omega_T = \omega_{T'}$). $\blacksquare$

Negative signed heights already arise when all disks have radius $1$: placing four unit centers at $(\pm 8/5, 0)$, $(0, 6/5)$, and $(0, -3)$ yields two triangles whose original tie points are ordinary circumcenters of circumradius strictly below $2$, yet their signed heights relative to the shared horizontal edge are $-7/15$ and $161/150$.

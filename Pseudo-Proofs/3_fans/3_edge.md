---
namespace: 3_fans/3_edge
imports:
  - 1_transfer.md
  - ../1_plane/3_power.md
  - ../2_triangles/1_excess.md
  - ../2_triangles/5_angles.md
  - ../2_triangles/2_arithmetic.md
  - 2_words.md
---

# The four vertices at an edge

Fix an edge $e = ij$ with the eight surrounding radii $(i, j, k, l, a, b, c, d)$ from [shares](1_transfer.md#3_fans/1_transfer::def::shares). By [allocation](1_transfer.md#3_fans/1_transfer::lem::allocation) and [balance](1_transfer.md#3_fans/1_transfer::lem::balance), reversing the cyclic traversal of any fan preserves its balance $\Psi_v$ and tight angle defect $\Delta_v$, so we may orient each of the four fans around $e$ conveniently. Throughout, we use the edge payments $\psi_{v, e}(h)$ of [payment](1_transfer.md#3_fans/1_transfer::def::payment).

---

<a id="3_fans/3_edge::def::matching"></a>`def::matching` << [3_fans/1_transfer::def::fan](1_transfer.md#3_fans/1_transfer::def::fan), [3_fans/1_transfer::def::shares](1_transfer.md#3_fans/1_transfer::def::shares), [3_fans/1_transfer::def::payment](1_transfer.md#3_fans/1_transfer::def::payment)

**Definition (Consistent outer letters).**
For a marked endpoint fan at $i$ oriented so that $j$ sits at mark $z$ between $k$ and $l$, the prescribed local letters are

$$
(w_{z-2}, w_{z-1}, w_z, w_{z+1}, w_{z+2}) = (a, k, j, l, b), \qquad
(u_{z-1}, u_z) = (c, d),
$$

and its two **shared label pairs** are $(w_{z-3}, u_{z-2})$ and $(w_{z+3}, u_{z+1})$. For a marked opposite fan at $k$ with the consecutive pair $(i, j)$ at marks $(z, z + 1)$, the prescribed local letters are

$$
(w_{z-1}, w_z, w_{z+1}, w_{z+2}) = (a, i, j, c), \qquad u_z = l,
$$

and its two shared label pairs are $(u_{z-1}, w_{z-2})$ and $(u_{z+1}, w_{z+3})$. Apply the same two reading rules at $j$ and $l$ with the tuples in the table below (where each six-letter opposite record lists the center, four consecutive neighbors, and outer letter):

| Center | Prescribed radii | Shared labels |
| :-- | :-- | :-- |
| $i$ | $(i, j, k, l, a, b, c, d)$ | $\mathcal{A}, \mathcal{B}$ |
| $j$ | $(j, i, k, l, c, d, a, b)$ | $\mathcal{C}, \mathcal{D}$ |
| $k$ | $(k, a, i, j, c, l)$ | $\mathcal{A}, \mathcal{C}$ |
| $l$ | $(l, b, i, j, d, k)$ | $\mathcal{B}, \mathcal{D}$ |

Each shared label $\mathcal{A}, \mathcal{B}, \mathcal{C}, \mathcal{D}$ is an ordered pair in $\{1, 2, 3\}^2$. Four marked abstract fans are **compatible** (or **matching**) if their prescribed radii and shared labels agree with this table.

---

<a id="3_fans/3_edge::lem::matched"></a>`lem::matched` << [1_plane/3_power::def::diagram](../1_plane/3_power.md#1_plane/3_power::def::diagram), [3_fans/1_transfer::def::fan](1_transfer.md#3_fans/1_transfer::def::fan), [def::matching](#3_fans/3_edge::def::matching)

**Lemma (Four fans in the diagram).**
The four geometric fans at the endpoints $i, j$ and opposite vertices $k, l$ of any selected edge $e = ij$ are admissible and compatible.

**Proof.**

Admissibility holds by [balance](1_transfer.md#3_fans/1_transfer::lem::balance). By [mesh](../1_plane/3_power.md#1_plane/3_power::lem::mesh), $e$ has a unique face on each side, bounded by cyclically adjacent neighbors at its endpoints.

Orienting the fan at $i$ so that $k, j, l$ appear in order, the vertices immediately before $k$ and after $l$ are $a$ and $b$ (across $ik$ and $il$), and the outer letters across $kj$ and $jl$ are $c$ and $d$. Orienting the fan at $j$ so that $k, i, l$ appear in order produces the second row of [matching](#3_fans/3_edge::def::matching).

Orienting the fan at $k$ so that $i, j$ appear consecutively, the neighbors before $i$ and after $j$ lie across $ki$ and $kj$ and are precisely $a$ and $c$, while the outer letter across $ij$ is $l$; similarly at $l$ we obtain $b, i, j, d$ with outer letter $k$.

In triangle $ika$, record the radii opposite the two sides $ia$ and $ka$, in that order. From $i$'s fan this ordered pair is $(w_{z-3}, u_{z-2})$; from $k$'s fan (at its own mark) it is $(u_{z-1}, w_{z-2})$, giving the identical pair $\mathcal{A}$. Performing the same reading across $(ib, lb)$, $(jc, kc)$, and $(jd, ld)$ in triangles $ilb, jkc, jld$ yields the shared pairs $\mathcal{B}, \mathcal{C}, \mathcal{D}$, respectively. Because the argument uses only local face incidences, it remains valid even if some outer vertices coincide in the plane. $\blacksquare$

---

<a id="3_fans/3_edge::lem::ratios"></a>`lem::ratios` << [2_triangles/1_excess::def::profiles](../2_triangles/1_excess.md#2_triangles/1_excess::def::profiles), [2_triangles/5_angles::def::responses](../2_triangles/5_angles.md#2_triangles/5_angles::def::responses), [3_fans/1_transfer::def::fan](1_transfer.md#3_fans/1_transfer::def::fan), [3_fans/1_transfer::def::payment](1_transfer.md#3_fans/1_transfer::def::payment), [2_triangles/2_arithmetic::def::intervals](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::def::intervals)

**Lemma (Bounds over a gap interval).**
Let $[a_*, b_*] \subset [0, 2]$ have positive length and lie within a single linear-interpolation segment of $F_e$. On $h \in [a_*, b_*] \cap (0, 2)$, a valid lower bound on $F_e(h) / h$ is the minimum of the two endpoint ratios $F_e(a_*) / a_*$ and $F_e(b_*) / b_*$ (using only $F_e(b_*) / b_*$ when $a_* = 0$).

Furthermore, for a vertex $v$ with $\Delta_v \ne 0$, given an upper pair $(l_*, r_*)$ bounding $(L_v, L_v / |\Delta_v|)$ from above and an upper bound $G$ on $g_{v, e}(h) / h$ over $[a_*, b_*] \cap (0, 2)$, we have

$$
\frac{\psi_{v, e}(h)}{h} \le \min\Bigl(\frac{l_*}{a_*},\; r_* G\Bigr)
$$

for all $h \in [a_*, b_*] \cap (0, 2)$, omitting the first entry when $a_* = 0$. (When $\Delta_v = 0$, $\psi_{v, e}(h) = 0$ identically.)

**Proof.**

On a single linear-interpolation segment, $F_e$ is affine, so $F_e(h) / h$ is monotone (and constant on the first segment since $F_e(0) = 0$); its infimum over $[a_*, b_*] \cap (0, 2)$ therefore equals the minimum of the continuous-extension endpoint values $F_e(a_*) / a_*$ and $F_e(b_*) / b_*$ (or $F_e(b_*) / b_*$ alone when $a_* = 0$). The normalized payment bound follows directly from the two arguments of the minimum in [payment](1_transfer.md#3_fans/1_transfer::def::payment).

To construct $G$, bound each summand $\rho(h)$ of $g_{v, e}(h)$ from above by two methods and take the smaller result. Whenever $a_* > 0$, monotonicity<sup>[monotone](../2_triangles/5_angles.md#2_triangles/5_angles::lem::monotone)</sup> gives $\rho(h) / h \le \rho(b_*) / a_*$. Additionally, if $m_* \ge 0$ is a valid upper bound on the right derivative of $\rho$ on $[a_*, b_*] \cap (0, 2)$, then continuity across the finitely many piecewise-formula transitions yields

<a id="3_fans/3_edge::ineq::affine"></a>`ineq::affine`
$$
\frac{\rho(h)}{h} \le \frac{\rho(a_*) + (h - a_*) m_*}{h}.
$$

The right side of [affine](#3_fans/3_edge::ineq::affine) is monotone in $h$, so its supremum over $[a_*, b_*] \cap (0, 2)$ equals the larger of its continuous-extension endpoint values at $a_*$ and $b_*$ (reducing to $m_*$ when $a_* = 0$, since $\rho(0) = 0$).

At $x = i + j + h$, $y = j + k$, $z = i + k$ with one-side triangle area $A$, [slopes](../2_triangles/5_angles.md#2_triangles/5_angles::eq::slopes) gives the derivatives of the nonconstant branches of $\rho^-$, $\rho^+$, and $\vartheta$ as

$$
\frac{x^2 + y^2 - z^2}{4xA}, \qquad -\frac{x^2 + y^2 - z^2}{4xA}, \qquad \frac{x}{2A},
$$

respectively, while all remaining branches have derivative $0$ (and $\rho^+ \equiv 0$ outside $(i, j, k) = (3, 1, 3)$). Whenever the interval enclosure of $A$ on $[a_*, b_*]$ stays strictly positive (which always holds on the first segment), the positive part of an interval upper endpoint yields a valid slope bound $m_*$; if the area enclosure touches zero, monotonicity alone is used. Endpoint values of $\rho$ are enclosed via [sectors](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::lem::sectors) with cosines clipped to $[-1, 1]$. $\blacksquare$

---

<a id="3_fans/3_edge::thm::edge_law"></a>`thm::edge_law` << [def::matching](#3_fans/3_edge::def::matching), [3_fans/1_transfer::def::fan](1_transfer.md#3_fans/1_transfer::def::fan), [3_fans/1_transfer::def::payment](1_transfer.md#3_fans/1_transfer::def::payment), [2_triangles/1_excess::def::profiles](../2_triangles/1_excess.md#2_triangles/1_excess::def::profiles), [2_triangles/1_excess::def::excess](../2_triangles/1_excess.md#2_triangles/1_excess::def::excess)

**Theorem (Common edge inequality).**
For every quadruple of compatible admissible fans around an edge $e = ij$ with opposite vertices $k, l$ and every gap $h \in [0, 2)$,

$$
\psi_{i, e}(h) + \psi_{j, e}(h) + \psi_{k, e}(h) + \psi_{l, e}(h) \le F_e(h) - \varepsilon h.
$$

**Proof.**

At $h = 0$, every term vanishes by [monotone](../2_triangles/5_angles.md#2_triangles/5_angles::lem::monotone) and [profiles](../2_triangles/1_excess.md#2_triangles/1_excess::def::profiles). For $h \in (0, 2)$, we divide by $h$ and certify $\sum_{v \in \{i, j, k, l\}} \psi_{v, e}(h) / h \le F_e(h) / h - \varepsilon$ across all $3^8$ radius lists and all $40$ linear-interpolation segments of $[0, 2]$ (covering the limit at $h = 2$ as well).

1. **Pareto lists of demand pairs.**
   For each radius record and shared-label pair in [matching](#3_fans/3_edge::def::matching), collect the upper pairs $(l_*, r_*)$ from [word_cover](2_words.md#3_fans/2_words::prop::word_cover) separately for endpoints of each defect sign and for opposite vertices of positive defect. Opposite vertices of negative defect contribute zero, and endpoints of positive defect need entries only when the endpoint has radius $3$, the other endpoint has radius $1$, and at least one opposite vertex has radius $3$ (the only case where $\rho^+ > 0$<sup>[responses](../2_triangles/5_angles.md#2_triangles/5_angles::def::responses)</sup>). At an opposite mark, minimize the balance over the first of the four prescribed outer letters in [paths](2_words.md#3_fans/2_words::lem::paths), as it enters neither the record nor the shared labels.

   Because $\min(l_* / a_*, r_* G)$ in [ratios](#3_fans/3_edge::lem::ratios) is nondecreasing in both coordinates, any pair dominated coordinatewise by another is discarded.

   On every subinterval $[a_*, b_*]$, we evaluate [ratios](#3_fans/3_edge::lem::ratios) over each surviving Pareto list (taking $0$ if empty), take the larger of the two defect signs at endpoints, and include the label-independent tail bound $\beta_i(1 + 2\pi / K_i) G$ from [tail](2_words.md#3_fans/2_words::lem::tail) for negative endpoint defects at $i \in \{2, 3\}$. This yields certified upper bounds $p_i(\mathcal{A}, \mathcal{B})$, $p_j(\mathcal{C}, \mathcal{D})$, $p_k(\mathcal{A}, \mathcal{C})$, and $p_l(\mathcal{B}, \mathcal{D})$ for $\psi_{v, e}(h) / h$ on $[a_*, b_*] \cap (0, 2)$.

2. **Shared-label coupling.**
   We first test the unconstrained sum of the four label-wise maxima. Whenever this loose bound fails to clear $F_e(h) / h - \varepsilon$, we evaluate the exact compatible maximum

   <a id="3_fans/3_edge::eq::joint"></a>`eq::joint`
   $$
   \max_{\mathcal{A}, \mathcal{D}} \Bigl(
     \max_{\mathcal{B}} \bigl(p_i(\mathcal{A}, \mathcal{B}) + p_l(\mathcal{B}, \mathcal{D})\bigr)
     + \max_{\mathcal{C}} \bigl(p_j(\mathcal{C}, \mathcal{D}) + p_k(\mathcal{A}, \mathcal{C})\bigr)
   \Bigr),
   $$

   which exploits the conditional independence of $\mathcal{B}$ and $\mathcal{C}$ given $(\mathcal{A}, \mathcal{D})$. Additional geometric coincidences among outer vertices could only restrict the choices further.

3. **Interval bisection.**
   Using [intervals](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::def::intervals), round the upper payment sum upward and the lower bound for $F_e(h) / h$ downward in units of $10^{-10}$, comparing their difference against $10^6$ units ($\varepsilon = 10^{-4}$). Whenever a comparison fails, bisect $[a_*, b_*]$ at its midpoint (where $F_e$ is the mean of the endpoint values) and test both closed halves recursively.

   Grouping records by $(i, j, k, l)$, the verifier in `angles.hpp` and `verify_fans.cpp` visits $5{,}228$ subintervals and performs $264{,}848$ list-interval comparisons (of which $15{,}870$ invoke [joint](#3_fans/3_edge::eq::joint) and $263{,}644$ are accepted), terminating at maximum bisection depth $5$ (against a failure limit of $13$). Among the $263{,}644$ accepted comparisons, the minimum certified margin between the lower bound on $F_e(h) / h$ and the upper payment sum is $1{,}015{,}620 \times 10^{-10} > 10^{-4} = \varepsilon$. Applying [subdivision](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::lem::subdivision) and multiplying by $h$ proves the theorem. $\blacksquare$

---

<a id="3_fans/3_edge::rem::example"></a>`rem::example` << [def::matching](#3_fans/3_edge::def::matching), [3_fans/1_transfer::def::fan](1_transfer.md#3_fans/1_transfer::def::fan), [3_fans/1_transfer::def::payment](1_transfer.md#3_fans/1_transfer::def::payment), [2_triangles/1_excess::def::profiles](../2_triangles/1_excess.md#2_triangles/1_excess::def::profiles), [2_triangles/1_excess::def::excess](../2_triangles/1_excess.md#2_triangles/1_excess::def::excess)

**Remark (Why four separate maxima can fail).**
Consider the radius list $(i, j, k, l, a, b, c, d) = (1, 1, 1, 1, 3, 3, 3, 3)$ at gap $h = 1/10$. By [profiles](../2_triangles/1_excess.md#2_triangles/1_excess::def::profiles), the available budget after subtracting $\varepsilon h$ is $2 \cdot 0.05044 - 0.00001 = 0.10087$. Take the admissible abstract fans $w = 11331$, $u = 31113$ at both endpoints $i, j$, and $w = 1133$, $u = 1212$ at both opposite vertices $k, l$ (each marked at position $0$).

Put $t_0 = \pi / 3$, $\beta_0 = \arccos(1/4)$, $\gamma_0 = \arccos(-1/8)$, and $g = 2\bigl(t_0 - \arccos(21/40)\bigr)$. The two endpoints have balance $\Psi_v = -0.11070$ with defect $\Delta_v = 4 t_0 - 2\beta_0 - \gamma_0 < 0$, while the two opposite vertices have balance $\Psi_v = -0.12590$ with defect $\Delta_v = 5 t_0 - 2\beta_0 - \gamma_0 > 0$. All four angular responses equal $g$ (the apex-angle increase equals twice the base-angle decrease), and no truncation in [payment](1_transfer.md#3_fans/1_transfer::def::payment) is active. Summing these four payments gives

$$
2g \biggl(\frac{0.11070}{2\beta_0 + \gamma_0 - 4 t_0} + \frac{0.12590}{5 t_0 - 2\beta_0 - \gamma_0}\biggr) > 0.10602 > 0.10087.
$$

However, these four fans are incompatible: $\mathcal{A} = (3, 1)$ at endpoint $i$, whereas $\mathcal{A} = (2, 3)$ at opposite vertex $k$.

Enforcing compatibility closes this edge directly (reproduced in `example.py`). At either endpoint, the five prescribed consecutive neighbors read $31113$ centered at the mark, ruling out $\ell = 3$, forcing $w = 1131$ at $\ell = 4$ (which has $\Delta_v = 4 t_0 - 2\beta_0 > 0$ and zero endpoint demand), and forcing $w = 11331$ at $\ell = 5$.

For $\ell \ge 6$, the two forced radius-$3$ neighbors are separated on both sides, so at least four tight angles are at least $\beta_0$ and the remaining $\ell - 4$ are at least $t_0$, while two $11$ and two $13$ pairs are fixed. Using the least transfer $-8347 / 10^5$ at $i = 1$ gives

$$
10^5 \Psi_v \ge 2 \cdot 538 - 2 \cdot 1852 - (\ell - 4) 8942 - 8347 \ell = 33140 - 17289 \ell,
$$

which bounds the endpoint payment for all $\ell \ge 6$ by

$$
\frac{(17289 \ell - 33140) g}{10^5 \bigl((\ell - 6) t_0 + 4(\beta_0 - t_0)\bigr)} < 0.03794
$$

(verified by checking $\ell = 6$ and the ratio of linear increments). At an opposite vertex, $\ell \ge 5$ forces tight angle sum at least $4\beta_0 + (\ell - 4) t_0 > 2\pi$ and hence zero opposite demand, leaving only $w = 113$ and $w = 1133$.

Enumerating the $27 + 9 + 27$ valid outer words shows that an endpoint payment stays below $0.04491$ in general and below $0.03959$ unless both its shared labels equal $(3, 1)$, while an opposite payment stays below $0.00812$ in general and below $0.00040$ when both its shared labels equal $(3, 1)$. If all four shared labels equal $(3, 1)$, the total payment is below $2(0.04491 + 0.00040) = 0.09062$; otherwise at least one endpoint takes the smaller bound, giving total payment below $0.03959 + 0.04491 + 2(0.00812) = 0.10074 < 0.10087$.

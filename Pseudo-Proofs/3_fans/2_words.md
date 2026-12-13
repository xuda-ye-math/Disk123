---
namespace: 3_fans/2_words
imports:
  - 1_transfer.md
  - ../2_triangles/1_excess.md
  - ../2_triangles/2_arithmetic.md
---

# Cyclic words

Consider an abstract fan $(i, w, u)$ of central radius $i \in \{1, 2, 3\}$ and degree $\ell \ge 3$<sup>[fan](1_transfer.md#3_fans/1_transfer::def::fan)</sup>. Its tight angle defect $\Delta_v$ depends solely on the inner cyclic word $w$, whereas its balance $\Psi_v$ also depends on the outer word $u$. We first control both near-zero defects and large negative defects via vertex potentials on closed walks, and then use min-plus matrix products to minimize $\Psi_v$ exactly over unspecified outer letters across all remaining admissible inner words.

---

<a id="3_fans/2_words::def::graph"></a>`def::graph` << [3_fans/1_transfer::def::shares](1_transfer.md#3_fans/1_transfer::def::shares), [3_fans/1_transfer::def::fan](1_transfer.md#3_fans/1_transfer::def::fan)

**Definition (Transition graph of a fan).**
Fix $i \in \{1, 2, 3\}$. Form the directed graph whose $3^5 = 243$ vertices are the five-letter states $(a, k, j, l, c) \in \{1, 2, 3\}^5$, with one directed arc for each $7$-tuple $(j, k, l, a, b, c, d) \in \{1, 2, 3\}^7$:

$$
(a, k, j, l, c) \longrightarrow (k, j, l, b, d).
$$

Traversing the successive $7$-tuples $(w_z, w_{z-1}, w_{z+1}, w_{z-2}, w_{z+2}, u_{z-1}, u_z)$ in $W_z$ around any fan traces a closed walk in this digraph, because the target state of step $z$ matches the source state of step $z + 1$.

---

<a id="3_fans/2_words::lem::potentials"></a>`lem::potentials` << [def::graph](#3_fans/2_words::def::graph)

**Lemma (Lower bounds for closed walks).**
If each arc $s \to t$ of a finite directed graph carries a weight bounded below by $m(s, t)$ (allowing separate bounds on parallel arcs), and there exists a vertex potential $\mu$ satisfying

$$
\mu(t) - \mu(s) \le m(s, t)
$$

on every arc, then every closed walk has nonnegative total weight.

**Proof.**

Summing $\mu(t) - \mu(s) \le m(s, t)$ over all arcs of a closed walk telescopes to $0$ on the left because each vertex has equal in-degree and out-degree along the walk. In practice, Bellman--Ford relaxation (initializing $\mu \equiv 0$ and repeatedly setting $\mu(t) \leftarrow \min(\mu(t), \mu(s) + m(s, t))$) generates candidate potentials; verifying $\mu(t) - \mu(s) \le m(s, t)$ directly on every arc suffices regardless of how $\mu$ was produced. $\blacksquare$

---

<a id="3_fans/2_words::lem::near_balance"></a>`lem::near_balance` << [3_fans/1_transfer::def::fan](1_transfer.md#3_fans/1_transfer::def::fan), [def::graph](#3_fans/2_words::def::graph), [3_fans/1_transfer::def::shares](1_transfer.md#3_fans/1_transfer::def::shares)

**Lemma (Defects close to zero).**
Every abstract fan with $|\Delta_v| \le 10^{-7}$ satisfies $\Psi_v \ge 0$.

**Proof.**

Let $m_{jk}$ denote the multiplicity of the unordered adjacent pair $jk \in \{11, 12, 13, 22, 23, 33\}$ in the cyclic word $w$. The following table lists lower bounds $b_{i, jk}$ in microradians for the tight angles $\theta_i^0(j, k)$; adding $1$ to each entry gives an upper bound, verified by comparing $\mathrm{cs}_9(b_{i, jk} / 10^6)$ and $\mathrm{cs}_8((b_{i, jk} + 1) / 10^6)$ against the rational cosines of [cancellation](../2_triangles/1_excess.md#2_triangles/1_excess::lem::cancellation) via [sectors](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::lem::sectors).

| $i$ | $11$ | $12$ | $13$ | $22$ | $23$ | $33$ |
| :-- | --: | --: | --: | --: | --: | --: |
| $1$ | 1047197 | 1230959 | 1318116 | 1459455 | 1570796 | 1696124 |
| $2$ | 679673 | 841068 | 927295 | 1047197 | 1159279 | 1287002 |
| $3$ | 505360 | 643501 | 722734 | 823033 | 927295 | 1047197 |

Using $3.141592 < \pi < 3.141593$ from [replay](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::rem::replay), the condition $|\Delta_v| \le 10^{-7}$ forces the count vector $m = (m_{jk})$ to obey

$$
\sum_{jk} b_{i, jk} m_{jk} \le 6283186.1, \qquad
\sum_{jk} (b_{i, jk} + 1) m_{jk} \ge 6283183.9.
$$

From the smallest entry in each row, the total degree $\sum_{jk} m_{jk}$ is at most $6$, $9$, or $12$ for $i = 1, 2, 3$, respectively. Exhaustive enumeration over all nonnegative integer vectors up to these totals (in `cycles.py`) shows that every surviving count vector obeys the pair restrictions and linear relations below:

| $i$ | Allowed pairs | Count relation | Replacements for $10^5 V_i$ | Retained arcs |
| :-- | :-- | :-- | :-- | --: |
| $1$ | $11, 23$ | none | $538, -4971$ | 27 |
| $2$ | $13, 22, 33$ | $m_{13} = 2 m_{33}$ | $1645, 2166, 0$ | 126 |
| $3$ | $12, 23, 33$ | $m_{12} = m_{23}$ | $3326, 0, 4627$ | 261 |

Replacing $10^5 V_i(j, k)$ by the tabulated integers leaves the cyclic sum $10^5 \sum_z V_i(w_z, w_{z+1})$ unchanged: for $i = 2$, the irrational terms cancel identically ($m_{13}\chi - 2 m_{33}\chi = 0$) and $2 \cdot 4256 - 5222 = 2 \cdot 1645$; for $i = 3$, $715 + 2611 = 3326$.

Restrict the transition digraph<sup>[graph](#3_fans/2_words::def::graph)</sup> to arcs whose four consecutive pairs $ak, kj, jl, lb$ all belong to the allowed subset, and assign each retained arc its integer replacement for $jl$ plus $10^5 W(i, j, k, l, a, b, c, d)$. Running at most $243$ Bellman--Ford passes in `cycles.py` produces integer potentials satisfying [potentials](#3_fans/2_words::lem::potentials) on all $27$, $126$, and $261$ retained arcs for $i = 1, 2, 3$, respectively. Because the fan traces a closed walk of total weight $10^5 \Psi_v$, we conclude $\Psi_v \ge 0$. $\blacksquare$

---

<a id="3_fans/2_words::lem::tail"></a>`lem::tail` << [3_fans/1_transfer::def::fan](1_transfer.md#3_fans/1_transfer::def::fan), [def::graph](#3_fans/2_words::def::graph), [3_fans/1_transfer::def::shares](1_transfer.md#3_fans/1_transfer::def::shares), [3_fans/1_transfer::def::payment](1_transfer.md#3_fans/1_transfer::def::payment)

**Lemma (Large negative defects).**
Set $(\beta_2, K_2) = (0.056, 7)$ and $(\beta_3, K_3) = (0.051, 4)$. For $i \in \{2, 3\}$, every abstract fan with $\Delta_v < -K_i$ has zero opposite payments and satisfies, for every endpoint role,

$$
\frac{L_v}{|\Delta_v|} \le \beta_i\Bigl(1 + \frac{2\pi}{K_i}\Bigr), \qquad
\psi_{v, e}(h) \le \beta_i\Bigl(1 + \frac{2\pi}{K_i}\Bigr) g_{v, e}(h).
$$

**Proof.**

On the full $243$-state digraph<sup>[graph](#3_fans/2_words::def::graph)</sup>, assign every arc the weight

$$
V_i(j, l) + W(i, j, k, l, a, b, c, d) + \beta_i \theta_i^0(j, l).
$$

Convert each weight to a certified integer lower bound at scale $10^{-10}$ by keeping the rational shares and transfers exact while rounding the signed multiple of $\chi$ and $\beta_i \theta_i^0(j, l)$ downward via [sectors](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::lem::sectors). In `fees.hpp`, at most $243$ Bellman--Ford passes produce integer potentials $\mu$ satisfying [potentials](#3_fans/2_words::lem::potentials) on all $2187$ arcs for each $i \in \{2, 3\}$ (staying well within signed $64$-bit range by [replay](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::rem::replay)).

Applying [potentials](#3_fans/2_words::lem::potentials) to the closed walk of the fan yields

$$
\Psi_v + \beta_i (2\pi - \Delta_v) \ge 0.
$$

Taking positive parts of $-\Psi_v$ and dividing by $|\Delta_v| = -\Delta_v > K_i$ gives $L_v / |\Delta_v| \le \beta_i(1 + 2\pi / K_i)$. Substituting into [payment](1_transfer.md#3_fans/1_transfer::def::payment) yields both payment assertions (since opposite responses vanish for $\Delta_v < 0$). $\blacksquare$

---

<a id="3_fans/2_words::def::matrices"></a>`def::matrices` << [3_fans/1_transfer::def::shares](1_transfer.md#3_fans/1_transfer::def::shares), [3_fans/1_transfer::def::fan](1_transfer.md#3_fans/1_transfer::def::fan)

**Definition (Matrices of outer letters).**
Fix a central radius $i \in \{1, 2, 3\}$ and an inner cyclic word $w$ of degree $\ell \ge 3$. Write $V_i(j, l) = V_i^*(j, l) + s_i(j, l)\chi$<sup>[shares](1_transfer.md#3_fans/1_transfer::def::shares)</sup> and let $s = \sum_{z=0}^{\ell-1} s_i(w_z, w_{z+1})$ be the total integer coefficient of $\chi$. At each position $z \pmod{\ell}$, put $(a, k, j, l, b) = (w_{z-2}, w_{z-1}, w_z, w_{z+1}, w_{z+2})$ and define the $3 \times 3$ matrix $\mathbf{M}_z$ and the min-plus product $\otimes$ over indices in $\{1, 2, 3\}$ by

$$
\mathbf{M}_z(c, d) = V_i^*(j, l) + W(i, j, k, l, a, b, c, d), \qquad
(\mathbf{A} \otimes \mathbf{B})(p, q) = \min_{r \in \{1, 2, 3\}} \bigl(\mathbf{A}(p, r) + \mathbf{B}(r, q)\bigr).
$$

The empty min-plus product is the identity matrix having $0$ on the diagonal and $+\infty$ off the diagonal.

---

<a id="3_fans/2_words::lem::paths"></a>`lem::paths` << [3_fans/1_transfer::def::fan](1_transfer.md#3_fans/1_transfer::def::fan), [def::matrices](#3_fans/2_words::def::matrices)

**Lemma (Exact minimization over outer words).**
For fixed $i$ and $w$ of degree $\ell \ge 3$, the minimum of $\Psi_v$ over all outer words $u \in \{1, 2, 3\}^\ell$ equals $s\chi$ plus the least diagonal entry of $\mathbf{M}_0 \otimes \cdots \otimes \mathbf{M}_{\ell-1}$. If four consecutive outer letters $u_{z-2}, u_{z-1}, u_z, u_{z+1}$ are prescribed to equal $e_0, c, d, f_0$, respectively, then the minimum of $\Psi_v$ over the remaining letters of $u$ (taken as $+\infty$ when the prescription is inconsistent at $\ell = 3$) equals

$$
s\chi + \mathbf{M}_{z-1}(e_0, c) + \mathbf{M}_z(c, d) + \mathbf{M}_{z+1}(d, f_0)
+ \bigl(\mathbf{M}_{z+2} \otimes \cdots \otimes \mathbf{M}_{z+\ell-2}\bigr)(f_0, e_0),
$$

where the final min-plus product contains $\ell - 3$ factors.

**Proof.**

At step $z$, the transfer $W_z$ depends on the outer word $u$ only through the adjacent pair $(u_{z-1}, u_z)$, so $\mathbf{M}_z(u_{z-1}, u_z)$ is precisely the rational contribution of step $z$ to $\Psi_v$.

Unrolling any contiguous block of $k \ge 0$ cyclic steps $p, p + 1, \dots, p + k - 1$ (with indices reduced modulo $\ell$) into an open path with independent boundary states $r_1$ and $r_2$, induction on $k$ (starting from the empty product) shows that $(\mathbf{M}_p \otimes \cdots \otimes \mathbf{M}_{p+k-1})(r_1, r_2)$ is the exact minimum rational cost over all assignments of the $k - 1$ intermediate states linking $r_1$ to $r_2$.

Taking $k = \ell$ and identifying $r_1 = r_2$ by minimizing over the diagonal entries of $\mathbf{M}_0 \otimes \cdots \otimes \mathbf{M}_{\ell-1}$ minimizes over all closed assignments of $u$.

Fixing $(u_{z-2}, u_{z-1}, u_z, u_{z+1}) = (e_0, c, d, f_0)$ determines steps $z - 1, z, z + 1$ and leaves an open path of $k = \ell - 3$ steps from $f_0$ back to $e_0$; when $\ell = 3$, the empty product enforces $e_0 = f_0$ via its off-diagonal $+\infty$ entries. Adding the $u$-independent symbolic term $s\chi$ proves both formulas. $\blacksquare$

---

<a id="3_fans/2_words::prop::word_cover"></a>`prop::word_cover` << [3_fans/1_transfer::def::fan](1_transfer.md#3_fans/1_transfer::def::fan), [def::matrices](#3_fans/2_words::def::matrices), [3_fans/1_transfer::def::payment](1_transfer.md#3_fans/1_transfer::def::payment)

**Proposition (Complete word search).**
For every admissible fan outside the range of [tail](#3_fans/2_words::lem::tail), the finite prefix-tree search below either certifies $\Psi_v \ge 0$ or determines the strict sign of $\Delta_v$ and produces certified upper bounds on $(L_v, L_v / |\Delta_v|)$ for every marked position and every prescription of four consecutive outer letters.

**Proof.**

Generate inner words $w$ recursively by choosing a minimal first letter $w_0 \in \{1, 2, 3\}$ and appending only letters at least $w_0$. At every length $\ell \ge 3$, test closure by adjoining the wraparound pair $(w_{\ell-1}, w_0)$ and retain only words that are lexicographically least among their cyclic rotations (keeping both orientations), while continuing to extend the prefix regardless of whether closure succeeds. Every cyclic class is visited at least once, and every position $z$ of a retained word is marked in turn.

A prefix is pruned only when the certified lower sum of angle floors $c_i(w_z, w_{z+1})$ over its fixed consecutive pairs exceeds the upper bound on $2\pi$, or (for $i \in \{2, 3\}$) when the certified lower sum of tight angles $\theta_i^0(w_z, w_{z+1})$ exceeds the upper bound on $2\pi + K_i$. Because every omitted term is positive, no admissible word outside [tail](#3_fans/2_words::lem::tail) can be pruned, and the angle floors force $\ell \le 25$ on closure (and prefix length at most $26$ before closure).

For each retained closed word, enclose $\Delta_v$ via [intervals](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::def::intervals) and [sectors](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::lem::sectors), and evaluate the unrestricted minimum balance from [paths](#3_fans/2_words::lem::paths) (combining the exact integer coefficient $s$ before rounding $s\chi$ downward). The search in `fans.hpp` retains the following counts before balance filtering:

| $i$ | Closed words | $\Delta_v < 0$ | Interval contains $0$ | $\Delta_v > 0$ |
| :-- | --: | --: | --: | --: |
| $1$ | 4,216 | 4,174 | 2 | 40 |
| $2$ | 177,156 | 176,909 | 3 | 244 |
| $3$ | 320,312 | 318,832 | 4 | 1,476 |

On all $9$ words whose defect interval contains $0$, the certified lower balance is nonnegative, so they require zero payment without needing to resolve the sign of $\Delta_v$ (and exact zeros are independently covered by [near_balance](#3_fans/2_words::lem::near_balance)).

For every remaining word whose unrestricted lower balance is negative, the defect interval has a strict sign with certified lower bound $\Delta_* > 0$ on $|\Delta_v|$. Evaluating the constrained formula of [paths](#3_fans/2_words::lem::paths) at every marked position and all $3^4$ prescriptions of four consecutive outer letters yields a certified lower balance $\Psi_*$ (using the overflow-safe sentinel $2^{58}$ at scale $10^{10}$ for inconsistent $\ell = 3$ prescriptions, as noted in [replay](../2_triangles/2_arithmetic.md#2_triangles/2_arithmetic::rem::replay)), and we record the upward-rounded pair

$$
\biggl([-\Psi_*]_+,\; \frac{[-\Psi_*]_+}{\Delta_*}\biggr),
$$

which bounds $(L_v, L_v / |\Delta_v|)$ from above for every completion of the prescribed local letters (omitting zero pairs). $\blacksquare$

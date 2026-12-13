---
namespace: 2_triangles/2_arithmetic
imports:
  - 1_excess.md
---

# Arithmetic of the finite checks

The numerical certificate consists of two integer tables, and every inequality is verified by exact rational arithmetic or directed-rounding interval arithmetic. The directory `certificate` contains the exact tables together with standalone C++20 and Python verifiers. This module specifies the arithmetic and elementary function enclosures supporting those checks.

---

<a id="2_triangles/2_arithmetic::def::intervals"></a>`def::intervals`

**Definition (Outward rounding).**
A closed interval $[l, u]$ encloses every real number $x$ with $l \le x \le u$. Interval addition, subtraction, multiplication, squaring, and division use outward rounding (rounding lower endpoints down and upper endpoints up): multiplication takes the minimum and maximum of the four endpoint products, squaring includes $0$ whenever $l \le 0 \le u$, and division requires a strictly positive denominator interval (multiplying by the reciprocal interval).

Minima, maxima, and positive parts are monotone in each argument, and whenever several valid enclosures apply to the same real quantity, their intersection is also valid; in particular, a quantity known analytically to be nonnegative may be intersected with $[0, \infty)$.

In geometric box subdivisions, endpoints are dyadic rationals rounded outward to multiples of $2^{-36}$. For any nonnegative dyadic endpoint $m \cdot 2^{-36}$, if an integer $q \ge 0$ satisfies

$$
q^2 \le 2^{36} m < (q + 1)^2,
$$

then $\sqrt{m \cdot 2^{-36}} \in [q \cdot 2^{-36}, (q + 1) \cdot 2^{-36}]$, certified solely by integer squaring. In fan-balance and edge-ratio checks, outward rounding may instead use units of $10^{-10}$, and small tabular comparisons use exact arbitrary-precision rationals.

---

<a id="2_triangles/2_arithmetic::lem::elementary"></a>`lem::elementary` << [def::intervals](#2_triangles/2_arithmetic::def::intervals)

**Lemma (Trigonometric enclosures).**
For $t \in [0, 2]$, the truncated cosine Taylor polynomials

$$
\mathrm{cs}_N(t) = \sum_{r=0}^{N} \frac{(-1)^r t^{2r}}{(2r)!}
$$

satisfy the alternating bounds $\mathrm{cs}_{2s+1}(t) \le \cos t \le \mathrm{cs}_{2s}(t)$ for every integer $s \ge 1$, together with $\mathrm{cs}_9(t) \le \cos t \le \mathrm{cs}_9(t) + 2^{-36}$. Furthermore, the directed-rounding rules below produce certified enclosures for $\pi$ and for $\arctan x$ on $[0, 1]$.

**Proof.**

At $t = 0$, every polynomial $\mathrm{cs}_N(0) = 1 = \cos 0$, so the alternating bounds are equalities and the remainder is zero. For $t \in (0, 2]$ and $r \ge 1$, the ratio of consecutive term magnitudes in the cosine Taylor series is $t^2 / ((2r + 1)(2r + 2)) \le 4 / 12 < 1$, so the series alternates with strictly decreasing term magnitudes from the quadratic term onward. This gives $\mathrm{cs}_{2s+1}(t) \le \cos t \le \mathrm{cs}_{2s}(t)$ for all $s \ge 1$; in particular $\mathrm{cs}_7(t) \le \cos t \le \mathrm{cs}_6(t)$ and $0 \le \cos t - \mathrm{cs}_9(t) \le 2^{20} / 20! < 2^{-36}$.

For $0 \le t \le 1/2$, the alternating series for $\arctan t$ likewise has decreasing term magnitudes, so its first $24$ terms give a lower bound and adding $t^{49} / 49$ gives an upper bound. Successive odd powers are enclosed starting from $t$ by multiplying repeatedly by $t^2$ with outward rounding at scale $2^{-56}$. By the tangent addition formula,

$$
\frac{\pi}{4} = \arctan\frac{1}{2} + \arctan\frac{1}{3}, \qquad
\arctan t = \frac{\pi}{4} - \arctan\frac{1 - t}{1 + t}.
$$

The first identity certifies bounds on $\pi$, while the second extends arctangent enclosures to $t \in (1/2, 1]$ and builds a certified table at the knots $t_j = j / 1024$ ($0 \le j \le 1024$). For general $x \in [0, 1]$, put $t = \lfloor 1024 x \rfloor / 1024$ and $z = (x - t) / (1 + x t) \in [0, 1 / 1024]$. Then $z^5 / 5 < 2^{-36}$ and the tangent addition formula yields

$$
\arctan x = \arctan t + \arctan z, \qquad
z - \frac{z^3}{3} \le \arctan z \le z - \frac{z^3}{3} + 2^{-36},
$$

which is applied separately to lower and upper endpoints using [intervals](#2_triangles/2_arithmetic::def::intervals). $\blacksquare$

---

<a id="2_triangles/2_arithmetic::lem::sectors"></a>`lem::sectors` << [def::intervals](#2_triangles/2_arithmetic::def::intervals), [2_triangles/1_excess::def::triangle](1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::excess](1_excess.md#2_triangles/1_excess::def::excess)

**Lemma (Angles and sector area).**
In a nondegenerate triangle with side lengths $x, y, z$ and area $A > 0$, the interior angle opposite $x$ equals $\arg(y^2 + z^2 - x^2 + 4A\mathrm{i})$ and can be enclosed directly from interval bounds on $y^2 + z^2 - x^2$ and $4A$, or bracketed via rational cosine tests. Moreover, letting $r_{\min} = \min(i, j, k)$, the weighted angle sum satisfies

$$
i^2 \theta_i + j^2 \theta_j + k^2 \theta_k
= r_{\min}^2 \pi + (i^2 - r_{\min}^2)\theta_i + (j^2 - r_{\min}^2)\theta_j + (k^2 - r_{\min}^2)\theta_k.
$$

**Proof.**

Dividing $y^2 + z^2 - x^2 + 4A\mathrm{i}$ by $2yz > 0$ gives $\cos\theta + \mathrm{i}\sin\theta$ by the law of cosines and $2A = yz\sin\theta$, with strictly positive imaginary part. On the upper half-plane $q > 0$, the partial derivatives of $\arg(p + q\mathrm{i})$ are $-q / (p^2 + q^2) < 0$ in $p$ and $p / (p^2 + q^2)$ in $q$ (matching the sign of $p$).

Over any axis-aligned rectangle in $\{q > 0\}$, the minimum and maximum of $\arg(p + q\mathrm{i})$ are therefore attained at two corners: take the largest $p$ for the lower bound and the smallest $p$ for the upper bound, choosing the $q$-endpoint according to the sign of $p$. Reflection and complementation reduce each corner evaluation to $\arctan t$ on $[0, 1]$ via [elementary](#2_triangles/2_arithmetic::lem::elementary). The same routine encloses $\arccos t$ via $(p, q) = (t, \sqrt{1 - t^2})$, handling $t = \pm 1$ directly.

Alternatively, for any rational cosine $r$ and endpoints $0 \le l \le u \le 2$, the tests

$$
\mathrm{cs}_7(l) \ge r \ge \mathrm{cs}_6(u)
$$

certify $l \le \arccos r \le u$ by [elementary](#2_triangles/2_arithmetic::lem::elementary) and the decrease of cosine on $[0, 2]$. Finally, the rewritten sector sum follows immediately from $\theta_i + \theta_j + \theta_k = \pi$ and tightens interval enclosures by eliminating one angle from the sum. $\blacksquare$

---

<a id="2_triangles/2_arithmetic::lem::subdivision"></a>`lem::subdivision` << [def::intervals](#2_triangles/2_arithmetic::def::intervals)

**Lemma (Coverage by boxes).**
A finite recursive bisection of a closed starting box (or closed segment) certifies a target predicate on every admissible point of the starting region provided that every leaf either certifies the predicate across the entire leaf by outward-rounded interval bounds, certifies that no admissible point lies in the leaf, or lies wholly inside a region already proved.

**Proof.**

Proceed by induction on the finite binary subdivision tree. At a leaf, the claim holds directly by the leaf test and the soundness of outward rounding<sup>[intervals](#2_triangles/2_arithmetic::def::intervals)</sup>. At an internal node, bisection replaces a closed box by two closed halves whose union equals the parent (including the shared cut boundary). If both children cover all their admissible points, then so does their parent. No undecided leaf is accepted. $\blacksquare$

---

<a id="2_triangles/2_arithmetic::rem::replay"></a>`rem::replay` << [def::intervals](#2_triangles/2_arithmetic::def::intervals)

**Remark (Executable checks and overflow bounds).**
The small rational verifications in `local.py` and `angles.py` use arbitrary-precision exact integers and rationals. In `local.py`, ten alternating terms of $\arctan$ plus the next term at $1/5$ and $1/239$ certify $3.141592 < \pi < 3.141593$ via Machin's identity $\pi = 16\arctan(1/5) - 4\arctan(1/239)$ (doubling $\arctan(1/5)$ twice gives tangent $120/119$, and subtracting $\arctan(1/239)$ gives tangent $1$ in $(0, \pi/2)$).

The larger box and edge subdivisions use the C++20 implementation in `interval.hpp`, where fixed-point endpoints are stored in signed $64$-bit integers and intermediate products before rescaling use signed $128$-bit integers. Geometric interval operations enforce an explicit magnitude ceiling of $2^{61}$ on every stored endpoint, preventing $64$-bit overflow in additions and leaving ample headroom for outward rescaling; square roots are verified by integer squaring of consecutive candidates.

In the internal arctangent series at rational knots $a / b$ with $0 \le 2a \le b \le 2048$ and $b > 0$, each power step has intermediate numerator bounded by $(2^{55} + 1) 2^{20} < 2^{76}$, well inside signed $128$-bit range.

In the Bellman--Ford potential checks (at most $243 \cdot 2187$ updates, arc weight magnitude at most $5$) and min-plus matrix products (word length at most $25$, total cost magnitude at most $60$) at scale $10^{10}$, every finite entry remains far below the sentinel value $2^{58}$ representing $+\infty$ and well within signed $64$-bit range. Likewise, the shared-edge verifier asserts that each individual payment bound is strictly below $2^{58}$, so every four-payment sum remains strictly below $2^{60}$. Floating-point values are used solely for diagnostic display.

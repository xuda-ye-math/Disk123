---
namespace: 2_triangles/3_short
imports:
  - 1_excess.md
  - 2_arithmetic.md
---

# The short sides

Throughout this module, retain the triangle parameters and excess $E$<sup>[triangle](1_excess.md#2_triangles/1_excess::def::triangle), [excess](1_excess.md#2_triangles/1_excess::def::excess)</sup>, and restrict all three edge gaps $(h_{ij}, h_{jk}, h_{ki})$ to the short-gap cube $[0, 3/5]^3$. Lowercase subscripts denote partial derivatives with respect to side lengths $x, y, z$, while uppercase subscripts denote partial derivatives with respect to squared side lengths $X, Y, Z$.

---

<a id="2_triangles/3_short::lem::derivatives"></a>`lem::derivatives` << [2_triangles/1_excess::def::triangle](1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::excess](1_excess.md#2_triangles/1_excess::def::excess)

**Lemma (Derivatives of the excess).**
Put $X = x^2$, $Y = y^2$, $Z = z^2$, and define

$$
\mathcal{N} = DX(Y + Z - X) + (i^2 + j^2 - 2k^2)X + (i^2 - j^2)(Y - Z).
$$

Then the first and second partial derivatives of $E$ with respect to the side lengths satisfy

$$
\begin{aligned}
E_x &= \frac{\mathcal{N}}{8Ax}, \\
E_{xy} &= \frac{y}{64 x A^3}\bigl(16 A^2 \mathcal{N}_Y - \mathcal{N}(X + Z - Y)\bigr), \\
E_{xx} &= \frac{8 A^2 (2X \mathcal{N}_X - \mathcal{N}) - \mathcal{N} X(Y + Z - X)}{64 x^2 A^3}.
\end{aligned}
$$

**Proof.**

Differentiating Heron's identity $16 A^2 = 4YZ - (Y + Z - X)^2$ with respect to $x$ gives $32 A A_x = 4x(Y + Z - X)$, hence $A_x = x(Y + Z - X) / (8A)$. Differentiating the law of cosines and applying $2A = xz \sin\theta_i = xy \sin\theta_j = yz \sin\theta_k$ yields

$$
(\theta_k)_x = \frac{x}{2A}, \qquad
(\theta_i)_x = -\frac{X + Y - Z}{4xA}, \qquad
(\theta_j)_x = -\frac{X + Z - Y}{4xA}.
$$

Substituting these four derivatives into $E_x = D A_x - \frac{1}{2}\bigl(i^2(\theta_i)_x + j^2(\theta_j)_x + k^2(\theta_k)_x\bigr)$ gives $E_x = \mathcal{N} / (8Ax)$. Applying the quotient rule in $y$ with $\mathcal{N}_y = 2y \mathcal{N}_Y$ and $A_y = y(X + Z - Y) / (8A)$, and in $x$ with $\mathcal{N}_x = 2x \mathcal{N}_X$, clears the common denominators to yield the formulas for $E_{xy}$ and $E_{xx}$. $\blacksquare$

---

<a id="2_triangles/3_short::lem::curvature"></a>`lem::curvature` << [2_triangles/1_excess::def::triangle](1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::excess](1_excess.md#2_triangles/1_excess::def::excess)

**Lemma (Signs of the second derivatives).**
Throughout the short-gap cube $[0, 3/5]^3$, every mixed second partial derivative of $E$ with respect to two distinct gaps is nonnegative. Along each coordinate axis of $[0, 3/5]^3$ (with the other two gaps equal to zero), the pure second partial derivative of $E$ in the varying gap is nonpositive.

**Proof.**

It suffices to verify $E_{xy} \ge 0$ on $[0, 3/5]^3$ and $E_{xx} \le 0$ along the $h_{ij}$-axis for all $27$ ordered triples $(i, j, k) \in \{1, 2, 3\}^3$, using [derivatives](#2_triangles/3_short::lem::derivatives). By [elementary](2_arithmetic.md#2_triangles/2_arithmetic::lem::elementary), $9/10 \le D \le 1$.

1. **Mixed second derivative.**
   In $E_{xy}$, expanding $16 A^2 \mathcal{N}_Y - \mathcal{N}(X + Z - Y)$ and dividing by $2X > 0$ yields

   <a id="2_triangles/3_short::eq::mixed"></a>`eq::mixed`
   $$
   DZ(X + Y - Z) + (k^2 - i^2)(X - Y) + (i^2 + k^2 - 2j^2)Z.
   $$

   The coefficients of $X$ and $Y$ in [mixed](#2_triangles/3_short::eq::mixed) are $DZ + (k^2 - i^2)$ and $DZ - (k^2 - i^2)$. Both are strictly positive, since $Z \ge (i + k)^2$ and $D \ge 9/10$ imply

   $$
   DZ - |k^2 - i^2| \ge (i + k)\Bigl(\frac{9}{10}(i + k) - |k - i|\Bigr) > 0.
   $$

   Consequently, [mixed](#2_triangles/3_short::eq::mixed) decreases when we replace $X$ and $Y$ by their minimum values $(i + j)^2$ and $(j + k)^2$. The resulting expression is concave in $Z$ (leading term $-D Z^2$) and affine in $D$. Evaluating it at the four corners $Z \in \{(i + k)^2, (i + k + 3/5)^2\}$ and $D \in \{9/10, 1\}$ across all $27$ ordered triples yields $108$ rational numbers whose minimum is $47151 / 6250 > 0$. Thus $E_{xy} > 0$ throughout $[0, 3/5]^3$.

2. **Pure second derivative on an axis.**
   Along the $x$-axis, put $Y = (j + k)^2$, $Z = (k + i)^2$, and $X = (i + j)^2 + t$, where $0 \le t \le (6 + 3/5)^2 - 6^2 < 8$. Substituting $16 A^2 = 4YZ - (Y + Z - X)^2$, twice the numerator of $E_{xx}$ in [derivatives](#2_triangles/3_short::lem::derivatives) expands as a quartic polynomial in $t$,

   $$
   c_0 + c_1 t + c_2 t^2 + c_3 t^3 + D t^4,
   $$

   whose coefficients $c_0, c_1, c_2, c_3$ depend affinely on $D$. Letting $p(t)$ denote the cubic part obtained by subtracting $D t^4$, the exact coefficients are recovered by finite differences:

   $$
   \begin{aligned}
   c_0 &= p(0), & c_2 &= \frac{p(1) + p(-1)}{2} - c_0, \\
   c_3 &= \frac{p(2) - p(-2) - 2p(1) + 2p(-1)}{12}, & c_1 &= \frac{p(1) - p(-1)}{2} - c_3.
   \end{aligned}
   $$

   Because $D t^4 \le 64 t^2$ for $t \in [0, 8]$ and $D \le 1$, the quartic is bounded above by $c_0 + c_1 t + (c_2 + 64 + c_3 t) t^2$. Evaluating $c_0, c_1, c_2 + 64, c_2 + 64 + 8 c_3$ at both $D = 9/10$ and $D = 1$ across all $27$ ordered triples (in `local.py`) gives a maximum of $-336/5 < 0$.

   By affinity in $D$ and $t$, we have $c_0 < 0$ while the remaining terms $c_1 t$ and $(c_2 + 64 + c_3 t) t^2$ are nonpositive on $[0, 8]$, so the numerator is strictly negative and $E_{xx} < 0$ throughout $[0, 8]$. $\blacksquare$

---

<a id="2_triangles/3_short::lem::knots"></a>`lem::knots` << [2_triangles/1_excess::def::triangle](1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::excess](1_excess.md#2_triangles/1_excess::def::excess), [2_triangles/1_excess::def::profiles](1_excess.md#2_triangles/1_excess::def::profiles)

**Lemma (One varying side).**
When $h_{jk} = h_{ki} = 0$ and $h_{ij} = m / 20$ ($0 \le m \le 12$), every ordered triple $(i, j, k) \in \{1, 2, 3\}^3$ satisfies

$$
E(T) - E_0(T) \ge f_{ij;k}(h_{ij}).
$$

**Proof.**

At $m = 0$, both sides vanish identically. For each of the $27$ ordered triples and each $m \in \{1, \dots, 12\}$, write the scaled integer side lengths $s_1 = 20(i + j) + m$, $s_2 = 20(j + k)$, and $s_3 = 20(k + i)$. Heron's formula gives

$$
A = \frac{\sqrt{(s_1 + s_2 + s_3)(-s_1 + s_2 + s_3)(s_1 - s_2 + s_3)(s_1 + s_2 - s_3)}}{1600},
$$

which is bracketed between consecutive multiples of $10^{-6}$ by integer squaring. Each interior angle has an exact rational cosine (for instance $(s_2^2 + s_3^2 - s_1^2) / (2 s_2 s_3)$ opposite $s_1$) and is bracketed between endpoints on the $10^{-6}$ grid (interval width at most $2 \cdot 10^{-6}$) via the rational cosine tests $\mathrm{cs}_7(l) \ge r \ge \mathrm{cs}_6(u)$ of [sectors](2_arithmetic.md#2_triangles/2_arithmetic::lem::sectors).

Combining these area and angle brackets with $3.141592 < \pi < 3.141593$ from [replay](2_arithmetic.md#2_triangles/2_arithmetic::rem::replay) yields certified lower and upper enclosures for both $E(T)$ (at $m \ge 1$) and $E_0(T)$ (at $m = 0$). Using the lower bound for $E(T)$ and the upper bound for $E_0(T)$ across all $27 \cdot 12 = 324$ comparisons checked in `local.py`, the minimum certified margin $E(T) - E_0(T) - f_{ij;k}(m/20)$ is

$$
\frac{2395631651}{24000000000000} > 0,
$$

establishing the inequality at all $13$ knots. $\blacksquare$

---

<a id="2_triangles/3_short::prop::short_bound"></a>`prop::short_bound` << [2_triangles/1_excess::def::triangle](1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::supported](1_excess.md#2_triangles/1_excess::def::supported), [2_triangles/1_excess::def::excess](1_excess.md#2_triangles/1_excess::def::excess), [2_triangles/1_excess::def::profiles](1_excess.md#2_triangles/1_excess::def::profiles)

**Proposition (Excess for short sides).**
Every triangle whose three gaps lie in $[0, 3/5]$ satisfies $E(T) - E_0(T) \ge \Phi(T)$, independently of its signed heights.

**Proof.**

Because every height coefficient $\eta_{ij}$ vanishes identically on $[0, 3/5]$<sup>[profiles](1_excess.md#2_triangles/1_excess::def::profiles)</sup>, the claimed inequality reduces to

$$
E(T) - E_0(T) \ge f_{ij;k}(h_{ij}) + f_{jk;i}(h_{jk}) + f_{ki;j}(h_{ki}).
$$

By [curvature](#2_triangles/3_short::lem::curvature), the restriction of $E$ to the $h_{ij}$-axis is concave on $[0, 3/5]$, so it lies above the chords joining its consecutive knot values at $h = m/20$ ($0 \le m \le 12$). The certified knot margins of [knots](#2_triangles/3_short::lem::knots) place each chord above the corresponding linear segment of $E_0(T) + f_{ij;k}(h_{ij})$, proving the one-axis bound $E(h_{ij}, 0, 0) - E_0(T) \ge f_{ij;k}(h_{ij})$ across $[0, 3/5]$ (and symmetrically on the other two axes).

Now start from the tight triangle $(0, 0, 0)$ and increase the three gaps sequentially: first $h_{ij}$, then $h_{jk}$, and finally $h_{ki}$. During the second stage, integrating $E_{xy} \ge 0$ from [curvature](#2_triangles/3_short::lem::curvature) shows that the partial derivative $E_y$ at $(h_{ij}, s, 0)$ is at least its value along the $y$-axis $(0, s, 0)$ for every $s \in [0, h_{jk}]$, so the increment in $E$ is at least $E(0, h_{jk}, 0) - E_0(T) \ge f_{jk;i}(h_{jk})$.

During the third stage, integrating $E_{xz} \ge 0$ and $E_{yz} \ge 0$ shows likewise that $E_z$ at $(h_{ij}, h_{jk}, s)$ is at least its value at $(0, 0, s)$, giving an increment of at least $f_{ki;j}(h_{ki})$. Summing the three increments yields the proposition. $\blacksquare$

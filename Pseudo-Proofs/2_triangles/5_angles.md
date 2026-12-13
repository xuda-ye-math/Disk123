---
namespace: 2_triangles/5_angles
imports:
  - 1_excess.md
  - 4_side_bound.md
---

# The effects of a gap on angles

Consider an ordered triangle<sup>[triangle](1_excess.md#2_triangles/1_excess::def::triangle)</sup> of corner radii $i, j, k \in \{1, 2, 3\}$ with side lengths $x, y, z$ along sides $ij, jk, ki$ (opposite corners $k, i, j$, respectively). Write $\theta(x, y, z)$ for the interior angle at vertex $i$, and put $x_0 = i + j$, $y_0 = j + k$, and $z_0 = k + i$ for the tight side lengths.

---

<a id="2_triangles/5_angles::def::responses"></a>`def::responses` << [2_triangles/1_excess::def::triangle](1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::floors](1_excess.md#2_triangles/1_excess::def::floors)

**Definition (One-side angle changes).**
In the triangle with side lengths $(x_0 + h, y_0, z_0)$ for $h \in [0, 2)$, let $t(h)$ and $u(h)$ denote the interior angles at vertices $i$ and $k$, respectively, taking continuous one-sided limits at $h = 2$. Writing $[a]_+ = \max(0, a)$, define the endpoint responses $\rho^\pm_{ij;k}$ and the opposite-vertex response $\vartheta_{ij;k}$ on $[0, 2]$ by

$$
\begin{aligned}
\rho^-_{ij;k}(h) &= \bigl[t(0) - \max\bigl(t(h), c_i(j, k)\bigr)\bigr]_+, \\
\rho^+_{ij;k}(h) &=
\begin{cases}
t\bigl(\min(h, \sqrt{20} - 4)\bigr) - t(0), & \text{if } (i, j, k) = (3, 1, 3), \\
0, & \text{otherwise},
\end{cases} \\
\vartheta_{ij;k}(h) &= \min\bigl(u(h), \pi - c_i(j, k) - c_j(i, k)\bigr) - u(0).
\end{aligned}
$$

The first subscript of $\rho^\pm_{ij;k}$ identifies the endpoint whose angle is observed, whereas $\vartheta_{ij;k}$ measures the angle at the opposite vertex $k$ and is symmetric in $i$ and $j$.

---

<a id="2_triangles/5_angles::lem::monotone"></a>`lem::monotone` << [2_triangles/1_excess::def::triangle](1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::floors](1_excess.md#2_triangles/1_excess::def::floors), [def::responses](#2_triangles/5_angles::def::responses)

**Lemma (Signs and monotonicity).**
The three response functions $\rho^-_{ij;k}$, $\rho^+_{ij;k}$, and $\vartheta_{ij;k}$ vanish at $h = 0$ and are nonnegative and nondecreasing on $[0, 2]$.

**Proof.**

Differentiating the law of cosines inside the open gap range yields the angle derivatives

<a id="2_triangles/5_angles::eq::slopes"></a>`eq::slopes`
$$
\theta_y = \frac{y}{2A}, \qquad \theta_x = -\frac{x^2 + y^2 - z^2}{4xA}.
$$

In particular, $u(h)$ is strictly increasing on $[0, 2)$. By [angle_floor](4_side_bound.md#2_triangles/4_side_bound::lem::angle_floor) applied to the tight triangle, $u(0) \le \pi - c_i(j, k) - c_j(i, k)$, so the truncation cap in $\vartheta_{ij;k}$ lies at or above $u(0)$; hence $\vartheta_{ij;k}$ vanishes at $0$ and is nonnegative and nondecreasing.

By [slopes](#2_triangles/5_angles::eq::slopes), $t(h)$ either decreases monotonically on $[0, 2)$ or increases strictly up to a unique maximum and decreases thereafter. An initial strict increase requires $x_0^2 + y_0^2 < z_0^2$, that is,

$$
(i + j)^2 + (j + k)^2 < (i + k)^2, \qquad \text{equivalently} \qquad j(i + j + k) < ik.
$$

This fails whenever $j \ge 2$ (since $2(i + 2 + k) > ik$ for $i, k \in \{1, 2, 3\}$), and for $j = 1$ it reduces to $(i - 1)(k - 1) > 2$, which uniquely selects $(i, j, k) = (3, 1, 3)$. In that single case, $x_0 = y_0 = 4$ and $z_0 = 6$, so $t(h)$ achieves its maximum at $x_0 + h = \sqrt{36 - 16} = \sqrt{20}$, where $\rho^+_{31;3}$ is truncated, and $\rho^-_{31;3}$ becomes positive only along the subsequent decreasing branch (capped by $c_i(j, k)$).

Finally, because all side lengths remain positive at $h = 2$, the law of cosines gives continuous one-sided limits for $t(h)$ and $u(h)$ at $h = 2$ even if the triangle degenerates. $\blacksquare$

---

<a id="2_triangles/5_angles::lem::angle_change"></a>`lem::angle_change` << [2_triangles/1_excess::def::triangle](1_excess.md#2_triangles/1_excess::def::triangle), [2_triangles/1_excess::def::supported](1_excess.md#2_triangles/1_excess::def::supported), [2_triangles/1_excess::def::floors](1_excess.md#2_triangles/1_excess::def::floors), [def::responses](#2_triangles/5_angles::def::responses)

**Lemma (Simultaneous changes of all sides).**
At vertex $i$ of any supported triangle $T$,

$$
\begin{aligned}
\theta_i^0 - \theta_i &\le \rho^-_{ij;k}(h_{ij}) + \rho^-_{ik;j}(h_{ki}), \\
\theta_i - \theta_i^0 &\le \vartheta_{jk;i}(h_{jk}) + \rho^+_{ij;k}(h_{ij}) + \rho^+_{ik;j}(h_{ki}).
\end{aligned}
$$

**Proof.**

1. **Angle decrease.**
   Restore the opposite side $y$ to $y_0$; by [slopes](#2_triangles/5_angles::eq::slopes) this can only decrease $\theta$, and every triangle in the rectangle $[x_0, x] \times \{y_0\} \times [z_0, z]$ remains nondegenerate. Differentiating $\theta_x$ in [slopes](#2_triangles/5_angles::eq::slopes) with respect to $z$ at fixed $y = y_0$ gives

   $$
   \theta_{xz} = \frac{z}{2xA} + \frac{z(x^2 + y^2 - z^2)^2}{32 x A^3} > 0.
   $$

   Integrating $\theta_{xz} > 0$ over $[x_0, x] \times [z_0, z]$ at $y = y_0$ yields

   $$
   \theta(x, y_0, z) \ge \theta(x, y_0, z_0) + \theta(x_0, y_0, z) - \theta_i^0,
   $$

   so the decrease $\theta_i^0 - \theta(x, y, z)$ is at most the sum of the two nonnegative single-side decreases $[\theta_i^0 - \theta(x, y_0, z_0)]_+ + [\theta_i^0 - \theta(x_0, y_0, z)]_+$. By [angle_floor](4_side_bound.md#2_triangles/4_side_bound::lem::angle_floor), the total decrease is also at most $\delta_{\max} = \theta_i^0 - c_i(j, k) \ge 0$. Applying $\min(a_1 + a_2, \delta_{\max}) \le \min(a_1, \delta_{\max}) + \min(a_2, \delta_{\max})$ for $a_1, a_2 \ge 0$ truncates each summand at $\delta_{\max}$, yielding the two $\rho^-$ terms.

2. **Angle increase.**
   Hold $y$ fixed and rescale both adjacent sides $x, z$ by $\max(x_0 / x, z_0 / z) \le 1$. The rescaled sides remain in the gap box $[x_0, x] \times \{y\} \times [z_0, z]$ (hence nondegenerate), restore at least one adjacent side to its tight length, and cannot decrease $\theta$ because scaling both adjacent sides down has the same effect in the law of cosines as scaling the opposite side up.

   Suppose $z$ is restored to $z_0$, leaving $x' \in [x_0, x]$. By [slopes](#2_triangles/5_angles::eq::slopes), $s \mapsto \theta(s, y, z_0)$ on $[x_0, x']$ attains its maximum at $x_0$ unless $x_0^2 + y^2 < z_0^2$.

   Because $y \ge y_0$, the condition $x_0^2 + y^2 < z_0^2$ implies $x_0^2 + y_0^2 < z_0^2$, which by [monotone](#2_triangles/5_angles::lem::monotone) holds exclusively for $(i, j, k) = (3, 1, 3)$, where $x_0 = y_0 = 4$, $z_0 = 6$, and therefore $x_0 < \sqrt{z_0^2 - y^2} \le \sqrt{20}$. In that case, the maximum on $[x_0, x']$ is attained at

   $$
   s_* = \min\bigl(x', \sqrt{z_0^2 - y^2}\bigr).
   $$

   On the rectangle $[x_0, s_*] \times [y_0, y]$, the area of the triangle with sides $(s, t, z_0)$ increases in $s$ because $A_s = s(t^2 + z_0^2 - s^2) / (8A) > 0$, so $(\theta_t)_s = -(t / (2 A^2)) A_s < 0$ by [slopes](#2_triangles/5_angles::eq::slopes). Thus the gain $\theta(s_*, t, z_0) - \theta(x_0, t, z_0)$ is nonincreasing in $t$. Evaluating at $t = y_0$ and using $s_* \le \min(x, \sqrt{20})$ bounds this gain by $\rho^+_{ij;k}(h_{ij})$. The case in which $x$ is restored to $x_0$ is symmetric. Combining the single-side opposite increase with the two nonnegative endpoint terms yields

   $$
   \theta_i - \theta_i^0 \le \bigl(\theta(x_0, y, z_0) - \theta_i^0\bigr) + \rho^+_{ij;k}(h_{ij}) + \rho^+_{ik;j}(h_{ki}).
   $$

   Finally, [angle_floor](4_side_bound.md#2_triangles/4_side_bound::lem::angle_floor) at vertices $j$ and $k$ bounds the total increase $\theta_i - \theta_i^0$ by $\pi - c_j(i, k) - c_k(i, j) - \theta_i^0$, so truncating the first summand at this cap preserves the inequality and produces $\vartheta_{jk;i}(h_{jk})$. $\blacksquare$

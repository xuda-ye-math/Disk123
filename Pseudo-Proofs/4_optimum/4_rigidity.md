---
namespace: 4_optimum/4_rigidity
imports:
  - 3_contacts.md
  - ../1_plane/1_packing.md
  - ../1_plane/2_strips.md
  - 1_density.md
  - 2_stability.md
---

# Classification of periodic equality

Working in a perfect packing<sup>[perfect](3_contacts.md#4_optimum/3_contacts::def::perfect)</sup> equipped with its bond permutations $\mathcal{R}$ and $J$<sup>[bond](3_contacts.md#4_optimum/3_contacts::def::bond), [turn](3_contacts.md#4_optimum/3_contacts::def::turn)</sup>, we construct two commuting shift permutations that embed an entire row pattern directly into the packing, without any topological assumptions on the contact graph.

---

<a id="4_optimum/4_rigidity::def::moves"></a>`def::moves` << [4_optimum/3_contacts::def::bond](3_contacts.md#4_optimum/3_contacts::def::bond), [4_optimum/3_contacts::def::turn](3_contacts.md#4_optimum/3_contacts::def::turn)

**Definition (Two moves of a bond).**
Write $y(e) = x(\mathcal{R} e)$ for the left-turn displacement of a bond $e$, and define the two bond-shift permutations

$$
\mathcal{H} = \mathcal{R}^2 J, \qquad \mathcal{T} = \mathcal{R} J \mathcal{R}.
$$

---

<a id="4_optimum/4_rigidity::lem::commute"></a>`lem::commute` << [4_optimum/3_contacts::def::perfect](3_contacts.md#4_optimum/3_contacts::def::perfect), [4_optimum/3_contacts::def::bond](3_contacts.md#4_optimum/3_contacts::def::bond), [def::moves](#4_optimum/4_rigidity::def::moves)

**Lemma (Independent coordinate steps).**
The permutations $\mathcal{H}$ and $\mathcal{T}$ commute and satisfy

$$
\begin{aligned}
a(\mathcal{H} e) &= a(e) + x(e), & a(\mathcal{T} e) &= a(e) + y(e), \\
x(\mathcal{T} e) &= x(e), & y(\mathcal{H} e) &= y(e).
\end{aligned}
$$

**Proof.**

Both $\mathcal{H}$ and $\mathcal{T}$ are permutations by [turns](3_contacts.md#4_optimum/3_contacts::lem::turns). Since $(\mathcal{R} J)^4 = 1$ implies $(\mathcal{R} J)^2 = (\mathcal{R} J)^{-2} = J \mathcal{R}^{-1} J \mathcal{R}^{-1}$ and $\mathcal{R}^{-1} = \mathcal{R}^3$, we obtain

$$
\mathcal{H} \mathcal{T} = \mathcal{R} (\mathcal{R} J)^2 \mathcal{R} = \mathcal{R} J \mathcal{R}^{-1} J = \mathcal{R} J \mathcal{R}^3 J = \mathcal{T} \mathcal{H}.
$$

The starting-center formulas follow directly from the definitions because $\mathcal{R}$ fixes the starting center while $J$ moves it to the endpoint. Applying $J$ to $\mathcal{R} e$ produces the bond from $a + y$ to $a$ with displacement $-y$; the rhombus of [tile](3_contacts.md#4_optimum/3_contacts::lem::tile) provides a bond of displacement $x$ starting at $a + y$, and since $[-y, x] = [x, y] = 24$, uniqueness forces $x(\mathcal{T} e) = x(e)$.

Comparing $a(\mathcal{H}\mathcal{T} e) = a(\mathcal{T}\mathcal{H} e)$ then yields $y(e) + x(\mathcal{T} e) = x(e) + y(\mathcal{H} e)$, proving $y(\mathcal{H} e) = y(e)$. $\blacksquare$

---

<a id="4_optimum/4_rigidity::lem::straight"></a>`lem::straight` << [4_optimum/3_contacts::def::perfect](3_contacts.md#4_optimum/3_contacts::def::perfect), [4_optimum/3_contacts::def::bond](3_contacts.md#4_optimum/3_contacts::def::bond), [def::moves](#4_optimum/4_rigidity::def::moves)

**Lemma (A constant direction).**
Every nonempty perfect packing contains a bond $e$ starting at a disk of radius $3$ such that

$$
x(\mathcal{H}^m e) = x(e) \qquad \text{for all } m \in \mathbb{Z}.
$$

**Proof.**

Because the packing is nonempty and perfect, it contains a good corner of type $123$ or $233$, and either type supplies a bond $e$ starting at a disk of radius $3$. Put $U_m = x(\mathcal{H}^m e)$ and $V_n = y(\mathcal{T}^n e)$ for $m, n \in \mathbb{Z}$. By [commute](#4_optimum/4_rigidity::lem::commute) (using invertibility for negative exponents), the bond $\mathcal{H}^m \mathcal{T}^n e$ and its left turn have displacements $U_m$ and $V_n$, so by [bond](3_contacts.md#4_optimum/3_contacts::def::bond),

$$
[U_m, V_n] = 24, \qquad \|U_m\| = \|V_n\| = 5 \qquad (m, n \in \mathbb{Z}).
$$

If all $U_m$ coincide, $e$ already satisfies the claim. Otherwise, pick $U_{m_1} \ne U_{m_2}$; they cannot be negatives of each other since both have determinant $+24$ with $V_0$, so $U_{m_1}$ and $U_{m_2}$ are linearly independent. The two linear equations $[U_{m_1}, V_n] = [U_{m_2}, V_n] = 24$ then determine $V_n$ uniquely, forcing $V_n = V_0$ for all $n \in \mathbb{Z}$.

Replacing $e$ by $\mathcal{R} e$ preserves the radius-$3$ starting center, and since $\mathcal{R} \mathcal{T} = \mathcal{R}^2 J \mathcal{R} = \mathcal{H} \mathcal{R}$, we obtain

$$
x(\mathcal{H}^m \mathcal{R} e) = x(\mathcal{R} \mathcal{T}^m e) = V_m = V_0 \qquad (m \in \mathbb{Z}),
$$

completing the proof. $\blacksquare$

---

<a id="4_optimum/4_rigidity::thm::embedding"></a>`thm::embedding` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [4_optimum/3_contacts::def::perfect](3_contacts.md#4_optimum/3_contacts::def::perfect), [1_plane/2_strips::def::rows](../1_plane/2_strips.md#1_plane/2_strips::def::rows)

**Theorem (Perfect packings are row patterns).**
Every nonempty perfect packing $P$ is a row pattern.

**Proof.**

Select $e$ by [straight](#4_optimum/4_rigidity::lem::straight) and apply a translation and rotation so that $a(e) = 0$ and $x(e) = (5, 0)$. Define the grid of centers $p_{m, n} = a(\mathcal{H}^m \mathcal{T}^n e)$ for $m, n \in \mathbb{Z}$. By [commute](#4_optimum/4_rigidity::lem::commute) and [bond](3_contacts.md#4_optimum/3_contacts::def::bond), there exists a two-sided sign sequence $\sigma = (\sigma_n)_{n \in \mathbb{Z}}$ with $\sigma_n \in \{-1, 1\}$ such that

$$
p_{m+1, n} - p_{m, n} = (5, 0), \qquad p_{m, n+1} - p_{m, n} = \Bigl(\frac{7}{5}\sigma_n,\; \frac{24}{5}\Bigr).
$$

Because every bond joins a radius-$2$ disk and a radius-$3$ disk, the center $p_{m, n}$ carries radius $3$ when $m + n$ is even and radius $2$ when $m + n$ is odd.

In fivefold coordinates, $p_{n, n}$ has coordinates $(o_n, 24n)$ with $o_0 = 0$ and $o_{n+1} - o_n = 25 + 7\sigma_n$; hence $p_{n+2m, n}$ and $p_{n+2m+1, n}$ match the radius-$3$ and radius-$2$ rows of [rows](../1_plane/2_strips.md#1_plane/2_strips::def::rows).

To recover the unit disks, fix any radius-$3$ center $p = p_{n+2m, n}$ on row $n$, and put $x = (5, 0)$ and $y = (\frac{7}{5}\sigma_n, \frac{24}{5})$. When $\sigma_n = 1$, the rhombus generated by the bond $\mathcal{H}^{n+2m}\mathcal{T}^n e$ from $p$ to $p + x$ has short diagonal connecting the radius-$2$ centers $p + x$ and $p + y$.

When $\sigma_n = -1$, consider instead the bond $\mathcal{H}^{n+2m-1}\mathcal{T}^n e$ from $p - x$ to $p$ (shifted one step left): its displacement is $+x$ and its left-turn displacement is $y$ by [commute](#4_optimum/4_rigidity::lem::commute), so the short diagonal of its rhombus connects the radius-$2$ centers $p - x$ and $p + y$. In either case, [tile](3_contacts.md#4_optimum/3_contacts::lem::tile) places a unit disk of $P$ at the midpoint of the short diagonal, at fivefold displacement $(16\sigma_n, 12)$ from $p$. This reproduces the radius-$1$ row of [rows](../1_plane/2_strips.md#1_plane/2_strips::def::rows).

Thus $P$ contains the entire row pattern determined by $\sigma$. By [full_rows](../1_plane/2_strips.md#1_plane/2_strips::lem::full_rows), no additional unit disk (and hence no disk of radius $1$, $2$, or $3$) can be inserted into a row pattern, so $P$ equals that row pattern. Undoing the rigid motion completes the proof. $\blacksquare$

---

<a id="4_optimum/4_rigidity::thm::periodic_iff"></a>`thm::periodic_iff` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::periods](../1_plane/1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density), [1_plane/2_strips::def::rows](../1_plane/2_strips.md#1_plane/2_strips::def::rows)

**Theorem (Doubly periodic equality).**
A doubly periodic packing attains upper density $D = 7\pi / 24$ (in moving square or round windows) if and only if, up to translation and rotation, it is a row pattern whose sign sequence $\sigma$ has a positive period.

**Proof.**

If a doubly periodic packing attains upper density $D > 0$, it is nonempty, hence perfect by [exact_contacts](3_contacts.md#4_optimum/3_contacts::thm::exact_contacts) and therefore a row pattern by [embedding](#4_optimum/4_rigidity::thm::embedding); double periodicity then forces its sign sequence to have a positive period by [translations](../1_plane/2_strips.md#1_plane/2_strips::prop::translations). Conversely, by [row_packing](../1_plane/2_strips.md#1_plane/2_strips::lem::row_packing), [row_density](../1_plane/2_strips.md#1_plane/2_strips::prop::row_density), and [translations](../1_plane/2_strips.md#1_plane/2_strips::prop::translations), every row pattern with a periodic sign sequence is a doubly periodic packing attaining density $D$ across all moving square and round windows. $\blacksquare$

---

<a id="4_optimum/4_rigidity::cor::least_areas"></a>`cor::least_areas` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::periods](../1_plane/1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density), [1_plane/2_strips::def::rows](../1_plane/2_strips.md#1_plane/2_strips::def::rows)

**Corollary (Spectrum of least period areas).**
If a doubly periodic maximizer is represented by a sign sequence of least positive period $p \ge 1$, then its period areas are precisely the positive integer multiples of the least period area $48p$. Every positive integer $p$ occurs, so the set of possible least period areas is $\{48p : p \in \mathbb{Z},\ p \ge 1\}$.

**Proof.**

Combine [periodic_iff](#4_optimum/4_rigidity::thm::periodic_iff) with [translations](../1_plane/2_strips.md#1_plane/2_strips::prop::translations); realization of every positive integer $p$ is given by [spectrum](../1_plane/2_strips.md#1_plane/2_strips::cor::spectrum). $\blacksquare$

---

<a id="4_optimum/4_rigidity::cor::strict_periodic"></a>`cor::strict_periodic` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::periods](../1_plane/1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density)

**Corollary (Strict periodic packings).**
Every doubly periodic strict packing has upper density strictly less than $D$.

**Proof.**

By [maximum](1_density.md#4_optimum/1_density::thm::maximum), its upper density is at most $D$. Attaining $D$ would force the packing to be nonempty and perfect by [exact_contacts](3_contacts.md#4_optimum/3_contacts::thm::exact_contacts), hence to contain mutually tangent disks, contradicting strict separation. $\blacksquare$

---

<a id="4_optimum/4_rigidity::rem::scope"></a>`rem::scope` << [1_plane/1_packing::def::packing](../1_plane/1_packing.md#1_plane/1_packing::def::packing), [1_plane/1_packing::def::periods](../1_plane/1_packing.md#1_plane/1_packing::def::periods), [1_plane/1_packing::def::saturation](../1_plane/1_packing.md#1_plane/1_packing::def::saturation), [1_plane/1_packing::def::density](../1_plane/1_packing.md#1_plane/1_packing::def::density), [1_plane/2_strips::def::rows](../1_plane/2_strips.md#1_plane/2_strips::def::rows)

**Remark (Other equality cases).**
Double periodicity in [periodic_iff](#4_optimum/4_rigidity::thm::periodic_iff) is essential. Deleting a single disk from any row pattern changes $|W \cap U(P)|$ by at most $9\pi$ in every window $W$, so the limiting density $D$ persists across all moving square and round windows by [row_density](../1_plane/2_strips.md#1_plane/2_strips::prop::row_density). Yet the deleted disk can be reinserted, contradicting saturation of every row pattern by [full_rows](../1_plane/2_strips.md#1_plane/2_strips::lem::full_rows). Without periodicity, fixed-origin square upper density and asymptotically optimal sequences of squares are characterized quantitatively by [criterion](2_stability.md#4_optimum/2_stability::thm::criterion).

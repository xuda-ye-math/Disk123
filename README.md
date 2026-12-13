# The Maximum Density of Disk Packings with Radii 1, 2, and 3

## Overview

Consider any packing of the Euclidean plane by closed disks whose radii are chosen independently from $\{1, 2, 3\}$ and whose interiors are pairwise disjoint, with no restriction on the proportions of the three sizes, no periodicity assumption, and no assumption that a density limit exists. This repository contains the paper and numerical supplement (`Paper/`), a self-contained modular [Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) exposition with a standalone C++20/Python finite-certificate verifier (`Pseudo-Proofs/`), and an unconditional Lean 4 formalization (`Lean/`) establishing:

- **Sharp Maximum Upper Density and Strict Separation:** The maximum upper density in arbitrary moving square or round windows is

  $$
  D = \frac{7\pi}{24} \approx 0.916297857297023\ldots
  $$

  The lower bound is attained by a $6 \times 8$ rectangular tile containing one disk of each radius (covered area $14\pi$ in area $48$), and more generally by an infinite family of row-shift packings parameterized by sign sequences $\sigma : \mathbb{Z} \to \{-1, +1\}$. The same value $D$ is attained as an ordinary limit in all moving square and round windows simultaneously, even when all three sizes are required to appear and all closed disks are pairwise disjoint (forbidding contacts).
- **Quantitative Stability, Frequencies, and the Binary $\{1, 3\}$ Gap:** Every saturated periodic completion on a square of side $L > 40$ satisfies

  $$
  \pi S + \frac{M + \Gamma}{10000} \le D L^2,
  $$

  where $S = \sum r_v^2$, $M$ counts faces of types other than $123$ and $233$, and $\Gamma$ sums edge-length gaps over unoriented edges. Along any sequence of large square or round windows whose covered fraction tends to $D$ (even with varying packings and moving centers), the number of centers of each radius per unit area tends to $1/48$. Omitting radius $2$ forces the upper density strictly below $D$, within the interval

  $$
  \frac{30\pi}{\sqrt{3}(1 + 3\sqrt{5})^2} \le D_{13} \le \frac{45000\pi}{45000\pi + 1} D < D.
  $$

- **Classification of Doubly Periodic Maximizers:** Up to rigid motion, a doubly periodic packing attains density $D$ if and only if it belongs to the row-shift family with a periodic sign sequence; its least period area is $48p$ for the minimal positive period $p \in \mathbb{Z}_{>0}$, and every positive integer $p$ occurs. No doubly periodic strict packing attains $D$, while deleting a single disk from a row pattern yields an optimal non-periodic packing outside the row family.

![Two optimal packings with contact edges between medium and large disks](Pseudo-Proofs/figures/compare-grid.png)

*Left: rectangular tiling (least period area $48$). Right: alternating row-shift tiling (least period area $96$). Blue, orange, and green correspond to radii $3$, $2$, and $1$. See also the [unannotated comparison figure](Pseudo-Proofs/figures/compare.png).*

The upper bound completes the interior disks of a large square into a saturated square-periodic packing (boundary loss at most $24L$), triangulates the centers via a perturbed power diagram with base weights $(r + 1)^2$, compares each triangle with its tight contact configuration, redistributes the tight excess across vertices, and bounds the combined payments of the four label-matched fans meeting every shared edge.

## Repository Structure

```text
Disk123/
├── README.md                          # Project overview (this file)
├── Paper/
│   ├── README.md                      # Paper typesetting and table-checking instructions
│   ├── main.tex                       # Main paper LaTeX source
│   ├── supplement.tex                 # Numerical supplement LaTeX source
│   ├── references.bib                 # BibTeX bibliography
│   ├── main.pdf                       # Compiled main paper PDF
│   ├── sections/                      # 8 section files + Appendix A (arithmetic.tex)
│   ├── supplement/                    # Numerical coefficient tables
│   ├── figures/                       # Standalone TikZ vector figure sources
│   └── check_tables.py                # Reconstructs and hashes tables from supplement/
├── Pseudo-Proofs/                     # Modular Pseudo Proofs exposition (16 modules + verifier)
│   ├── README.md                      # Module dependency DAG, file overview, and reading order
│   ├── 1_plane/                       # Packing conventions, row patterns, power diagram, exact area
│   ├── 2_triangles/                   # Triangle excess, interval arithmetic, short/long bounds, angles
│   ├── 3_fans/                        # Excess redistribution, cyclic words, matched four-fan edge law
│   ├── 4_optimum/                     # Stability, sharp density, frequencies, contacts, rigidity
│   ├── figures/                       # Packing visualizations (compare-grid.png, compare.png)
│   └── certificate/                   # Standalone C++20/Python finite-certificate verifier (run.sh)
└── Lean/                              # Standalone Lean 4 package disk123 (default target Certified)
    ├── README.md                      # Statements, conventions, module DAG, verification summary
    ├── lean-toolchain                 # leanprover/lean4:v4.34.1
    ├── lakefile.toml                  # Lake configuration (Mathlib v4.34.1)
    ├── lake-manifest.json             # Pinned Mathlib revision
    ├── verify.sh                      # Builds Certified and runs all 11 verification tests
    ├── Engine.lean, Engine/           # Fixed-point arithmetic, data tables, evaluators (11 files)
    ├── Disk123.lean, Disk123/         # Core geometric and analytic library (136 files)
    ├── Certified.lean, Certified/     # Public theorems and kernel-checked bridge (21 files)
    ├── Plans/                         # Kernel-checked finite proof plans (521 files)
    ├── Computed.lean, Computed/       # Optional native_decide experiment (excluded from Certified)
    ├── logs/FullBuild.log             # Full incremental Certified build log (4,233 jobs)
    ├── docs/correspondence.md         # 109-item anchor map from Pseudo-Proofs to Lean declarations
    ├── tests/                         # Statement, alignment, audit, correspondence, regression tests
    └── tools/                         # Data/plan generators and leanchecker replay script
```

## Building the Paper

From `Paper/` (see [`Paper/README.md`](Paper/README.md) for required LaTeX packages):

```bash
cd Paper
latexmk -pdf main.tex
latexmk -pdf supplement.tex
python3 check_tables.py
```

`check_tables.py` reconstructs both integer data arrays directly from the LaTeX tables in `Paper/supplement/`, verifies symmetries and SHA-256 digests, and compares them byte for byte with `Pseudo-Proofs/certificate/data/`.

## Pseudo Proofs

The directory [`Pseudo-Proofs/`](Pseudo-Proofs/README.md) provides a self-contained modular proof written in the **[Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs)** Markdown/KaTeX format, organized into a strictly acyclic 16-module DAG across four stages (`1_plane/`, `2_triangles/`, `3_fans/`, `4_optimum/`) with typed semantic anchors and explicit `<<` definition-dependency lists. Start with [`Pseudo-Proofs/README.md`](Pseudo-Proofs/README.md) for the dependency graph and reading order.

To run the standalone C++20/Python finite-certificate verifier:

```bash
bash Pseudo-Proofs/certificate/run.sh
```

(On systems without OpenMP, use `CXX=clang++ OPENMP=0 bash Pseudo-Proofs/certificate/run.sh`.)

## Verifying the Lean 4 Formalization

The standalone Lean 4 package [`Lean/`](Lean/README.md) (`disk123`, default target `Certified`; 689 `.lean` files, 106,827 lines across `Engine`, `Disk123`, `Certified`, and `Plans`) is built under Lean `v4.34.1` with Mathlib `v4.34.1` (full build log in [`Lean/logs/FullBuild.log`](Lean/logs/FullBuild.log)). Its Mathlib-only entry points [`Disk123.Certified.euclidean`](Lean/Certified.lean#L13) and [`Disk123.Certified.strict_limit`](Lean/Certified.lean#L24) establish both the general upper bound and attainment with no external oracle or solver assumption.

The verification script builds `Certified` and runs 11 checks, including kernel-environment dependency audits (`tests/Audit.lean` and `tests/Correspondence.lean`) that verify `Disk123.Certified.euclidean` individually — and each audited theorem group collectively — reaches all 521 proof-plan modules, contains no `isPartial` or `isUnsafe` declaration, does not import the optional `Computed` library, and depends strictly on Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

From the repository root (pass `--cache` on a fresh checkout without a Mathlib cache):

```bash
bash Lean/verify.sh
```

See [`Lean/README.md`](Lean/README.md) for the full theorem table, module architecture, `leanchecker` kernel replay commands, and regression tests.

---

# 平面上半径为 1、2、3 的圆盘堆积的最大密度

## 概述

令平面上每个闭圆盘的半径独立取自 $\{1, 2, 3\}$，内部两两不交，不预设三种半径的个数比例，也不假定周期性或密度极限存在。本仓库包含英文论文与数值附录（`Paper/`）、基于 [Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) 格式撰写的自包含模块化证明及独立 C++20/Python 有限证书核验程序（`Pseudo-Proofs/`），以及无条件 Lean 4 形式化证明（`Lean/`），建立如下结果：

- **精确最大上密度与严格分离可达性：** 在任意移动方形窗口或圆形窗口下，最大上密度为

  $$
  D = \frac{7\pi}{24} \approx 0.916297857297023\ldots
  $$

  下界可由宽 $8$、高 $6$ 的矩形周期排法直接给出（四角放半径 $3$ 的圆盘，中心放半径 $2$ 的圆盘，两条长边中点放半径 $1$ 的圆盘；每周期覆盖面积 $14\pi$、周期面积 $48$），更一般地由双向符号序列 $\sigma : \mathbb{Z} \to \{-1, +1\}$ 参数化的行移位无穷族给出。即便同时要求三种半径都出现、闭圆盘严格两两不交（禁止边界相切），且对任意移动中心均存在普通极限，同一密度 $D$ 仍可由单个堆积同时达到。
- **定量稳定性、极限频率与二元 $\{1, 3\}$ 间隙：** 边长 $L > 40$ 的任意饱和周期补全均满足

  $$
  \pi S + \frac{M + \Gamma}{10000} \le D L^2,
  $$

  其中 $S = \sum r_v^2$，$M$ 为类型不属于 $123, 233$ 的三角形数，$\Gamma$ 为各无向边长超出端点两半径之和的总量。沿任意面积趋于无穷且覆盖率趋于 $D$ 的方形或圆形窗口序列（允许堆积与窗口位置同时变化），每种半径的圆心数除以窗口面积均趋于 $1/48$。若仅允许半径 $1, 3$，其最大上密度 $D_{13}$ 严格小于 $D$，满足

  $$
  \frac{30\pi}{\sqrt{3}(1 + 3\sqrt{5})^2} \le D_{13} \le \frac{45000\pi}{45000\pi + 1} D < D.
  $$

- **双周期最优堆积的完整分类：** 在刚体运动下，双周期堆积达到密度 $D$ 当且仅当它属于具有周期符号序列的行移位族；若符号序列的最小正周期为 $p$，其最小周期面积恰为 $48p$，且每个正整数 $p$ 均可实现。不存在达到密度 $D$ 的双周期严格堆积；另一方面，从行排法中删去单个圆盘即可得到落在行族之外的非周期最优堆积。

![两种最优堆积及中、大圆盘的相切连线](Pseudo-Proofs/figures/compare-grid.png)

*左图：矩形排法（最小周期面积 $48$）。右图：交替行移位排法（最小周期面积 $96$）。蓝、橙、绿分别对应半径 $3, 2, 1$。另见[不画连线的对照图](Pseudo-Proofs/figures/compare.png)。*

上界证明先将大正方形内完整圆盘周期化并补入单位圆盘至饱和（边界损失至多 $24L$），以权重 $(r + 1)^2$ 作扰动幂图得到圆心三角剖分，将每个三角形与三边相切情形比较以控制边长增量，再在顶点周围重分配紧致余量，最后结合共享同一条边的四个邻域必须共用若干半径标签的相容条件完成边估计。

## 仓库结构

```text
Disk123/
├── README.md                          # 项目总览（本文件）
├── Paper/
│   ├── README.md                      # 论文编译与附表核验说明
│   ├── main.tex                       # 英文主稿 LaTeX 源码
│   ├── supplement.tex                 # 数值附录 LaTeX 源码
│   ├── references.bib                 # BibTeX 参考文献库
│   ├── main.pdf                       # 编译后的主稿 PDF
│   ├── sections/                      # 8 个章节文件 + 附录 A（arithmetic.tex）
│   ├── supplement/                    # 数值系数表
│   ├── figures/                       # 独立 TikZ 矢量图源码
│   └── check_tables.py                # 从 supplement/ 恢复并校验数据表哈希
├── Pseudo-Proofs/                     # Pseudo Proofs 模块化证明（16 个模块 + 有限证书）
│   ├── README.md                      # 模块依赖 DAG、文件总览与拓扑阅读顺序
│   ├── 1_plane/                       # 堆积约定、行构造、幂图与精确周期面积
│   ├── 2_triangles/                   # 三角形余量、区间算术、短/长边界与角变化
│   ├── 3_fans/                        # 余量重分配、外圈词与共边四邻域不等式
│   ├── 4_optimum/                     # 稳定性、最大密度、极限频率、接触与刚性分类
│   ├── figures/                       # 堆积可视化配图（compare-grid.png、compare.png）
│   └── certificate/                   # 独立 C++20/Python 有限证书核验程序（run.sh）
└── Lean/                              # 独立 Lean 4 库 disk123（默认目标 Certified）
    ├── README.md                      # 定理陈述、形式化约定、模块依赖图与核验摘要
    ├── lean-toolchain                 # leanprover/lean4:v4.34.1
    ├── lakefile.toml                  # Lake 项目配置（Mathlib v4.34.1）
    ├── lake-manifest.json             # 锁定的 Mathlib 版本
    ├── verify.sh                      # 编译 Certified 并运行全部 11 项核验脚本
    ├── Engine.lean, Engine/           # 定点整数算术、数据表与求值器（11 个文件）
    ├── Disk123.lean, Disk123/         # 核心几何与分析库（136 个文件）
    ├── Certified.lean, Certified/     # 公开定理与内核证书桥接（21 个文件）
    ├── Plans/                         # 内核验证的有限证明计划（521 个文件）
    ├── Computed.lean, Computed/       # 可选 native_decide 实验分支（不进入 Certified）
    ├── logs/FullBuild.log             # 完整增量构建日志（4,233 个任务）
    ├── docs/correspondence.md         # Pseudo-Proofs 109 个锚点到 Lean 声明的对照表
    ├── tests/                         # 陈述检查、对齐、公理审计、对照与回归测试
    └── tools/                         # 数据/计划生成脚本与 leanchecker 重放脚本
```

## 编译论文

在 `Paper/` 目录下运行（所需宏包见 [`Paper/README.md`](Paper/README.md)）：

```bash
cd Paper
latexmk -pdf main.tex
latexmk -pdf supplement.tex
python3 check_tables.py
```

`check_tables.py` 会直接从 `Paper/supplement/` 的 LaTeX 表格恢复两份整数数据数组，验证对称性与 SHA-256 摘要，并与 `Pseudo-Proofs/certificate/data/` 逐字节比对。

## Pseudo Proofs 结构化证明

[`Pseudo-Proofs/`](Pseudo-Proofs/README.md) 目录包含采用 **[Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs)** Markdown/KaTeX 规范撰写的完整自包含模块化证明。全证明分为四个阶段（`1_plane/`、`2_triangles/`、`3_fans/`、`4_optimum/`）共 16 个模块，构成严格无环的依赖有向无环图（DAG），提供类型化语义锚点与显式 `<<` 定义依赖链。模块依赖图与阅读顺序见 [`Pseudo-Proofs/README.md`](Pseudo-Proofs/README.md)。

运行独立的 C++20/Python 有限证书核验程序：

```bash
bash Pseudo-Proofs/certificate/run.sh
```

（无 OpenMP 环境可用 `CXX=clang++ OPENMP=0 bash Pseudo-Proofs/certificate/run.sh`。）

## 验证 Lean 4 形式化证明

独立 Lean 4 库 [`Lean/`](Lean/README.md)（`disk123`，默认目标 `Certified`；`Engine`、`Disk123`、`Certified` 与 `Plans` 合计 689 个 `.lean` 文件、106,827 行）使用 Lean `v4.34.1` 与 Mathlib `v4.34.1` 构建（完整构建日志见 [`Lean/logs/FullBuild.log`](Lean/logs/FullBuild.log)）。仅依赖 mathlib 标准概念的公开主定理 [`Disk123.Certified.euclidean`](Lean/Certified.lean#L13) 与 [`Disk123.Certified.strict_limit`](Lean/Certified.lean#L24) 同时确立一般上界与可达性，不依赖任何外部求解器或神谕假设。

核验脚本会编译 `Certified` 并运行全部 11 项检验，其中内核环境依赖审计（`tests/Audit.lean` 与 `tests/Correspondence.lean`）验证 `Disk123.Certified.euclidean` 单个主定理以及各组被审计定理的并集闭包均覆盖全部 521 个证明计划模块，不含 `isPartial` 或 `isUnsafe` 声明，不引入可选分支 `Computed`，且严格仅依赖 Lean 标准三公理 `propext`、`Classical.choice` 与 `Quot.sound`。

在项目根目录运行（首次在无 Mathlib 缓存的副本上可加 `--cache`）：

```bash
bash Lean/verify.sh
```

完整定理清单、模块架构图、`leanchecker` 内核重放命令与回归测试见 [`Lean/README.md`](Lean/README.md)。

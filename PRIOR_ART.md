# What the one-label result adds

Literature check on December 13, 2026 • [Manuscript](laminar.pdf) • [Formal statement](lean/Main.lean)

The question is whether a sum of differently wired networks can beat the **fractional cut-cover price** for one common label when the approximation has **both** a small relative Frobenius error and a possibly unbounded divisible error. The search below found no earlier proof of that combination. The individual ingredients have substantial precedents. Priority remains uncertain.

## What follows from earlier results

| Case | Reason |
| --- | --- |
| A single exact network | The rank of the diagonal on every cut forces a feasible cover. A rational optimal cover scales to a multigraph. [Vrana and Christandl, Theorem 1](https://arxiv.org/pdf/1603.03964#page=3) gives the matching asymptotic conversion rate in terms of edge connectivity. |
| The optimization problem | For metric costs and at least three sites, [Goemans and Bertsimas, Theorem 6](https://web.mit.edu/dbertsim/www/papers/ApproximationAlgorithms/Survivable%20networks,%20LP%20relaxations%20and%20the%20parsimonious%20property.pdf#page=9) identifies this LP value with half the Held–Karp bound. Uncrossing the cut dual is a standard optimization argument. |
| Exact sums | [Naslund, Lemma 11](https://arxiv.org/pdf/1701.04475#page=6) gives partition rank $d$ for a diagonal with $d$ nonzero entries. Charge each network to any cut whose crossing log dimension is at most its cost divided by $C_2$. Subadditivity of partition rank gives $R\ge d$ directly. |
| Only norm error | The noncrossing quantum functional argument below gives the full price. |
| Both errors, one network | [OpenAI, Arithmetic tensor geometry (ATG), Section 2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L475) gives rank at least $(1-o(1))d$ on every cut. This also suffices for a sum with a common capacity profile and subpolynomially many terms, by subtracting the logarithm of their count. |
| Both errors, varying networks, planar hull price | [ATG, Theorem 1.1 and Corollary 1.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L299) address products of shared indices. For one label the [direct sum rule](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L5620-L5640) already gives the sum inequality with the planar half-perimeter in the exponent's denominator. |

Here $R=\sum_j 2^{c_j/C_2}$. For variable wiring the summand with large rank can depend on the cut. [ATG discusses this obstruction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L561-L580). The paper picks one laminar family of cuts, assigns each summand to a cheap cut in that family, then tests the sum simultaneously.

## Why ordinary spectral points do much of the work

Normalize the dual weights to $\theta_A=y_A/C_2$. [Christandl, Vrana and Zuiddam, Lemma 3.2](https://arxiv.org/pdf/1709.07851#page=18) already use commutation on noncrossing bipartitions. [Vrana and Zuiddam, Lemma 6.7(ii) and Theorem 6.8](https://arxiv.org/pdf/2611.34664#page=48) give the full-space version and a spectral point bounded above by the weighted geometric mean of the flattening ranks. Taking a direct sum and mapping each block to the output gives $F^\theta(Z)\le R$. See also [Zhou, pp. 78–79](https://arxiv.org/pdf/2611.38525v3#page=79) for evaluation on wires and shared labels.

When $G=0$, the normalized approximant is close to the normalized diagonal. Every relevant marginal has entropy at least $\log_2 d-o(\log d)$ by [Audenaert's continuity bound](https://arxiv.org/abs/quant-ph/0610146), since the number of sites is fixed. The [upper versus lower comparison, Theorem 3.24](https://arxiv.org/pdf/1709.07851#page=25), then gives $F^\theta(Z)\ge d^{1-o(1)}$. The inequality suffices. [Botero et al., Theorem 3.1](https://arxiv.org/pdf/2604.18283#page=4) show why equality cannot generally be assumed.

For unbounded $G$, the nearby tensor is $Z+G$, while the network description controls $Z$. Ordinary spectral monotonicity alone supplies no comparison across that change. The manuscript uses a polynomial with integer coefficients, controlled size and high multiplicity to connect the two tensors. When the denominator is small, it instead extracts clean labels and uses a common-zero argument. With $E=0$, the latter argument works on all labels. Reducing arbitrary complex network factors modulo two would be unjustified.

## Can the Euclidean theorem recover the price by moving the sites?

On the square with its center, the tour and singleton cuts certify $C_2=(3+\sqrt2)/2$. The planar half-perimeter is $2$. For any Euclidean configuration $x$, [ATG's flat diagonal law](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L819-L827) evaluates the price by $\sqrt{2\pi}\,\mathbb E\max_i\langle g,x_i\rangle$ for a standard Gaussian $g$. The increment variances are squared distances. [Sudakov–Fernique comparison, Theorem 10.18](https://tropp.caltech.edu/notes/Tro21-Probability-High-LN-corr.pdf#page=94) shows that no relocation preserving or shortening every edge can raise this value, even in higher dimensions.

There is also a test for a family of such cost inequalities. Consider ten hypothetical capacity profiles, one per edge $e$, each placing $2/\ell_e$ on that edge alone. Each costs $2$. Under any Euclidean relocation let $\rho$ be the largest ratio of new to original length. The maximum relocated cost is $2\rho$. Scaling the preceding comparison gives relocated flat price at most $2\rho$. Thus these profiles pass every relocated leading-order maximum-cost inequality. They do **not** construct an approximation. This only distinguishes inequalities on costs and leaves open more elaborate deductions from ATG.

[Hexagon 2612.01168, Theorem A](https://hexagonmath.org/pdf/2612.01168v1#page=1) also examines the square with center. It measures sup-norm distance to tree metrics. The value $(\sqrt2-1)/2$ coincides numerically with the price gap here, but the objectives differ. Removing the center leaves the cited fitting distance unchanged while the broadcast price gap drops to zero.

## Scope of the search

The check covered OpenAI's December 11 [ATG source](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026), the related references above, and indexed results on arXiv, Hexagon and the wider web. Search terms included arithmetic tensor geometry, divisible error, modular approximation, GHZ distillation, weighted graph tensors, tree wire metrics, laminar and noncrossing quantum functionals, diagonal rigidity, restricted partition rank and fractional cut covers. Results were compared by hypotheses and by consequences, including the reductions above.

Other adjacent work includes [restricted partition rank for exact products of diagonals](https://hexagonmath.org/2611.01470v1) and [upper bounds for the asymptotic rank of weighted graph tensors](https://arxiv.org/abs/2610.34273). These address different transformations or different error assumptions. The manuscript's number-field corollary assumes specified approximants of small cut ranks. It does not cover the general spectral certificates in [ATG Section 16](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L5560-L5615).

Recent preprints may be unindexed, change after this check, or contain equivalent results under different terminology. The search and the separate AI review provide no human referee endorsement. The main lower bound has its own Lean proof and does not assume ATG.

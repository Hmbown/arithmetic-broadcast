# Checking the formal proof

[Theorem statement](lean/Main.lean) · [Network model](lean/Wires.lean) · [Square example](lean/SquareRate.lean) · [Source hashes](lean/SHA256SUMS)

## Reproduce the check

Use Bash, Python 3.9 or later with its standard library, Git and a Lean installation with Lake. The [Lean toolchain](lean-toolchain) pins Lean 4.34.1. The [Lake manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and its dependencies. With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
bash lean/check.sh
```

Lake provides the dependency environment. [The runner](lean/check.py) compiles all 48 local modules into a fresh temporary directory in dependency order, treats Lean warnings as errors, and runs `leanchecker -v` on each module against its imports. It checks the exact axiom reports for both concluding theorems and prints the SHA-256 digests of the sources. The temporary build is removed on exit. Use `JOBS=1 bash lean/check.sh` on memory-constrained machines. The default is two concurrent processes.

If a compatible Mathlib installation is already built, you can set `MATHLIB_PATH` to the absolute search path printed by `lake env printenv LEAN_PATH` in that environment. The runner will use it directly. Ensure that the toolchain and all dependency revisions match the manifest. To compare the local source bytes with the release record, run `shasum -a 256 -c lean/SHA256SUMS` or `sha256sum -c lean/SHA256SUMS` from the repository root.

## What is formalized

[ArithmeticBroadcast.arithmetic_broadcast](lean/Main.lean) proves the two lower bounds of Theorem 1 for one common label. It first obtains a strictly positive attained minimum fractional wire-cover price $C$ depending only on the site costs. For every sequence satisfying the approximation assumptions and every $\delta>0$, eventually

$$
\log\left(\sum_j \exp(c_j/C)\right) \ge (1-\delta)\log d.
$$

For a positive number $s$ of summands with $\log s/\log d\to0$, it also produces a maximizing summand and proves

$$
\max_j c_j \ge (1-\delta) C\log d.
$$

[Square](lean/Square.lean) verifies the exact fractional cover optimum $(3+\sqrt{2})/2$ for the distance table of the four unit-square corners and their center. [ArithmeticBroadcast.square_rate](lean/SquareRate.lean) applies the second lower bound at that price.

The formal proof covers the lower bounds. The exact coding construction, the sharper finite small-denominator estimate in the paper, the stronger large-modulus corollary and the number-field application are outside its scope.

## Comparing the paper with Lean

| Paper | Lean |
| --- | --- |
| At least two terminals | One distinguished root and a nonempty finite type of other sites, encoded as `Option K`. |
| Metric lengths | Nonnegative costs on all pairs and positive costs between distinct sites. The lower bound also holds without symmetry or the triangle inequality. |
| Minimum fractional cover | [IsWirePrice](lean/LP.lean) requires an optimizer, feasibility and minimality. Every nonempty cut excluding the root must have load at least one. For a metric, reversing an edge preserves incidence and cost, so the two directed capacities can be added. |
| Different networks in the sum | [Scheme](lean/Wires.lean) uses a common edge list within each instance. Take the union with parallel copies and give unused edges dimension one. Local factors depend only on incident indices. [wireOutput](lean/Network.lean) contracts all wire indices. |
| $Z$ and $G$ | Fields `z` and `g` store $2^b Z$ and $G/2^q$ over the integers. The field `integral` identifies the first with the scaled sum of network outputs. Individual factors may be complex. |
| $\mathcal D=Z+G+E$ | The stored error is $E_{\rm Lean}=-2^b E$. Thus $2^b\mathcal D+E_{\rm Lean}=z+2^{b+q}g$. The norm hypothesis scales by the same factor. |
| Binary logarithms | Lean uses natural logarithms. With $c_{\rm nat}=(\ln 2)c_{\rm bits}$, one has $\exp(c_{\rm nat}/C)=2^{c_{\rm bits}/C}$. |
| $d^{1-o(1)}$ | The eventual inequality above holds for every positive loss fraction. The two precision cases can alternate throughout the sequence. |

## Proof structure

1. [Dual attainment](lean/DualOpt.lean), [separation](lean/Cover.lean) and [uncrossing](lean/LaminarDual.lean) give the required price on a family of nested or disjoint cuts. [Charging](lean/Charge.lean) and [grouping](lean/GroupRanks.lean) assign each network to one cut.
2. For [large modulus](lean/Large.lean), [Projector](lean/Projector.lean) constructs the central permutation coefficients using the regular representation. [Energy](lean/Energy.lean) proves the trace identity. [LocalTest](lean/LocalTest.lean) applies it to compressed words on the actual grid. [Height](lean/Height.lean) uses integer ceiling logarithms.
3. For [small denominators](lean/Small.lean), coloring and deletion retain at least $d/(2\cdot4^b)$ labels for $\epsilon\le1/2$. This suffices for the rate. [Contraction](lean/Contraction.lean) uses Krull's height theorem and the Nullstellensatz. [Valuation](lean/Valuation.lean) supplies the contradiction over a valuation ring above two.
4. [Finite](lean/Finite.lean) combines the cases. [Asymptotic](lean/Asymptotic.lean) shows that their logarithmic loss is negligible. [Broadcast](lean/Broadcast.lean) applies this to the actual scheme. [Main](lean/Main.lean) supplies the optimal price.

## Verification record

On December 13, 2026, Lean 4.34.1 on macOS arm64 compiled all 48 local modules from source using the pinned dependency cache. All 48 passed kernel replay against their imports. The [recorded hashes](lean/SHA256SUMS) match the files used in that run. All 81 printed axiom reports listed the same three standard Lean axioms, including the two principal results.

```text
'ArithmeticBroadcast.arithmetic_broadcast' depends on axioms: [propext, Classical.choice, Quot.sound]
'ArithmeticBroadcast.square_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The replay uses Lean's own kernel and trusts the compiled dependencies. The mathematical interpretation of the definitions and the novelty of the result require separate assessment.

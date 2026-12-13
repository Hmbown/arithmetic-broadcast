# The cost of one shared label under two simultaneous errors

[Read the paper](laminar.pdf) · [LaTeX](laminar.tex) · [Lean theorem](lean/Main.lean) · [Reproduce the proof](FORMAL.md) · [Prior work](PRIOR_ART.md) · [Review record](REVIEW.md)

**AI-generated research preprint · December 13, 2026 · No human peer review**

Suppose five sites need to share the same label. Four are the corners of a unit square and the fifth is its center. The center contributes nothing to the perimeter of the convex hull. Does it still cost extra to include it when a construction can use different networks and make two kinds of error?

**Yes.** In the tensor model below, the exact asymptotic price is $(3+\sqrt{2})/2\approx 2.2071$ per bit. The planar half-perimeter bound gives $2$. The extra cost survives both errors, even if the network changes from one summand to the next.

## The result

Fix a finite metric space of sites. A wire of dimension $a$ between two sites costs their distance times $\log_2 a$. Each network takes a product of such pairwise wires and applies one complex linear map per site. The target is the same index at all $k$ sites, represented by the diagonal tensor $\mathcal D_d=\sum_{i=1}^d e_i^{\otimes k}$.

Write $Z$ for a sum of network outputs with individual costs $c_j$. Suppose

$$
\mathcal D_d=Z+G+E,\qquad 2^b Z\text{ is integral},\qquad G\in 2^q\mathbb Z^{d^k},\qquad \|E\|_F=o(\sqrt d)
$$

with integers $b\ge0$, $q\ge1$ and $b/q\to0$. The divisible error $G$ can be arbitrarily large. Individual network outputs may have complex entries.

Let $C_2$ be the minimum cost of buying nonnegative fractional capacities on pairs so that at least one unit crosses every nontrivial cut. [Theorem 1](laminar.pdf#page=1) gives

$$
\sum_j 2^{c_j/C_2} \ge d^{1-o(1)}.
$$

With $d^{o(1)}$ summands, some network must cost at least $C_2\log_2 d-o(\log d)$. This is an asymptotic statement for one common label. It gives no practical finite-size threshold.

## Where the proof goes beyond a single cut

A different network can carry most of the rank on each cut. The proof chooses a family of nested or disjoint cuts and assigns each network to a cut where its rank is affordable. The resulting tests commute. Scaling their product gives an integer polynomial that detects the nearby tensor and vanishes to high order on sums with small ranks. Divisibility then constrains how small those ranks can be. A second argument handles small denominators.

The [comparison with prior results](PRIOR_ART.md) covers the exact coding rate, quantum functionals and [OpenAI's Arithmetic tensor geometry](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026). The contribution under study is the full cut-cover price with both errors and varying wiring. No claim of priority is made.

## Verification

The [Lean development](FORMAL.md) covers the main lower bound and its [square-with-center specialization](lean/SquareRate.lean). The paper's exact achievability argument, large-modulus strengthening and number-field application are outside the formal claim. The appendix explains two differences between the mathematical exposition and the formal proof.

With Lean installed through elan, run the following from the repository root.

~~~sh
lake exe cache get
bash lean/check.sh
~~~

Two optional Python scripts check small examples using only the standard library. They test the square price, a finite linear system, and slot projections with positive and negative controls.

~~~sh
python3 -I -S check.py
python3 -I -S check_slots.py
~~~

To rebuild the paper with a standard TeX Live installation, run the following twice for cross-references.

~~~sh
pdflatex -halt-on-error laminar.tex
~~~

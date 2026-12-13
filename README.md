# Can a cheaper network approximate a shared label?

[Read the paper](laminar.pdf) · [LaTeX](laminar.tex) · [Lean theorem](lean/Main.lean) · [Prior work](PRIOR_ART.md) · [Review record](REVIEW.md)

*The cost of one shared label under two simultaneous errors* · AI-generated preprint · December 13, 2026 · No human peer review

Four sites sit at the corners of a unit square. A fifth sits at the center. All five need to agree on the same string of bits. Putting a receiver in the middle changes nothing about the outside of the square. **Can we get that extra receiver for free if we allow errors and combine several different networks?**

**No.** For long strings, the four corners cost 2 per bit. Adding the center raises the cost to about **2.2071 per bit**. This paper proves that the extra cost survives even when different networks can make different mistakes that cancel in the sum.

## What is being built?

Think of a table with one index per site. An entry is 1 when all sites choose the same string and 0 otherwise. This table is the **diagonal tensor**. The building blocks are smaller tables that make just two sites agree. We call them wires. One bit of agreement across a wire costs the distance between the two sites.

Sites can combine their inputs by linear maps. We also allow a sum of differently wired networks. The question is how cheap we can make the **most expensive network** in the sum. This is a measure of tensor complexity. The model does not measure how long it takes a computer to send a message.

## Which earlier results does this extend?

[Vrana and Christandl’s distillation theorem](https://arxiv.org/pdf/1603.03964#page=3) explains how to build an exact shared label at a rate set by the smallest cut in a network. A cut divides the sites into two groups. For one common label, every cut must carry enough capacity for that label. Buying the cheapest fractional capacities that meet all those requirements gives the **cut-cover price**. The [geometry paper](https://github.com/Hmbown/geometric-broadcast-costs) explains why that price can exceed half the perimeter.

[OpenAI’s *Arithmetic tensor geometry*, Corollary 1.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L275-L299) gives a lower bound even with two errors at once. One error must be small compared with the target. The other can be arbitrarily large, provided every entry is divisible by a specified power of two. For the square, the planar bound sees the perimeter and gives 2 both with and without the center.

That leaves a sharper question. **Under both errors, must some network still pay the entire cut-cover price?** A different network might handle each cut, so testing cuts one at a time cannot settle it. [Theorem 1](laminar.pdf#page=1) proves the full price for one shared label on any fixed finite metric space, provided the number of networks grows subexponentially in the string length and the precision condition below holds.

The [follow-up on overlapping labels](https://github.com/Hmbown/overlapping-arithmetic-broadcast) asks what survives when different sites need different strings. Its 600-site example has no single receiver who sees everything.

## The mathematical statement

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

# Preprint review record

December 13, 2026 • [Paper](laminar.pdf) • [Prior work](PRIOR_ART.md) • [Lean verification output](verification.txt)

Two separate Claude CLI sessions reviewed the manuscript. Both reported the model identifier **claude-fable-5-2**. Each received the LaTeX text of one draft, with built-in tools and external tool servers disabled. Neither received the other report, the private research workspace, or Lean build output. This was independent AI review with one model. There has been **no human peer review**.

## Findings and changes

The first report recommended **major revision before release**. It found no fatal mathematical error. It identified five obstacles to evaluating the draft. The second session read a revision with a new comparison section and public sources, and found **no blocking mathematical objection** to the main theorem, the lemmas or the corollaries. Both reports requested human checking of recent work. The second also requested further clarifications. The final version incorporates edits after those reviews.

| Concern | Response |
| --- | --- |
| A private reference carried the matching upper bound. | Section 2 now derives the upper bound by clearing denominators in a rational LP optimum and applying [Vrana and Christandl, Theorem 1](https://arxiv.org/pdf/1603.03964#page=3). It identifies the exact-sum consequence of Naslund's partition rank theorem separately. |
| The formal claim could not be inspected. | The paper links to the [proof snapshot](https://github.com/Hmbown/arithmetic-broadcast/tree/ac7b26a79b005158e091bf8cdd25ab43439de33a). [Main.lean](lean/Main.lean) states the quantifiers, [LP.lean](lean/LP.lean) defines the attained cover price, and [Wires.lean](lean/Wires.lean) gives the approximation model. [FORMAL.md](FORMAL.md) explains how to check them. |
| The relation to Arithmetic tensor geometry was unclear. | Sections 2 and 3 distinguish the exact case, the one-network rank bound, the norm-only case and the planar hull bound. The [literature check](PRIOR_ART.md) explains the square example and why directly relocating the sites cannot close the gap. |
| A companion result was referenced without a source. | Removed that reference. The paper stands alone and concerns one common label. |
| Some hypotheses and limiting quantifiers were implicit. | Theorem 1 specifies sequences, positive summand counts and the meaning of the asymptotic inequality. The abstract gives the denominator condition. Lemmas 2 and 3 state their arithmetic inputs. The finite estimate now gives a constant and a size warning. |

The final edits also specify the tensor-power parameters in Corollary 4, distinguish the local approximants in Corollary 5, expand the product-formula step and separate repeated notation. The asymptotic statement stays central because it is the statement proved in Lean. The achievability argument and the two additional corollaries remain informal.

## Checks outside the reviews

The AI-assisted literature check compared the actual statements in [Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) (Theorems 1.1, 2.1 and 4.2, Corollary 1.2 and Section 16) and [Vrana and Zuiddam](https://arxiv.org/pdf/2611.34664#page=48) (Lemma 6.7(ii) and Theorem 6.8). The text-only reviewer could not access these sources. The recommended human verification remains outstanding. No priority or external endorsement is claimed.

Two local runs compiled and replayed all 48 Lean modules with Lean 4.34.1 against cached pinned dependencies. One run used an existing dependency search path and the other resolved it through Lake in an isolated directory. Both matched the [source hashes](lean/SHA256SUMS). The 81 printed declarations reported only the three standard axioms. The checks did not rebuild Mathlib from source or test a fresh network download.

## Reviewed versions

The SHA-256 digests identify the exact LaTeX inputs to the two sessions and the final source. The public paper includes subsequent changes and did not receive a third review.

| Version | SHA-256 |
| --- | --- |
| Original draft | 33fa4137caa16de2b40533f3eaf8e6c8b950988efef0017545934626dfa2b090 |
| Revised draft | 2ebc3cb70f94f4f9ce8bd181c4cb630228416077031dae4aaf1f0482a92e6765 |
| Release | 338f6f654b0100e1157a0602a3a3664780409a127912fc7c3a6077b14c5c143d |

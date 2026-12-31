# HKOY e-positivity in Lean

This repository formalizes *A proof of the Haglund–Kim–Oh–Yoo e-positivity conjecture* by **Dun Qiu and Weichen Wang**, revision 5. The paper has six sections. An earlier draft supplement retains additional results about positive powers of $q$.

For partitions $\mu,\lambda$ of $n$ and every positive integer $k$, the main theorem gives

$$
[e_\lambda]F_{\mu,k}(X;q)\in\mathbb N[q],
\qquad
F_{\mu,k}(X;q)=
\frac{q^{k\sum_{i\ge1}i\mu_i}}{(q-1)^n}J_\mu(X;q,q^{-k}).
$$

[`hkoy`](Papers/HKOYEPositivity/NormalizedVector.lean) proves Conjecture 1.1 as Theorem 1.2 **in every degree**. It gives a unique natural polynomial representing the coordinate. The coefficient of $q^j$ counts marked paths of weight $j$. The same file proves Wilson's Schur positivity, Corollary 1.3.

## Read the results

| Question | Where to start |
|---|---|
| How does a queue give a path formula before specialization? | [Proof guide](docs/PROOF.md) and [`elementary_pathSum`](Papers/HKOYEPositivity/ASEPIdentity.lean) |
| Which normalization, scalar products and limits are used? | [Mathematical specification](docs/SEMANTICS.md) |
| How do I find a lemma, example, equation or figure in the source? | [Manuscript index](docs/MANUSCRIPT.md) |
| How do I use the Lean results? | [API](docs/API.md) and [architecture](docs/ARCHITECTURE.md) |
| What is checked independently of the project definitions? | [43 questions](comparator/Challenge.lean) and [their solutions](comparator/Solution.lean) |
| How are finite computations justified? | [Certificate guide](docs/CERTIFICATES.md) |

### Scope of the conclusions

- **Negative powers.** The proof cancels denominators in independent variables, then changes the input partition. The resulting positive formula gives [marked coefficients](Papers/HKOYEPositivity/Marked.lean) and the [negative Jack limit](Papers/HKOYEPositivity/JackVector.lean). The separate [chromatic implication](Papers/HKOYEPositivity/ChromaticImplication.lean) has two explicit premises. The marked-path proof uses neither.
- **Symmetry and unimodality.** Section 6 gives [coefficient symmetry](Papers/HKOYEPositivity/ConcludingReciprocity.lean) in all degrees. [Weak unimodality](Papers/HKOYEPositivity/SpectrumSummary.lean) covers $0\le n\le11$ and $1\le k\le5$. The general question remains open.
- **Positive powers.** For $t=q^k$, the [elementary quotient](Papers/HKOYEPositivity/ConcludingSigns.lean) can be negative. Haglund's conjecture in equation (2) asks for positivity in the **Schur** basis and remains open in general.

### Earlier draft supplement

The [block criterion](Papers/HKOYEPositivity/PositivePower.lean) gives sufficient conditions for equation (2). [`through_nine`](Papers/HKOYEPositivity/Main.lean) establishes them for all partition pairs through degree nine and **every** positive integer $k$. The general block conjecture belongs to the earlier draft and is open. Its column argument has an [empty-diagram qualification](Papers/HKOYEPositivity/BlockBoundaries.lean). The final column identity includes degree zero.

## Build and inspect

Use Git, Python 3.11 or newer and the Lean toolchain pinned in [lean-toolchain](lean-toolchain). Start from a clean checkout on a case-sensitive filesystem. Run these commands in the repository root.

```sh
lake exe cache get
lake build
```

The default build includes the solutions. The independent question file contains deliberate proof holes and stays outside the solution imports. For a clean audit, run `bash Verification/run.sh`. The [verification guide](docs/VERIFICATION.md) covers the separate comparator and proof replay procedures.

## Attribution

The [citation file](CITATION.cff) lists the software contributors and the manuscript separately. The manuscript is identified by its source digest in the index and is omitted from this distribution. See the [software license](LICENSE), [notice](NOTICE), [pinned dependencies](docs/DEPENDENCIES.md) and [contributing guide](CONTRIBUTING.md).

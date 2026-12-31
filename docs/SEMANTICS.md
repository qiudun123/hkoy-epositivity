# What the statements mean

The [question file](../comparator/Challenge.lean) gives a specification over Mathlib. The [solution file](../comparator/Solution.lean) proves the corresponding statements using the formalization. This guide explains the quantifiers, the conventions that affect the answer, and the parts of the paper covered by each comparison target. For the derivations see the [proof guide](PROOF.md).

## How to read a comparison

The two files use the same theorem names in `HKOY.Challenge` and are read in separate environments. The question file leaves the proofs open for comparison. The [definition module](../HKOY/ChallengeDefs.lean) makes the same predicates available to the solution. The [bridges](../HKOY/Bridge.lean) prove how these predicates relate to actual project objects. The question definitions include no computed Macdonald rows, lists of successful paths or queue transition matrices.

For example, to inspect Theorem 1.2, read `IsJ`, `ERep`, `IsSpecialization` and `IsF`. Target 5 supplies existence and uniqueness of the normalized vector. Target 6 quantifies over **any** vector satisfying `IsF`. Its proof uses `f_iff` and `eCoeff_eq` to apply [`hkoy`](../Papers/HKOYEPositivity/NormalizedVector.lean). The theorem is about equality with a polynomial in a formal variable. An inequality at a numerical value would be weaker.

The list of 43 targets follows [comparator.json](../comparator.json). It includes auxiliary existence statements and the earlier draft supplement. Revision 5 has six numbered sections and 29 theorem-style environments, including examples and remarks. The [manuscript index](MANUSCRIPT.md) maps the text, including proof steps that have no separate comparison target.

## A dictionary of conventions

| Object | Independent definitions | Interpretation |
|---|---|---|
| $\mathbb Q(q,t)$ | `K`, `q`, `t` | The fraction field of the polynomial ring over $\mathbb Q$ with variables indexed by 0 and 1. |
| Stable symmetric functions | `Sym`, `letters` | Variable $i$ represents $e_{i+1}$. In $m$ ordinary letters it becomes the elementary polynomial of degree $i+1$. Alphabet tests include $m=0$. |
| $\mu,\nu\vdash n$ | `Nat.Partition n`, `YoungDiagram.ofPartition` | The target $\nu$ often corresponds to $\lambda$ in the paper. Use French diagrams. Lean numbers rows from the bottom and columns from the left starting at zero. Parts past the shape are zero. |
| $[e_\nu]f$ | `eExponent`, `eCoeff` | Place the multiplicity of each part $i+1$ at variable $i$ and read that monomial coefficient. `eVector` is the corresponding elementary product. |
| $m_\nu,p_\nu,s_\nu$ | `IsMonomial`, `IsPowerProduct`, `IsSchur` | Weighted degree $n$ and prescribed images in every finite alphabet. Schur functions use Jacobi–Trudi, with negative complete indices giving zero. |
| $[s_\nu]f$ | `IsHall`, `IsSchurCoeff` | Hall pairing against $s_\nu$. The Schur functions are orthonormal, with distinct degrees orthogonal. |
| $P_\mu$ | `Below`, `IsTriangular`, `IsMacdonald`, `IsPFamily`, `IsP` | One monic expansion with lower dominance terms works in every alphabet. Distinct members are orthogonal for the prescribed Macdonald form on power sums. |
| $J_\mu$ | `hookFactor`, `IsJ` | Multiply $P_\mu$ by $\prod_u(1-q^{a(u)}t^{L(u)})$. At a zero-based cell $(i,j)$, $L$ is the column length minus $i$, including the cell. |
| $N(\mu)$ | `moment` | Sum $i+1$ over zero-based row indices of cells. This exceeds the usual $n(\mu)$ by $n$. |

[OrdinaryBridge](../HKOY/OrdinaryBridge.lean) proves that all finite alphabets together detect equality. It identifies the two bilinear forms, triangularity, $P$ and $J$ independently of the chosen construction of the ordinary family.

### Evaluations and the two signs

`Poly` means $\mathbb Z[q][t]$, with $q$ in the inner polynomial ring. `ERep` and `SRep` require agreement with an elementary or Schur coordinate of the independent $J_\mu$ at the two indeterminates. `IsSpecialization` evaluates the integral representatives for **all** elementary indices and sums against `eVector`. Dependent parameters can annihilate a nonzero denominator. The map `evalAt` acts on polynomial representatives.

[SpecializationAux](../HKOY/SpecializationAux.lean) and [SpecializationBridge](../HKOY/SpecializationBridge.lean) connect these predicates to the implemented coordinate sums. Two different normalizations occur.

$$
\begin{aligned}
\text{IsF}\quad & f=\frac{q^{kN(\mu)}}{(q-1)^n}J_\mu(X;q,q^{-k}),\\
\text{Positive}\quad & \frac{[s_\nu]J_\mu(X;q,q^k)}{(1-q)^n}\in\mathbb N[q].
\end{aligned}
$$

Both use transcendental $q$. An equality with `natValue w` specifies all polynomial coefficients. [PositiveQuotient](../Papers/HKOYEPositivity/PositiveQuotient.lean) proves equivalence with the denominator-cleared interpretation of Haglund's conjecture (2).

### Modified form, shifted rows and interpolation

`IsDifferenceMap` prescribes $p_d\mapsto(1-t^{-d})p_d$ for $d>0$. Applying this map to the vector in `IsModified` gives $t^{N(\mu)-n}J_\mu(X;q,t^{-1})$. The map `IsDiagramReader` evaluates $p_d$ at the sum of the $d$th powers of the cell weights $q^jt^i$, using zero-based indices. The tail $\delta$ of size $r$ in `IsAugmented` is prefixed by $n-r$. The lower bound $n\ge r+\delta_1$ makes that a partition. [RevisedEvaluation](../HKOY/RevisedEvaluation.lean) proves that the specification of `Interpolates` agrees with the project's stable evaluation at every required size. Its degree is the weighted degree in the symmetric-function generators. `IntegralLaurent` allows one common power of $qt$ to clear every negative exponent.

For $0\le i\le n$, `shift` is $\mu_{i+1}+ki$ in the paper's one-based part numbering. `Rearranged` uses a permutation of all $n+1$ positions, preserving multiplicities. `Sorted` also requires weak increase of the output tuple. Ties may give several permutations, but the resulting partition is unique for $k>0$.

### Paths, markings and limits

A `Successful μ ν` record retains the initial word and the chronological list of steps. Its word has length $\mu_1$ and nonzero multiset $\nu$. The bottom row is $\mu'$. A simplification deletes a double zero or lowers every entry of a nonempty positive array. Existence of a finite simplification sequence is a proposition. Different orders of deleting double zeros add no multiplicity.

`Step.Allowed` requires a positive bottom row and the leftmost top zero of minimum height. An interior transfer is a split. A full transfer is an exchange and needs a strictly higher target. The original linear positions determine the cyclic interval before the target and the wrap flag. After $m$ subtractions, with current width $s$ and crossing statistic $d$, the cell in Lean is $(m,s-d-1)$.

`Succeeds` requires eventual reduction to the empty array. The specification imposes no search cutoff on lists. [PathBridge](../HKOY/PathBridge.lean) supplies `pathEquiv` with the project's finite records, proves that the initial word and step labels determine a path, and transfers the weights through `markedEquiv`. An untouched cell has an actual integer mark in $[a,kL)$. [RevisedBridge](../HKOY/RevisedBridge.lean) handles step existence, ordering and the different products on these same paths.

[LimitBridge](../HKOY/LimitBridge.lean) identifies two real, coordinatewise limits. `IsJack` approaches one at $(q,t)=(t^\alpha,t)$ with denominator $(1-t)^n$. `IsHat` uses $(x,x^{-k})$ with denominator $(x-1)^n$, omitting the extra factor $x^{kN}$. Both use punctured neighborhoods. Their values at one come from the convergence theorems.

### Earlier draft supplement on blocks

The triple $(b,c,r)$ represents $\prod_{i=0}^{r-1}(1-q^{c-i}t^b)$. The lower bound $c\ge-b$ applies to the **first** exponent. The integers $b,r$ are positive. A summand contains a positive rational weight, an integer $q$-shift, a natural $t$-shift and blocks whose lengths sum to $n$. Equality in `HasExpansion` permits Laurent powers in $q$ only. [BlockBridge](../HKOY/BlockBridge.lean) relates this to the project representation.

`FixedLegs` also requires zero $t$-shift and the prescribed multiplicity of every inclusive leg length. A block of length $r$ counts the vertical exponent $b$ exactly $r$ times. [RestrictedBridge](../HKOY/RestrictedBridge.lean) relates this condition to the flattened lists in the project.

## The 43 targets in comparison order

All shape variables in a row have the same size unless a new size is given. Here $k>0$ denotes a positive integer except where real exponents are explicitly mentioned.

### 1–8. Foundations and the main result

| No. | Target | Mathematical content |
|---|---|---|
| 1 | `coordinates_exist` | The specified monomial, power-sum product and Schur functions exist uniquely for each label. Each of the two bilinear forms is unique on the full algebra. |
| 2 | `macdonald_exists` | The ordinary family in degree $n$, its member at $\mu$, and the integral form at $\mu$ all exist uniquely. |
| 3 | `lifts_exist` | The elementary and Schur coordinates each have a unique integral polynomial representative. |
| 4 | `evaluations_exist` | The vector at any pair of parameters in `K` is uniquely specified. |
| 5 | `normalized_exists` | For $k>0$ both $F$ and the sorted shape exist uniquely. |
| 6 | `elementary_positivity` | Conjecture 1.1 and Theorem 1.2. For every $n$ and $k>0$ each elementary coordinate of any specified $F$ has a unique witness in $\mathbb N[q]$. |
| 7 | `wilson_positivity` | Corollary 1.3 gives the analogous witness for each Schur coordinate. |
| 8 | `sorting_preserves` | A permutation of the shifted rows preserves $F$. This direction permits any natural $k$ and requires no sortedness. |

### 9–11. Earlier draft supplement on positive powers

| No. | Target | Mathematical content |
|---|---|---|
| 9 | `block_criterion` | Any integral bivariate polynomial with a block expansion of total length $n$ gives $(1-q)^n$ times a natural polynomial after $t=q^k$ for $k>0$. |
| 10 | `blocks_imply_positive` | A block expansion at one pair of shapes implies Haglund's equation (2) for that pair and each $k>0$. |
| 11 | `through_nine` | Every pair with $0\le n\le9$ admits a block expansion and satisfies equation (2) for **all** $k>0$. |

### 12–18. Paths, coefficients and the two limits

| No. | Target | Mathematical content |
|---|---|---|
| 12 | `finite_paths` | Successful paths and marked paths are finite sets for any natural $k$. The conjugate target has a path with no steps. |
| 13 | `path_geometry` | Step cells are distinct and have the required arms and inclusive legs. Length is at most $n$, $\beta\le d$ and $\varepsilon$ is binary. |
| 14 | `independent_formula` | Theorem 1.4 gives $[e_\nu]J_\mu$ as the division-free path sum at independent parameters. |
| 15 | `positive_formula` | Theorem 5.4 computes the elementary coordinate of $F$ on any shape satisfying `Sorted` for $k>0$. |
| 16 | `marked_formula` | Corollary 5.5. For every natural representative of that coordinate and every $j$, the coefficient of $q^j$ counts markings of weight $j$. |
| 17 | `jack_formula` | For every real $\alpha$ the Jack limit exists uniquely and equals the path sum on the original shape, as in Remark 5.7. |
| 18 | `negative_limit` | For $k>0$ the negative limit exists uniquely. It equals the sorted marking count, the original signed sum and $k^n$ times the Jack coordinate at $-1/k$. |

### 19–25. Earlier draft supplement on families and obstructions

| No. | Target | Mathematical content |
|---|---|---|
| 19 | `all_degree_blocks` | The diagonal, each column target $(1^n)$ and each single-row input $(n)$ have block expansions, including at degree zero. |
| 20 | `real_counterexample` | For input $(3)$ and target $(1,1,1)$ the quotient is negative throughout $0<x<1$ and $1<k<2$ with real exponent $k$. Its denominator is positive. |
| 21 | `nonzero_pairs` | There are 900 nonzero Schur coordinates over the independent field, counted by ordered pairs in degrees 2 through 9. |
| 22 | `fixed_through_five` | Every pair through degree five has a fixed-leg expansion. Zero coordinates allow the empty sum. |
| 23 | `fixed_counts` | Of the 64 nonzero ordered pairs in degree six, 62 satisfy the fixed-leg condition. |
| 24 | `fixed_exceptions` | In degree six exactly $((4,2),(2,2,2))$ and $((3,2,1),(2,2,1,1))$ fail the fixed-leg condition. There is no cutoff on integer shifts. |
| 25 | `add_column` | Given an expansion and a height $N$ at least the lengths of both shapes, adjoining a column of height $N$ to each preserves block positivity. |

### 26–30. Sorted geometry, counting and supplementary families

| No. | Target | Mathematical content |
|---|---|---|
| 26 | `sorted_geometry` | For $k>0$ the sorted shape has row drops at most $k$ and $a<kL$ on every cell. |
| 27 | `count_at_one` | The positive combinatorial product sum at one counts all markings, for any input shape and natural $k$, even with empty marking intervals. |
| 28 | `hook_positive` | Supplementary case of (2). Every nonempty hook Schur label gives the positive quotient for all input shapes and $k>0$. |
| 29 | `two_columns` | Supplementary block expansions hold for every Schur label when the input width is at most two. |
| 30 | `multiplicity_one` | Supplementary block expansions follow from $K_{\mu,\nu}=1$ or $K_{\nu',\mu'}=1$. The tests read the Schur coordinates of $e_\nu$ at $\mu'$ and $e_{\mu'}$ at $\nu$. |

### 31–38. Interpolation and strengthened statements in revision 5

| No. | Target | Mathematical content |
|---|---|---|
| 31 | `modified_exists` | Positive-degree power sums, the difference-alphabet map, the modified form and the diagram evaluation exist uniquely. |
| 32 | `augmented_exists` | For every $n\ge r+\delta_1$ there is exactly one partition obtained by prepending $n-r$ to the tail $\delta$. |
| 33 | `stable_schur` | Theorem 2.2. A unique symmetric function of degree at most $r$ with integral Laurent coefficients interpolates the specified Schur coordinate for every admissible size and input. |
| 34 | `splitting_step` | Equal row sums, positive bottom entries and a top zero guarantee a legal split at one with target top at least two. |
| 35 | `path_order` | Along every successful path the row indices increase or stay equal. Within a row, the selected column indices strictly decrease. |
| 36 | `shifted_criterion` | For $k>0$, two full normalized vectors are equal exactly when their shifted rows agree as multisets. The converse in Lemma 5.1 uses formal $q$. |
| 37 | `row_gap_criterion` | Lemma 5.3. The row drop bound and the strict cell inequality are equivalent on every Young diagram, for every natural $k$. |
| 38 | `sorted_jack_formula` | Corollary 5.6. The limit equals the sorted sum of products of $kL-a$, and this natural sum counts all markings. |

### 39–43. Concluding remarks in revision 5

| No. | Target | Mathematical content |
|---|---|---|
| 39 | `palindromic` | The coordinate polynomial satisfies the reciprocal equation at the prescribed span $D$, the coefficient equalities on $0,\ldots,D$, and vanishing above $D$. |
| 40 | `small_unimodal` | All elementary coefficient sequences of $F$ are weakly unimodal for $0\le n\le11$ and $1\le k\le5$, including the zero sequences. |
| 41 | `different_centers` | For $\mu=\nu=(2)$ and $k=2$, distinct paths in the same positive expansion have unique centers $5/2$ and $1/2$. |
| 42 | `positive_power_formula` | For any natural $k$ the positive-power elementary quotient equals a signed sum on the original shape. |
| 43 | `positive_power_negative` | For the two-box row on both sides and $k>0$ the elementary quotient is $-[2k]_q$ and has no representative in $\mathbb N[q]$. |

For target 39, `Centered w d` means $w(q)=q^dw(q^{-1})$. The index $d$ is **twice** the center. The specified span can exceed the actual degree. For target 40, `Unimodal` means there exists a natural mode $c$ such that $w_j\le w_{j+1}$ for $j<c$ and $w_{j+1}\le w_j$ for $j\ge c$. All trailing zero coefficients participate. Target 41 distinguishes the centers of two summands and leaves the unimodality of their sum intact. Target 43 is in the elementary basis, whereas equation (2) uses the Schur basis.

## Boundaries worth checking

### The graph observation in Section 6

The conditional result in [ChromaticImplication](../Papers/HKOYEPositivity/ChromaticImplication.lean) is separate from the 43 comparison targets. `Chromatic.Question.implies_positive` takes two inputs on positive sizes.

1. **The proposed expansion.** Haglund, Kim, Oh and Yoo's Question 7.1 and equation (7.2) in their paper (arXiv:2610.34772) ask for one assignment of Dyck paths to ordered set partitions for each shape. An ordered partition with $r$ blocks is a surjection onto $r$ ordered labels. The same assignment must work for every real parameter $\alpha$ and every finite alphabet. Its weight is $\binom{\alpha}{r}$, with $1\le r\le n$.
2. **The graph input.** A Dyck height function $h$ is monotone and $i\le h(i)$. Vertices $i<j$ are adjacent exactly when $j\le h(i)$. `HikitaInput` asks for a homogeneous symmetric realization of the proper-coloring sum on every finite alphabet, with nonnegative elementary coordinates. This is the input at chromatic parameter one from Hikita, Corollary 1.7 (arXiv:2410.12758).

At positive integer $k$ the binomial coefficients are natural. The two premises give real nonnegativity. The signed path limit separately gives integrality. The proof concludes that the actual coordinate of `jackHat μ k` is natural. It does not construct the proposed expansion or prove the graph theorem. Targets 18 and 38 give the direct unconditional result, also at size zero.

### Earlier draft supplement and the empty partition

The positive-degree premise concerns the **proof of Proposition 7.7(b) in the earlier draft**. Revision 5 has no such proposition. For $n>0$, [MacdonaldIntegralHooks](../SymmetricFunctions/MacdonaldIntegralHooks.lean) shows that a nonhook gives zero column pairing after the difference-alphabet substitution. Its auxiliary hook sum has the form

$$
\sum_{r=0}^{n-1} K_{(n-r,1^r),\mu}(q,t)w^r
=\prod_{(i,j)\in\mu\setminus\{(1,1)\}}\bigl(t^{i-1}+q^{j-1}w\bigr).
$$

Here $K(q,t)$ denotes the ordinary Macdonald Kostka coefficients in the difference-alphabet expansion. Separating the corner presupposes a nonempty diagram. [BlockBoundaries](../Papers/HKOYEPositivity/BlockBoundaries.lean) records the exact boundary.

- `degree_zero_nonhook` proves that the empty partition fails the hook predicate while its column pairing is one.
- `degree_zero_hook_sum` proves that the empty sum is zero and the empty product is one, so the displayed auxiliary formula fails there.
- `degree_zero_column` proves the final column identity and a block witness in degree zero. A single term of weight one with an empty block product represents the unit.

Thus target 19 covers the empty shape. This is distinct from the empty sum representing a zero coefficient.

### Which evidence answers which question?

Target 14 compares the genuine $J$ with paths defined by relations. The construction of the queue polynomials, their basis property and the cyclic recurrence occur in the proof of [`elementary_pathSum`](../Papers/HKOYEPositivity/ASEPIdentity.lean). Target 13 concerns successful paths. [Cells](../Papers/HKOYEPositivity/Cells.lean) also treats arbitrary legal prefixes, including prefixes followed by failure.

Targets 11 and 40 both use finite tables. Target 11 bounds only the size and refers to a Schur quotient at a positive power. Target 40 bounds the size and exponent and refers to an elementary polynomial at a negative power. The [certificate guide](CERTIFICATES.md) gives the two different checks. Neither target asserts that a particular historical program generated the witnesses.

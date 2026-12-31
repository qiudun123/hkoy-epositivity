# Two finite calculations with different quantifiers

| Where | Quantity | Range | What the certificate proves |
|---|---|---|---|
| Revision 5, Section 6 | $[e_\lambda]F_{\mu,k}$ at $t=q^{-k}$ | $0\le n\le11$, $1\le k\le5$ | The coefficients of the natural polynomial weakly rise to a peak and then weakly fall. |
| Earlier draft supplement | $[s_\lambda]J_\mu(X;q,q^k)/(1-q)^n$ | $0\le n\le9$, every integer $k\ge1$ | An expansion before specialization gives a natural polynomial quotient for every positive integer $k$. |

The proof of Conjecture 1.1 is the all-degree path argument in [NormalizedVector](../Papers/HKOYEPositivity/NormalizedVector.lean). Neither finite computation supplies a size cutoff for that result.

## Revision 5. Elementary unimodality

Read [`positiveElementary_unimodal`](../Papers/HKOYEPositivity/SpectrumSummary.lean) first. It selects the completeness theorem for the given degree. In [SpectrumChecks](../Papers/HKOYEPositivity/SpectrumChecks.lean), `Complete.unimodal` combines two obligations. The table must decode to the actual integral Macdonald coefficients, and the specialized entries must satisfy a sequence of inequalities.

### 1. Identify each row at independent parameters

The table has one row for every input partition $\mu$ and one entry for every elementary index $\lambda$ of the same size. An entry encodes a polynomial $A_{\mu\lambda}(q,t)$ as a list of columns in increasing powers of $t$. Each column stores signed coefficients of powers of $q$. A byte $b$ represents $b-128$. The allocated width is $1+\sum_{u\in\mu}a(u)$, and the length of the list is at most $1+\sum_{u\in\mu}L(u)$. The empty list represents zero.

[SpectrumBytes](../Papers/HKOYEPositivity/SpectrumBytes.lean) proves the arithmetic for unpacking the bytes. [SpectrumEvaluation](../Papers/HKOYEPositivity/SpectrumEvaluation.lean) defines the polynomial independently of its fast integer evaluation, then proves the Horner evaluation agrees with it. Two further tests identify a candidate row.

- [SpectrumRows](../Papers/HKOYEPositivity/SpectrumRows.lean) checks the row length, the support condition $\lambda\unrhd\mu'$ for nonzero entries, and $A_{\mu,\mu'}=c_\mu$. These imply a triangular Schur expansion with the required leading coefficient.
- [ElementaryCharacter](../Papers/HKOYEPositivity/ElementaryCharacter.lean) reconstructs the integer pairings $w_{\rho\lambda}=\langle p_\rho,e_\lambda\rangle$. The adjoint of one power sum lowers one part of a complete product, with multiplicities. The Hall involution supplies the sign for elementary products. A recurrence check certifies the weights used by [SpectrumPairing](../Papers/HKOYEPositivity/SpectrumPairing.lean).

For each power-sum label $\rho$, set $R_{\mu\rho}=\sum_\lambda w_{\rho\lambda}A_{\mu\lambda}$. The test against the conjugate row is the polynomial identity

$$
\prod_{i\in\rho}(1-q^i)R_{\mu\rho}(q,t)
=(-1)^{n-\ell(\rho)}\prod_{i\in\rho}(1-t^i)R_{\mu'\rho}(t,q).
$$

The row pair can be checked in either order. Applying the parameter swap twice recovers the reverse identity. The Hall involution conjugates Schur labels, and conjugation reverses dominance. Together these facts give the complementary support condition after Macdonald scaling. [`Identifies.packet_eq`](../Papers/HKOYEPositivity/SpectrumIdentity.lean) uses `macdonaldJ_unique_of_hall` to recover $J_\mu$. Injectivity at independent parameters then proves that **each decoded polynomial** is `elementaryPolynomial μ λ`.

For the polynomial comparisons, [IntegerPolynomialKronecker](../SymmetricFunctions/IntegerPolynomialKronecker.lean) explains why a single integer equality can suffice. At $q=B$ and $t=B^s$, choose $s$ larger than the horizontal degrees. Distinct monomials then use distinct powers of $B$. A bound strictly below $B$ on the combined absolute coefficient mass prevents a nonzero difference from disappearing through carries. The tests verify these bounds along with the integer equality.

### 2. Compare the coefficients of the normalized specialization

For one entry $A$ put $H=\sum_u L(u)$. The sought natural polynomial $w$ satisfies

$$
(q-1)^n w(q)=q^{kH} A(q,q^{-k}).
$$

If the code has $l$ columns, reversing their order and evaluating at $t=q^k$ supplies the factor $q^{k(l-1)}$ on the right for a nonempty code. An additional shift by $k(H+1-l)$ accounts for omitted high zero columns. [SpectrumRising](../Papers/HKOYEPositivity/SpectrumRising.lean) proves the identity also for an empty code. At the integer radix $B=2^{512}$ the division by $(B-1)^n$ is exact by the displayed identity and the previously constructed natural witness.

The comparison uses one base-$B$ digit for each coefficient. The dimension checks and signed-byte bound give $w(2)<2^{511}$. Since $w$ has natural coefficients, every coefficient is less than $2^{511}$. Write $c_j=[q^j]w$ and $c_{-1}=0$. Reserving the top bit allows the integer subtraction to encode the differences

$$
2^{511}+c_j-c_{j-1}.
$$

Each result lies between $0$ and $2^{512}-1$. It cannot borrow from or carry into another digit. Its high bit is set exactly when $c_j\ge c_{j-1}$. [`rising_sound`](../Papers/HKOYEPositivity/SpectrumDigits.lean) converts the bit test into all comparisons through $\lfloor D/2\rfloor$, with $D=\sum_u(kL(u)+a(u)-1)$.

[Reciprocity](../Papers/HKOYEPositivity/ConcludingReciprocity.lean) supplies the inequalities on the other half, equality of the two middle entries for odd $D$, and the zero tail above $D$. This includes the zero polynomial and sequences with zero slots at either end. The conclusion is weak unimodality on **all natural indices**.

### 3. Trace the finite range

The partition counts from degree zero through eleven are $1,1,2,3,5,7,11,15,22,30,42,56$. The sum of their squares is 6,719 ordered pairs. Testing all five positive exponents covers 33,595 triples. A reader can follow one degree from [SpectrumDegree11A](../Papers/HKOYEPositivity/SpectrumDegree11A.lean) and the other groups imported by [SpectrumTable11](../Papers/HKOYEPositivity/SpectrumTable11.lean) to [SpectrumSummary](../Papers/HKOYEPositivity/SpectrumSummary.lean). The row proofs use `decide +kernel` on the stated predicates. The completeness argument quantifies over the partition list, so the proof must account for every row, its conjugate and every target entry.

## Earlier draft supplement. Schur block certificates

The earlier draft describes a search and gives selected formulas and aggregate statistics. It does not include the entire list of 900 nonzero expansions in degrees two through nine. The repository supplies **reconstructed rational witnesses**. The proof establishes the resulting identities, without depending on a particular solver, tolerance or sequence of search decisions. Reproducing the historical linear programs or proving optimality of their supports is outside the claim.

### Why one expansion works for every positive integer

[Blocks](../Papers/HKOYEPositivity/Blocks.lean) defines

$$
B_{b,c,r}=\prod_{i=0}^{r-1}(1-q^{c-i}t^b),
\qquad b,r\ge1,\quad c\ge-b.
$$

A summand has positive rational weight, a shift $q^a t^d$ with $a\in\mathbb Z$, $d\ge0$, and blocks of total length $n$. The expansion is an identity in $\mathbb Q[q,q^{-1}][t]$. The empty sum represents zero.

At $t=q^k$ the exponents $kb+c-i$ descend from a nonnegative integer in unit steps. They either hit zero, killing the block, or are all positive. In the latter case removing $(1-q)^r$ leaves a product of $q$-integers. We now have a nonnegative rational Laurent quotient. To recover integrality and exclude negative exponents, multiplication by $1-q$ takes successive coefficient differences. Starting below the finite support, successive summation recovers integral coefficients and vanishing at negative indices. Apply this argument $n$ times to the integer numerator. [`blockExpansion_positive`](../Papers/HKOYEPositivity/BlockExpansion.lean) gives a polynomial divisibility identity, including the removable value at $q=1$.

### All-degree families in the supplement

[GeneralBlocks](../Papers/HKOYEPositivity/GeneralBlocks.lean) and [BlockCases](../Papers/HKOYEPositivity/BlockCases.lean) give the following constructions.

- On the diagonal, triangularity gives $c_\mu$, one block of length one per cell.
- For the column Schur coordinate, $\prod_{(i,j)\in\mu}(q^{j-1}-t^i)$ gives one block per nonempty row after extracting powers of $q$. The separate [degree-zero proof](../Papers/HKOYEPositivity/BlockBoundaries.lean) supplies the empty product.
- For a row input, the content factors $1-q^{j-i}t$ form a block down each column of the Schur shape. [PrincipalMajor](../Papers/HKOYEPositivity/PrincipalMajor.lean) and [RowContent](../Papers/HKOYEPositivity/RowContent.lean) use the major-index polynomial of standard Young tableaux to supply the remaining weight.
- Adjoining a column of height $N$ at least the lengths of both shapes preserves a block expansion. The original cells keep their factors, and the new column contributes $N$ blocks of length one.

[HaglundHook](../Papers/HKOYEPositivity/HaglundHook.lean) proves the quotient for hook Schur labels. [TwoColumns](../Papers/HKOYEPositivity/TwoColumns.lean) and [MultiplicityOne](../Papers/HKOYEPositivity/MultiplicityOne.lean) furnish block expansions for width at most two and for the two multiplicity-one conditions. The [real-exponent example](../Papers/HKOYEPositivity/RealObstruction.lean) explains the positive integer restriction.

### From a proposed Schur row to the genuine integral form

1. [Certificate](../Papers/HKOYEPositivity/Certificate.lean) clears negative horizontal powers factor by factor and restores the shifts in the Laurent ring. A positive row denominator clears the rational weights. [BlockSummary](../Papers/HKOYEPositivity/BlockSummary.lean) assembles [degree zero](../Papers/HKOYEPositivity/BlockTable0.lean) through [degree nine](../Papers/HKOYEPositivity/BlockTable9.lean).
2. [CharacterStep](../Papers/HKOYEPositivity/CharacterStep.lean) interprets the integer character entries as $\langle p_\rho,s_\lambda\rangle$. [CertificateRows](../Papers/HKOYEPositivity/CertificateRows.lean) checks triangular support, the hook diagonal and the parameter-exchange identities. Here the row coordinates are Schur coordinates, so the power-sum comparisons use these Schur pairings.
3. [CertificateIdentity](../Papers/HKOYEPositivity/CertificateIdentity.lean) identifies the candidate with $J_\mu$. [SectionSevenExtras](../Papers/HKOYEPositivity/SectionSevenExtras.lean) also checks the inverse Kostka conversion from monomial coordinates.
4. [SmallDegrees](../Papers/HKOYEPositivity/SmallDegrees.lean) proves exact divisibility by the row denominator and transfers the expansion to the actual integral numerator. [`through_nine`](../Papers/HKOYEPositivity/Main.lean) uses one expansion per pair for all $k\ge1$. The natural polynomial quotient can vary with $k$.

### What the recorded counts mean

[HistoricalDivisions](../Papers/HKOYEPositivity/HistoricalDivisions.lean) studies the 900 nonzero ordered pairs in degrees 2–9. Extra factors may be extracted only when they still group into admissible descending blocks.

- For 707 pairs the common factors have total length $n$. The [remaining polynomial](../Papers/HKOYEPositivity/DirectResiduals.lean) is nonnegative and nonzero at $(1,1)$, where any extra candidate binomial would vanish.
- The other 193 pairs have residual equations. [InitialPieces](../Papers/HKOYEPositivity/InitialPieces.lean) relates the initial divisions to the residual identities. [BinomialWitness](../Papers/HKOYEPositivity/BinomialWitness.lean) bounds the possible extra divisors. Failure of divisibility at the integer evaluation $(2,65536)$ excludes polynomial divisibility.
- [FullRemainder](../Papers/HKOYEPositivity/FullRemainder.lean) treats the 12 cases retaining a nontrivial positive multiplier in the residual equation. [ResidualDegrees](../Papers/HKOYEPositivity/ResidualDegrees.lean) checks the degrees of the summands. [BlockStatistics](../Papers/HKOYEPositivity/BlockStatistics.lean) records maxima of 6 remaining factors, 71 terms before distributing the common multiplier, and 50,370,909 for the reduced denominator. These describe the chosen witnesses.

### Two different lists in degree six

The two displayed expansions in the earlier draft both have input $(4,2)$, with targets $(2,2,2)$ and $(2,2,1,1)$. [BlockExamples](../Papers/HKOYEPositivity/BlockExamples.lean) checks these formulas separately from the main table.

The restricted problem requires a pure $q$-shift and a multiset of $t$-exponents equal to the inclusive leg lengths. Every pair through degree five admits such an expansion. In degree six, 62 of the 64 nonzero pairs do. The exceptions are $((4,2),(2,2,2))$ and $((3,2,1),(2,2,1,1))$.

[BlockSeparation](../Papers/HKOYEPositivity/BlockSeparation.lean) uses integer linear functionals periodic in the horizontal exponent modulo five and three, respectively. Finite residue checks prove nonnegativity on every allowed product even with arbitrary integer shifts. The two targets have values $-3$ and $-4$. [GenuineBlocks](../Papers/HKOYEPositivity/GenuineBlocks.lean) and [RestrictedSupport](../Papers/HKOYEPositivity/RestrictedSupport.lean) transfer the conclusions to the actual coordinates. Both exceptions still have unrestricted block expansions.

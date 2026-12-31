# From queue weights to elementary positivity

Theorem 1.2 is uniform in both the size $n$ and the positive integer $k$. Two facts make the proof work. First, every denominator in a path cancels a **different cell** of the integral form. Second, the normalized negative specialization depends only on a **multiset of shifted rows**. This lets us choose a shape on which each remaining factor has nonnegative coefficients.

| Step | Main Lean result |
|---|---|
| Express an elementary coefficient at independent parameters by paths | [`elementary_pathSum`](../Papers/HKOYEPositivity/ASEPIdentity.lean) |
| Identify all shapes with the same normalized vector | [`normalizedF_eq_iff_shifted`](../Papers/HKOYEPositivity/Rearrangement.lean) |
| Choose a shape on which the cell factors are positive | [`row_gap_iff_arm_lt`](../Papers/HKOYEPositivity/CellCriterion.lean) and [SortedRows](../Papers/HKOYEPositivity/SortedRows.lean) |
| Prove elementary and Schur positivity | [`hkoy` and `wilson`](../Papers/HKOYEPositivity/NormalizedVector.lean) |
| Recover marked counts and the real limits | [Marked](../Papers/HKOYEPositivity/Marked.lean) and [JackVector](../Papers/HKOYEPositivity/JackVector.lean) |

The six sections below follow revision 5. For the exact quantifiers of the independent statements see the [semantic guide](SEMANTICS.md). For a line-by-line entry into the formalization see the [manuscript index](MANUSCRIPT.md).

## 1. Normalization and the main statements

Take $\mu,\lambda\vdash n$. Use French diagrams with rows numbered from the bottom, and columns from the left, both starting at one. A cell $u=(i,j)$ has arm $a(u)=\mu_i-j$ and inclusive leg $L(u)=\mu'_j-i+1$. Thus $L$ counts the cell and all cells above it. Lean uses $(i-1,j-1)$ for the same cell.

$$
N(\mu)=\sum_i i\mu_i=\sum_{u\in\mu}L(u),\qquad
c_\mu(q,t)=\prod_{u\in\mu}(1-q^{a(u)}t^{L(u)}).
$$

The first identity follows column by column. A column of height $h$ contributes $1+\cdots+h$ in either order. Equation (1) defines $J_\mu=c_\mu P_\mu$. The object in Conjecture 1.1 is

$$
F_{\mu,k}(X;q)=\frac{q^{kN(\mu)}}{(q-1)^n}J_\mu(X;q,q^{-k}).
$$

Theorem 1.4 gives a polynomial for each $[e_\lambda]J_\mu$ while $q,t$ are independent. After sorting and specialization, Theorem 5.4 supplies a witness in $\mathbb N[q]$ for $[e_\lambda]F_{\mu,k}$. This proves Theorem 1.2. For Wilson's Corollary 1.3, [SchurKostka](../Papers/HKOYEPositivity/SchurKostka.lean) uses $[s_\nu]e_\lambda=K_{\nu',\lambda}$. The ordinary Kostka numbers count tableaux, so the elementary witnesses give Schur witnesses. The conjugation is on the Schur label.

Haglund's conjecture in equation (2) concerns the other substitution $t=q^k$ and the denominator $(1-q)^n$. Its status is discussed in Section 6 below.

## 2. Ordinary Macdonald functions and the ASEP basis

### Ordinary, integral and modified forms

The Hall form makes the Schur functions orthonormal. The Macdonald form is diagonal on power-sum products, with

$$
\langle p_\rho,p_\rho\rangle_{q,t}
=z_\rho\prod_{r\in\rho}\frac{1-q^r}{1-t^r},\qquad
z_\rho=\prod_{i\ge1}i^{m_i}m_i!.
$$

Here $m_i$ is the multiplicity of $i$ in $\rho$. The $P_\mu$ are orthogonal for the second form and monic in the monomial basis, with only lower dominance terms. [MacdonaldIntegralForm](../SymmetricFunctions/MacdonaldIntegralForm.lean), [MacdonaldCharacterization](../SymmetricFunctions/MacdonaldCharacterization.lean) and [OrdinaryDefinition](../Papers/HKOYEPositivity/OrdinaryDefinition.lean) construct and characterize this family.

[OrdinaryLimits](../Papers/HKOYEPositivity/OrdinaryLimits.lean) treats $P_\mu(X;t,t)=s_\mu$ and $P_\mu(X;0,t)$ equal to the Hall–Littlewood $P_\mu$. The hook products at these pairs are nonzero for formal $t$. A polynomial companion to $J_\mu$ transports orthogonality through the two evaluations. Dividing by the specialized hook product restores monicity. The Hall–Littlewood comparison uses the norms $z_\rho\prod_{r\in\rho}(1-t^r)^{-1}$.

For a second alphabet $Z=(Z_1,\ldots,Z_s)$, [CauchyProduct](../Papers/HKOYEPositivity/CauchyProduct.lean) compares the following expansions in each degree.

$$
\prod_{x\in X}\prod_{i=1}^s(1+xZ_i)
=\sum_\lambda e_\lambda[X]m_\lambda[Z]
=\sum_\rho P_{\rho'}[X;q,t]P_\rho[Z;t,q].
$$

The second Macdonald factor **interchanges the parameters**. This fixes the convention for the ASEP polynomials $\mathcal A_\eta(Z;t,q)$.

A separate input to sorting is Theorem 2.2. Given a tail $\delta$ of size $r$, the Schur coefficient of the modified form $\widetilde H_\mu$ at $(n-r,\delta)$ is the evaluation of a single symmetric function $\mathcal K_\delta$ on the diagram alphabet

$$
B_\mu(q,t)=\sum_{(i,j)\in\mu}q^{j-1}t^{i-1}.
$$

The identity holds for every $n\ge r+\delta_1$. [MacdonaldShiftedReciprocity](../SymmetricFunctions/MacdonaldShiftedReciprocity.lean) constructs the interpolant. [GarsiaTesler](../Papers/HKOYEPositivity/GarsiaTesler.lean) uses integral modified Kostka values and [Laurent coefficient recovery](../SymmetricFunctions/MacdonaldLaurentCoefficients.lean) to clear all negative exponents with a single power of $qt$. [StableEvaluation](../Papers/HKOYEPositivity/StableEvaluation.lean) proves the degree bound $r$ by following the degree filtration through the translation and diagonal operators. Evaluations on sufficiently large diagrams separate symmetric functions, giving uniqueness in `garsiaTesler_unique_bounded`.

### From a multiline queue to a polynomial

A word is a list of nonnegative integers. Its length fixes the alphabet, including trailing zero positions. Its sum fixes the degree. In a queue of type $\eta$, a bottom label $\eta_c=0$ denotes a vacancy. A chain of label $i$ starts in row $i$ and reaches the bottom, so row $j$ has exactly $\#\{c:\eta_c\ge j\}$ balls.

Process rows from the top and labels in decreasing order. For one label, first make every available vertical match. Then process remaining sources from right to left. At a nonvertical match from row $j$ with label $i$, let $f$ count the available lower balls and $b$ the available balls strictly passed before the target in a rightward cyclic scan. Write $\delta=1$ for a wrap and $0$ otherwise. With $r=i-j+1$, the factor in equation (14) is

$$
\frac{(1-q)q^b t^{r\delta}}{1-t^r q^f}.
$$

A vertical match has weight one. Multiply these weights by the monomial whose exponent in each column counts all its balls. Summing over queues gives equation (15). The all-zero word has the empty queue.

1. [QueueVector](../Papers/HKOYEPositivity/QueueVector.lean) constructs the recursion. [QueueDisplays](../Papers/HKOYEPositivity/QueueDisplays.lean) identifies it with explicit displays. [QueueTwo](../Papers/HKOYEPositivity/QueueTwo.lean) and [QueueSix](../Papers/HKOYEPositivity/QueueSix.lean) treat Figures 1 and 2, respectively. [RevisedSteps](../Papers/HKOYEPositivity/RevisedSteps.lean) and [RevisedIdentities](../Papers/HKOYEPositivity/RevisedIdentities.lean) include the row count, empty word and two-column rotation check.
2. [QueueTrace](../Papers/HKOYEPositivity/QueueTrace.lean) and [QueueMatching](../Papers/HKOYEPositivity/QueueMatching.lean) express the choices for one label by local operators and a twisted cyclic trace. [QueueExchange](../Papers/HKOYEPositivity/QueueExchange.lean), [QueueHomogeneous](../Papers/HKOYEPositivity/QueueHomogeneous.lean) and [QueueRotation](../Papers/HKOYEPositivity/QueueRotation.lean) transfer the local laws to the recursion.
3. Deleting a vacant column and stripping a full row give the reduction laws. [WordTriangle](../Papers/HKOYEPositivity/WordTriangle.lean) establishes unitriangularity in fixed degree and length. [QueueSpecialization](../Papers/HKOYEPositivity/QueueSpecialization.lean) gives another view at $q=1$, where the vertical queue yields the monomial. [WordRingBasis](../Papers/HKOYEPositivity/WordRingBasis.lean) combines the degrees into a basis of the polynomial ring.

In [QueueBasis](../Papers/HKOYEPositivity/QueueBasis.lean), $s_i$ exchanges neighboring variables and $R$ moves the last letter to the front. The conventions are

$$
T_i=q-\frac{qZ_i-Z_{i+1}}{Z_i-Z_{i+1}}(1-s_i),\qquad
\mathcal A_{R\eta}(tZ_s,Z_1,\ldots,Z_{s-1};t,q)
=t^{\eta_s}\mathcal A_\eta(Z;t,q).
$$

On a descent $T_i$ swaps the labels. For equal letters it multiplies by $q$. The ascent rule follows from $T_i^2=(q-1)T_i+q$. To prove the orbit sum in Proposition 2.3(a), [WordEigen](../Papers/HKOYEPositivity/WordEigen.lean) uses symmetry to make the coordinates of the swapped $P_\rho$ constant on each orbit. The difference-operator eigenvalue selects the orbit of $\rho$ and the leading coefficient fixes the constant at one. [ASEPIdentity](../Papers/HKOYEPositivity/ASEPIdentity.lean) applies these laws to the actual queue construction, including when the alphabet is too small and both sides vanish.

## 3. Inverting the basis and making one circuit

### The inverse coefficient

In fixed length and degree, expand each monomial in the queue basis.

$$
Z^\gamma=\sum_\eta C_\eta(\gamma)\,\mathcal A_\eta(Z;t,q).
$$

Write $C(W)=C_\eta(\gamma)$ for the two-row array with top $\gamma$ and bottom $\eta$. Equal row sums express homogeneity. The empty array has coefficient one.

Set $s=\mu_1$. In dual Cauchy, take the $e_\lambda$ coefficient on the $X$ side and then the coordinate of $\mathcal A_{\mu'}$ on the $Z$ side. The monomial orbit contributes each distinct padded word once. Only the swapped Macdonald polynomial indexed by $\mu'$ contributes to that queue coordinate. Multiplying by $c_\mu$ gives Proposition 3.1.

$$
[e_\lambda]J_\mu=c_\mu\sum_{\gamma\in\mathrm{Orb}_s(\lambda)}C_{\mu'}(\gamma).
$$

If $\ell(\lambda)>s$, the orbit is empty. See [WordReduction](../Papers/HKOYEPositivity/WordReduction.lean) and [`elementary_reduction`](../Papers/HKOYEPositivity/ASEPIdentity.lean).

[WordDual](../Papers/HKOYEPositivity/WordDual.lean) derives the four rules in Lemma 3.2 by comparing coordinates. A bottom zero permits deletion if its top is zero, while a positive top above it forces vanishing. If every entry is positive, subtract one from every entry. Rotation gives $C(W)=t^{\eta_s-\gamma_s}C(RW)$, with a signed exponent. Finally the adjacent Hecke relation, using [WordHecke](../Papers/HKOYEPositivity/WordHecke.lean), splits a local comparison into passes, exchanges and splits.

### A step in the cyclic recurrence

After simplification, a reduced nonempty array has positive bottom entries and at least one top zero. Choose the **leftmost top zero of minimum height** $h$. Scan the other columns cyclically to the right. The statistic $d$ counts all columns with positive top and bottom at most $h$.

At a neighbor $(b,B)$ a pass swaps the two columns. Its weight is $q$ when $b>0$ and $B\le h$, and one otherwise. When the columns coincide, the mover continues on the right. A step ends with one of two operations on the adjacent pair $(0,h),(b,B)$.

| Operation | Condition | Result |
|---|---|---|
| Split at $a$ | $1\le a<b$ | $(a,h),(b-a,B)$ |
| Exchange | $b>0$ and $B>h$ | $(b,h),(0,B)$ |

Both operations contribute $q-1$. A balanced reduced array always permits a split. Its lower sum is at least the number of columns. The top has a zero, so some top entry must be at least two. [`Reduced.exists_split`](../Papers/HKOYEPositivity/RevisedSteps.lean) constructs a split at one, including when its target lies across the boundary.

Let $\beta_e$ count passes of weight $q$ strictly before the target of step $e$. Let $\varepsilon_e$ indicate a wrap. Moving the zero column across the boundary contributes $t^h$. A complete circuit with no exit returns to the same array with weight $q^dt^h$. Moving this term to the left gives Proposition 3.6.

$$
(1-q^dt^h)C(W)
=(q-1)\sum_e q^{\beta_e}t^{\varepsilon_e h}C(W_e).
$$

In [Cyclic](../Papers/HKOYEPositivity/Cyclic.lean), follow `CoeffRules.circuit`, `factored` and `cyclic`. At independent parameters $h>0$ makes the left factor nonzero. Later substitutions can make it vanish.

## 4. Paths and cancellation

A path records its initial word and a chronological list of steps. Between steps, deletions and subtractions are free. A branch with a positive entry over a bottom zero fails. A successful path ends at the empty array after reduction. Different orders of deleting double zeros lead to the same reduced state and number of subtractions, without extra multiplicities.

The geometric fact in Lemma 4.2 holds even for a prefix of steps. After $m$ simultaneous subtractions, the remaining bottom entries form a permutation of the positive column heights of $\mu$ with $m$ removed from each. If the current width is $s$, the step selects the cell

$$
u=(m+1,s-d),\qquad a(u)=d,\qquad L(u)=h.
$$

The interval for $d$ locates the selected cell among columns of height $h$ in the residual diagram. As long as the row stays the same, $d$ strictly increases. Otherwise the next selected row has a larger index. Each step therefore selects a fresh cell and every prefix has length at most $n$. See [Cells](../Papers/HKOYEPositivity/Cells.lean), [PathDetails](../Papers/HKOYEPositivity/PathDetails.lean) and [`Exit.advance_arm`](../Papers/HKOYEPositivity/RevisedIdentities.lean). [Enumeration](../Papers/HKOYEPositivity/Enumeration.lean) uses the bound to enumerate paths. The initial word and ordered step labels determine the record.

Let $U(\pi)$ be the selected cells of a successful path. Each denominator $1-q^dt^h$ along the path has its own matching factor in $c_\mu$. Cancelling in the independent field gives Theorem 1.4.

$$
[e_\lambda]J_\mu=
\sum_{\pi\in\mathcal P_{\mu,\lambda}}
\prod_{u\in U(\pi)}(q-1)q^{\beta_u}t^{\varepsilon_u L(u)}
\prod_{u\in\mu\setminus U(\pi)}(1-q^{a(u)}t^{L(u)}).
$$

[`Trace.cancel_hooks`](../Papers/HKOYEPositivity/CellWeights.lean) performs the cancellation. [PathBridge](../Papers/HKOYEPositivity/PathBridge.lean) passes from the recurrence to the cleared sum. The final step is [`elementary_pathSum`](../Papers/HKOYEPositivity/ASEPIdentity.lean). [IntegralCoordinates](../Papers/HKOYEPositivity/IntegralCoordinates.lean) lifts the coordinates to $\mathbb Z[q][t]$ and proves uniqueness by injectivity at independent $q,t$. [IntegralSpecialization](../Papers/HKOYEPositivity/IntegralSpecialization.lean) identifies their evaluations with the coordinates of `macdonaldJAt`. These polynomial representatives allow dependent substitutions without a map on the entire fraction field.

Three examples show where the cancellation matters.

- In Example 3.7, $\mu=\lambda=(2)$. The words $02$ and $20$ above $11$ each admit one split. Only $20$ wraps. Their inverse coefficients have common denominator $1-qt$. Multiplying the sum by $(1-t)(1-qt)$ gives $(q-1)(1-t^2)$. At $t=q^{-1}$ the original denominator vanishes, yet $[e_2]F_{(2),1}=1+q$. See [CyclicExamples](../Papers/HKOYEPositivity/CyclicExamples.lean).
- In Example 4.3 the path from top word $3103$ selects $(1,3)$ then $(1,2)$ in $(4,2,1)$. For the square $(2,2)$, one subtraction moves the selected cell to row two. See [TableExamples](../Papers/HKOYEPositivity/TableExamples.lean) and [PathExamples](../Papers/HKOYEPositivity/PathExamples.lean).
- Figure 3 and Example 4.4 have three successes for $\mu=(2,1)$ and $\lambda=(3)$. Two start at $30$ and one at $03$. [PathArithmetic](../Papers/HKOYEPositivity/PathArithmetic.lean) combines their terms to obtain $(q-1)(1-t)(1-t^3)$.

At $q=1$ every nonempty path contributes zero. The empty path requires top word $\mu'$. This gives $P_\mu(X;1,t)=e_{\mu'}$ in [OrdinarySpecializations](../Papers/HKOYEPositivity/OrdinarySpecializations.lean), as in Remark 4.5.

## 5. Sorting, positivity and Jack limits

### Why two shapes can give the same vector

The normalization of the modified form is

$$
\widetilde H_\mu[X;q,t]=t^{N(\mu)-n}J_\mu[X/(1-t^{-1});q,t^{-1}].
$$

The brackets denote plethystic substitution. For example, $(q^k-1)X$ multiplies $p_j[X]$ by $q^{kj}-1$. Conversion and homogeneity give Lemma 2.1.

$$
q^{kN(\mu)}J_\mu[X;q,q^{-k}]
=\widetilde H_\mu[(q^k-1)X;q,q^k].
$$

See [PlethysticNotation](../Papers/HKOYEPositivity/PlethysticNotation.lean) and [`macdonaldJAt_negative_modified`](../Papers/HKOYEPositivity/MacdonaldF.lean). The positive power on the right belongs to the **modified** form.

Pad the rows through $n+1$ and put $y_i=\mu_i+k(i-1)$. Summing each row of the diagram alphabet gives

$$
(1-q)B_\mu(q,q^k)=\sum_{i=1}^{n+1}\bigl(q^{k(i-1)}-q^{y_i}\bigr).
$$

Lemma 5.1 is an equivalence for formal $q$ and positive $k$.

- **From the multiset to the vector.** Equal multisets of the $y_i$ give equal values of every $p_j[B_\mu]$ by replacing $q$ with $q^j$. Theorem 2.2 applies to the tail of each Schur label. The Laurent coefficients can be evaluated at $t=q^k$. All modified Schur coordinates therefore agree. Lemma 2.1 gives equality of the normalized vectors.
- **From the vector to the multiset.** The alphabet map multiplying $p_j$ by $q^{kj}-1$ is invertible for $j>0$. For $n\ge2$ the modified Schur coefficient at $(n-1,1)$ is $B_\mu-1$, so equality of vectors recovers $B_\mu$. In degrees zero and one the partition is unique. Comparing coefficients in the displayed polynomial recovers each exponent multiplicity and hence a permutation of the $n+1$ indices.

[MacdonaldSpecialization](../Papers/HKOYEPositivity/MacdonaldSpecialization.lean) treats specialization of the interpolant. [Rearrangement](../Papers/HKOYEPositivity/Rearrangement.lean) proves the equivalence, including ties and the padded row.

### A shape with positive factors

Sort $y$ weakly increasingly to $z$ and set $\sigma_i=z_i-k(i-1)$. The padded row gives the maximum $kn$ because $\mu_i\le n-i+1$ and $k\ge1$. A gap larger than $k$ between consecutive sorted values would require the original sequence to cross that gap in one upward step, whereas $y_{i+1}-y_i\le k$. Thus $\sigma_{n+1}=0$, the rows sum to $n$, and $0\le\sigma_i-\sigma_{i+1}\le k$. This is Lemma 5.2 in [SortedRows](../Papers/HKOYEPositivity/SortedRows.lean).

For a cell in column $j$, the $a+1$ columns from $j$ to the end of its row have $L$ possible heights. The drop bound permits at most $k$ columns of each height, so $a+1\le kL$. Conversely, for any strict drop take the first cell beyond the next row. Its inclusive leg is one and its arm is the drop minus one. This proves both directions of Lemma 5.3. See [TailColumns](../Papers/HKOYEPositivity/TailColumns.lean) and [CellCriterion](../Papers/HKOYEPositivity/CellCriterion.lean).

Now compute paths on $\sigma$ with target $\lambda$ unchanged. Allocate $q^{kL}/(q-1)$ to each cell. Write $[m]_q=\sum_{j=0}^{m-1}q^j$.

| Cell | Normalized factor |
|---|---|
| Selected | $q^{\beta+k(1-\varepsilon)L}$ |
| Untouched | $(q^{kL}-q^a)/(q-1)=q^a[kL-a]_q$ |

The second identity as a natural polynomial needs $a\le kL$. Equality makes the factor zero. For $a>kL$ the original factor instead has coefficient $-1$ throughout $kL\le j<a$. [UnsortedTerms](../Papers/HKOYEPositivity/UnsortedTerms.lean) treats the weak bound and gives a signed example. The sorted shape satisfies the strict bound throughout.

[NegativeWitness](../Papers/HKOYEPositivity/NegativeWitness.lean) constructs the polynomial on the sorted shape. [NormalizedVector](../Papers/HKOYEPositivity/NormalizedVector.lean) proves `elementary_cleared`, `normalizedF_paths`, `hkoy` and `wilson`. None of these conclusions has a degree bound.

For $\mu=(3)$ and $k=1$, sorting sends $(3,1,2,3)$ to $(1,2,3,3)$ and gives $\sigma=(1,1,1)$. Only target $(3)$ has an initial word, with a single empty path. Its unused cells give $[3]_q[2]_q[1]_q=1+2q+2q^2+q^3$. See [MarkingExamples](../Papers/HKOYEPositivity/MarkingExamples.lean).

### Markings and limits

A mark on an untouched cell is an integer in $[a,kL)$. Its contribution to the weight is that integer. Add the exponents of all selected cells. [Marked](../Papers/HKOYEPositivity/Marked.lean) proves that the coefficient of $q^j$ counts markings of total weight $j$ as in Corollary 5.5. The empty path in degree zero has exactly one marking, of weight zero. For $\mu=\lambda=(2)$ and $k=2$, the four markings have weights $0,1,2,3$.

[JackLimit](../Papers/HKOYEPositivity/JackLimit.lean) and [JackVector](../Papers/HKOYEPositivity/JackVector.lean) use punctured real neighborhoods of one. Set $q=t^\alpha$ and divide by $(1-t)^n$. For **every real** $\alpha$, a selected factor tends to $-\alpha$ and an untouched factor to $\alpha a+L$. This gives equation (33) of Remark 5.7 on the original diagram.

$$
[e_\lambda]J_\mu^{(\alpha)}
=\sum_{\pi\in\mathcal P_{\mu,\lambda}}(-\alpha)^{|U(\pi)|}
\prod_{u\in\mu\setminus U(\pi)}\bigl(\alpha a(u)+L(u)\bigr).
$$

For $t=q^{-k}$ the appropriate denominator is $(q-1)^n$. The ratio $(1-t)/(q-1)$ tends to $k$ and $q^{kN}$ tends to one. Corollary 5.6 gives

$$
\widehat J_\mu^{(k)}=k^n J_\mu^{(-1/k)},\qquad
[e_\lambda]\widehat J_\mu^{(k)}
=\sum_{\pi\in\mathcal P_{\sigma,\lambda}}\prod_{u\in\sigma\setminus U(\pi)}(kL(u)-a(u)).
$$

The sorted product counts all markings. The corresponding original-shape sum can have negative terms. Both limits are statements about convergence, independent of the convention for division by zero in a field.

## 6. Reciprocity, unimodality and the second specialization

### Symmetry of the normalized coefficients

Let $w(q)=[e_\lambda]F_{\mu,k}$ and set

$$
D=\sum_{u\in\mu}(kL(u)+a(u)-1).
$$

[ConcludingReciprocity](../Papers/HKOYEPositivity/ConcludingReciprocity.lean) combines the simultaneous inversion identity of ordinary $P_\mu$ with inversion of every hook factor. Clearing the negative powers before specialization yields $w(q)=q^D w(q^{-1})$. Coefficients agree at $j$ and $D-j$ for $0\le j\le D$ and vanish above $D$. Zero slots at the ends are allowed, so $D$ need not be the degree.

The individual positive terms need not share a center. For $\mu=\lambda=(2)$ and $k=2$ the distinct terms $q^2(1+q)$ and $1+q$ have centers $5/2$ and $1/2$. Their sum is unimodal. This example explains why symmetry of each term alone cannot justify a common-center proof.

[`positiveElementary_unimodal`](../Papers/HKOYEPositivity/SpectrumSummary.lean) treats $0\le n\le11$ and $1\le k\le5$. It identifies the elementary coordinate polynomials at independent parameters, compares adjacent coefficients through the middle and uses reciprocity for the other half. See the [certificate guide](CERTIFICATES.md). General unimodality remains open.

### The chromatic implication

[ChromaticImplication](../Papers/HKOYEPositivity/ChromaticImplication.lean) formalizes the observation in the concluding remarks. For $n>0$, `Chromatic.Question.implies_positive` assumes the ordered-set-partition expansion proposed by Haglund, Kim, Oh and Yoo and the needed graph positivity statement `HikitaInput`. At positive integer $k$, the binomial weights become natural numbers. The graph premise gives nonnegativity and the signed path limit independently gives integrality. The direct proof of Corollary 5.6 uses no graph premise. Constructing the requested expansion remains a separate question.

### Positive powers

For $t=q^k$ dividing the path formula by $(1-q)^n$ leaves a sign $(-1)^{|U|}$. Selected cells contribute $q^{\beta+k\varepsilon L}$ and untouched cells contribute $[a+kL]_q$. [ConcludingSigns](../Papers/HKOYEPositivity/ConcludingSigns.lean) proves that for $\mu=\lambda=(2)$ the elementary quotient equals $-[2k]_q$. When $k>0$ its constant coefficient is negative. Haglund's equation (2) concerns **Schur** coefficients, so this calculation leaves the conjecture open.

## Earlier draft supplement

The earlier draft also studied Laurent block expansions of the independent Schur coordinates. [PositivePower](../Papers/HKOYEPositivity/PositivePower.lean) proves that such an expansion implies equation (2). [SmallDegrees](../Papers/HKOYEPositivity/SmallDegrees.lean) supplies the witnesses for $n\le9$ with no upper bound on $k$. The [certificate guide](CERTIFICATES.md) distinguishes these computations from the Section 6 calculation. The [semantic guide](SEMANTICS.md) explains the positive-degree premise in the earlier draft's auxiliary column argument.

Other retained calculations include the [degree-nine path count](../Papers/HKOYEPositivity/PathTotal.lean), [independent consistency checks](../Papers/HKOYEPositivity/PathChecks.lean) and [worked tables](../Papers/HKOYEPositivity/TableExamples.lean). For instance, $\mu=(5,2)$ and $k=2$ give $\sigma=(4,2,1)$. At target $(3,3,1)$ the [eight paths](../Papers/HKOYEPositivity/JackApplications.lean) give $q^5[2]_q^4[3]_q^2[5]_q$, whose value at one is 720. These counts belong to the earlier draft.

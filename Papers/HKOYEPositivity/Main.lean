module

public import Papers.HKOYEPositivity.OrdinaryLimits
public import Papers.HKOYEPositivity.StableEvaluation
public import Papers.HKOYEPositivity.RevisedSteps
public import Papers.HKOYEPositivity.RevisedIdentities
public import Papers.HKOYEPositivity.Rearrangement
public import Papers.HKOYEPositivity.CellCriterion
public import Papers.HKOYEPositivity.MarkingExamples
public import Papers.HKOYEPositivity.ConcludingReciprocity
public import Papers.HKOYEPositivity.ConcludingSigns
public import Papers.HKOYEPositivity.ChromaticImplication
public import Papers.HKOYEPositivity.SpectrumSummary
public import Papers.HKOYEPositivity.QueueOscillator
public import Papers.HKOYEPositivity.BlockCases
public import Papers.HKOYEPositivity.IntegralUniqueness
public import Papers.HKOYEPositivity.RestrictedSupport
public import Papers.HKOYEPositivity.GenuineBlocks
public import Papers.HKOYEPositivity.RangedBlocks
public import Papers.HKOYEPositivity.Cells
public import Papers.HKOYEPositivity.FullRemainder
public import Papers.HKOYEPositivity.GeneralBlocks
public import Papers.HKOYEPositivity.SmallDegrees
public import Papers.HKOYEPositivity.HookExamples
public import Papers.HKOYEPositivity.TableExamples
public import Papers.HKOYEPositivity.JackExamples
public import Papers.HKOYEPositivity.JackLimit
public import Papers.HKOYEPositivity.FixedBlocks
public import Papers.HKOYEPositivity.FixedCatalog
public import Papers.HKOYEPositivity.PathBridge
public import Papers.HKOYEPositivity.CyclicExamples
public import Papers.HKOYEPositivity.PathTotal
public import Papers.HKOYEPositivity.Marked
public import Papers.HKOYEPositivity.Cyclic
public import Papers.HKOYEPositivity.BlockSummary
public import Papers.HKOYEPositivity.BlockExamples
public import Papers.HKOYEPositivity.BlockSeparation
public import Papers.HKOYEPositivity.PathExamples
public import Papers.HKOYEPositivity.SortedRows
public import Papers.HKOYEPositivity.BlockExpansion
public import Papers.HKOYEPositivity.WordHecke
public import Papers.HKOYEPositivity.WordDual
public import Papers.HKOYEPositivity.WordBlocks
public import Papers.HKOYEPositivity.ProductBounds
public import Papers.HKOYEPositivity.RealObstruction
public import Papers.HKOYEPositivity.RowContent
public import Papers.HKOYEPositivity.PositiveThree
public import Papers.HKOYEPositivity.IntroExamples
public import Papers.HKOYEPositivity.PrincipalMajor
public import Papers.HKOYEPositivity.IntegralCoordinates
public import Papers.HKOYEPositivity.QueueCatalog
public import Papers.HKOYEPositivity.HaglundHook
public import Papers.HKOYEPositivity.TwoColumns
public import Papers.HKOYEPositivity.PositiveSigns
public import Papers.HKOYEPositivity.GarsiaTesler
public import Papers.HKOYEPositivity.OrdinaryDefinition
public import Papers.HKOYEPositivity.OrdinarySpecializations
public import Papers.HKOYEPositivity.QueueBasis
public import Papers.HKOYEPositivity.CauchyProduct
public import Papers.HKOYEPositivity.ModifiedTwo
public import Papers.HKOYEPositivity.StableHook
public import Papers.HKOYEPositivity.JackApplications
public import Papers.HKOYEPositivity.IntegralBackground
public import Papers.HKOYEPositivity.PositiveQuotient
public import Papers.HKOYEPositivity.QueueTwoBridge
public import Papers.HKOYEPositivity.QueueBijection
public import Papers.HKOYEPositivity.KostkaRectangle
public import Papers.HKOYEPositivity.BlockBoundaries
public import Papers.HKOYEPositivity.MultiplicityOne
public import Papers.HKOYEPositivity.ResidualDegrees
public import Papers.HKOYEPositivity.ResidualFactors
public import Papers.HKOYEPositivity.HistoricalDivisions
public import Papers.HKOYEPositivity.WordRingBasis
public import Papers.HKOYEPositivity.SectionSevenExtras
public import Papers.HKOYEPositivity.PathArithmetic
public import Papers.HKOYEPositivity.PlethysticNotation
public import Papers.HKOYEPositivity.QueueHeight
public import Papers.HKOYEPositivity.QueuePositions
public import Papers.HKOYEPositivity.QueueSpecialization
public import Papers.HKOYEPositivity.RowIdentities
public import Papers.HKOYEPositivity.TailColumns
public import Papers.HKOYEPositivity.UnsortedTerms
public import Papers.HKOYEPositivity.PathChecks
public import Papers.HKOYEPositivity.PathDetails
public import Papers.HKOYEPositivity.RationalAlphabet

/-! # Path geometry and the supplementary block criterion for integral Macdonald polynomials

The targets below state the precise results independently of the proof terms.
The earlier draft's block criterion applies to any integer polynomial in q and t.
-/

public section

namespace LeanSF.HKOYEPositivity

open LaurentPolynomial

/-- All three assertions about cells along any finite sequence of steps. -/
@[expose] def PathCells : Prop :=
  ∀ {n : ℕ} (μ : Nat.Partition n) (γ : ℕ → ℕ) {es : List Exit} {b : Bool},
    Trace b 0 (initialColumns (YoungDiagram.ofPartition μ) γ) es →
    let D := YoungDiagram.ofPartition μ
    (∀ e ∈ es, e.src.length = D.rowLen e.row ∧
      (e.src.map Prod.snd).Perm (residualHeights D e.row) ∧
      (residualHeights D e.row).Pairwise (· ≥ ·) ∧
      e.cell ∈ D ∧ D.colLen e.cell.2 - e.cell.1 = e.h ∧
      D.rowLen e.cell.1 - e.cell.2 - 1 = e.arm ∧
      e.beta ≤ e.arm ∧ (e.epsilon = 0 ∨ e.epsilon = 1)) ∧
    (es.map Exit.cell).Nodup ∧ es.length ≤ n

/-- Specialization of every block allowed in the earlier draft. -/
@[expose] def BlockSpecialization : Prop :=
  ∀ (B : Block) (k : ℕ), 1 ≤ k →
    specialize k B.polynomial =
      (1 - T 1) ^ B.r * natLaurent (descendingWitness (↑(k * B.b) + B.c) B.r)

/-- Positive-power criterion for any integer polynomial admitting the specified
expansion, including zero and the case of total length zero. -/
@[expose] def BlockCriterion : Prop :=
  ∀ {n : ℕ} (p : Polynomial (Polynomial ℤ)), HasBlockExpansion n (extendCoeffs p) →
    ∀ k : ℕ, 1 ≤ k → ∃ w : Polynomial ℕ, p.eval (Polynomial.X ^ k) =
      (1 - Polynomial.X) ^ n * w.map (Nat.castRingHom ℤ)

/-- Combinatorial part of the sorting lemma with all n+1 coordinates. -/
@[expose] def ShiftedRows : Prop :=
  ∀ {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k),
    shifted (sigma μ hk) k = shifted μ k ∘ Tuple.sort (shifted μ k) ∧
    partitionPaddedRow (sigma μ hk) n = 0 ∧
    (∀ i : ℕ, partitionPaddedRow (sigma μ hk) i ≤ partitionPaddedRow (sigma μ hk) (i+1) + k) ∧
    (∀ i : ℕ, partitionPaddedRow (sigma μ hk) (i+1) ≤ partitionPaddedRow (sigma μ hk) i)

/-- Consecutive row bounds imply the strict cell inequality. -/
@[expose] def ArmBound : Prop :=
  ∀ (D : YoungDiagram) {k : ℕ}, (∀ i, D.rowLen i ≤ D.rowLen (i+1) + k) →
    ∀ u : ℕ × ℕ, u ∈ D → D.rowLen u.1 - u.2 - 1 < k * (D.colLen u.2 - u.1)

/-- Number of successful paths over all ordered pairs in degree nine. -/
@[expose] def PathNine : Prop :=
  (∑ μ : Nat.Partition 9, ∑ ν : Nat.Partition 9, (pairPaths μ ν).length) = 6773684

/-- Polynomial identity on the sorted diagram under the negative specialization. -/
@[expose] def NegativePathNormalization : Prop :=
  ∀ {n k : ℕ} {α : Type} (μ : Nat.Partition n)
    (hk : 1 ≤ k) (toRow : α → ℕ → ℕ) (orbit : List α),
    let D := YoungDiagram.ofPartition (sigma μ hk)
    T 1 ^ (k * rowWeight D) * pathSum (T 1) (T (-(k : ℤ))) D toRow orbit =
      (T 1 - 1) ^ n * natLaurent (sortedWitness μ hk toRow orbit)

/-- Weight enumeration for each finite set of initial words. -/
@[expose] def MarkedEnumeration : Prop :=
  ∀ {α : Type} (D : YoungDiagram) (k : ℕ) (toRow : α → ℕ → ℕ)
    {orbit : List α}, orbit.Nodup → ∀ j : ℕ,
    (positivePathSum (Polynomial.X : Polynomial ℕ) k D toRow orbit).coeff j =
      Fintype.card {p : MarkedPath D k toRow orbit // markWeight p.2 = j}

open Certificate Certificate.Separation

/-- The candidate table has a positive-block expansion at every index. -/
@[expose] def CertifiedTables : Prop :=
  ∀ {n : ℕ}, n ≤ 9 → ∀ μ ν : Nat.Partition n,
    HasBlockExpansion n (((tableByDegree n).row (partitionRows μ)).laurent (partitionRows ν))

/-- The two fixed-leg obstructions from an earlier draft, checked on the candidate table. -/
@[expose] def FixedObstructions : Prop :=
  (¬ FixedBlocks 6 (legs [4,2]) ((table6.row [4,2]).laurent [2,2,2])) ∧
    (¬ FixedBlocks 6 (legs [3,2,1]) ((table6.row [3,2,1]).laurent [2,2,1,1]))

open CoefficientField SymmetricFunction

/-- The complete statement in small degrees with the field equality, the
integral numerator, and the natural quotient all referring to the same p. -/
@[expose] def ThroughNine : Prop :=
  ∀ {n : ℕ}, n ≤ 9 → ∀ μ ν : Nat.Partition n, ∃ p : Certificate.Poly,
    Certificate.realize p = hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ∧
    HasBlockExpansion n (extendCoeffs p) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ w : Polynomial ℕ, p.eval (Polynomial.X ^ k) =
      (1 - Polynomial.X) ^ n * w.map (Nat.castRingHom ℤ)

/-- One block expansion per pair proves Haglund's conjecture (2) through degree nine for all positive k. -/
theorem through_nine : ThroughNine := by
  intro n hn μ ν
  obtain ⟨p, he, hb⟩ := block_through_nine hn μ ν
  exact ⟨p, he, hb, blockExpansion_positive p hb⟩

/-- The integer checks recover the integral form over independent parameters. -/
@[expose] def TableIdentity : Prop :=
  ∀ {n : ℕ}, n ≤ 9 → ∀ μ : Nat.Partition n, Certificate.candidate μ = macdonaldJ μ

/-- Positive blocks along the full diagonal. -/
@[expose] def DiagonalBlocks : Prop := ∀ {n : ℕ} (μ : Nat.Partition n), BlockCase μ μ

/-- Positive blocks for the single-column coordinate of each shape. -/
@[expose] def ColumnBlocks : Prop :=
  ∀ {n : ℕ} (μ : Nat.Partition n), BlockCase μ (Nat.Partition.indiscrete n).conjugate

open scoped Classical

/-- The hook quotient as a descent generating polynomial. -/
@[expose] def TableauHookQuotient : Prop :=
  ∀ {n : ℕ} (μ : Nat.Partition n),
    tableauHookQuotient μ = ∑ x : QtKostka.SYT μ, q ^ tableauMajor x

/-- Positive blocks for every coordinate of a single row. -/
@[expose] def RowBlocks : Prop :=
  ∀ {n : ℕ} (μ : Nat.Partition n), BlockCase (Nat.Partition.indiscrete n) μ

/-- Extract the complete set of dual recurrences from the polynomial laws. -/
@[expose] def InverseRules : Prop :=
  ∀ {K : Type} [Field K] {q t : K} {A : ASEP.WordBasis K},
    ASEP.Laws q t A → q ≠ 0 → CoeffRules q t (ASEP.coeff A)

/-- Independent integral coordinates with their actual path weights. -/
@[expose] def IndependentExpansion : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n),
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν =
      pathSum q t D wordRow (orbitWords (D.rowLen 0) ν)

/-- The polynomial identities for the actual basis. -/
@[expose] def QueueBasisLaws : Prop := ASEP.Laws q t asep

/-- Orbit identification, including empty alphabets. -/
@[expose] def QueueOrbit : Prop :=
  ∀ {n : ℕ} (s : ℕ) (μ : Nat.Partition n),
    finiteSwappedP s μ = ∑ w ∈ (orbitWords s μ).toFinset, ASEP.decode s (MLQ.queues q t w)

/-- One Laurent interpolant for the entire stable range. -/
@[expose] def StableSchur : Prop :=
  ∀ {r : ℕ} (δ : Nat.Partition r),
    ∃ K : Symmetric, HasIntegralLaurentCoefficients K ∧
      ∀ (n : ℕ) (hn : r + partitionPaddedRow δ 0 ≤ n) (μ : Nat.Partition n),
        hallForm RationalFunction (modifiedMacdonald μ)
          (schur RationalFunction (stablePartition δ hn)) = scalarAlphabet (partitionB μ) K

/-- Positive powers, with a hook Schur index. -/
@[expose] def PositiveHooks : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n), IsHookPartition ν →
    ∀ (k : ℕ), 1 ≤ k → HaglundCase μ ν k

/-- Positive powers, with a Macdonald shape of width at most two. -/
@[expose] def PositiveTwoColumns : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n), partitionLength μ.conjugate ≤ 2 →
    ∀ (k : ℕ), 1 ≤ k → HaglundCase μ ν k

/-- Number of distinct queues of the specified type. -/
@[expose] def QueueCount : Prop := (MLQ.displaySet [0,2,2,3,0,1]).card = 84

/-- All elementary coefficients of the actual normalized integral form
have unique natural polynomial representatives. -/
@[expose] def ElementaryPositivity : Prop :=
  ∀ {n k : ℕ} (μ ν : Nat.Partition n), 1 ≤ k →
    ∃! p : Polynomial ℕ, naturalAt q p =
      (elementaryBasis RationalFunction n).repr (normalizedF μ k q) ν

/-- The Schur version of the negative specialization. -/
@[expose] def WilsonPositivity : Prop :=
  ∀ {n k : ℕ} (μ ν : Nat.Partition n), 1 ≤ k →
    ∃! p : Polynomial ℕ, naturalAt q p =
      hallForm RationalFunction (normalizedF μ k q).val (schur RationalFunction ν)

/-- The formula for F in terms of the modified polynomial. -/
@[expose] def ModifiedSpecialization : Prop :=
  ∀ {n k : ℕ} (μ : Nat.Partition n), 1 ≤ k →
    (normalizedF μ k q).val =
      ((q-1)^n)⁻¹ • letterMinusOneAlphabet RationalFunction (q^k)
        (modifiedMacdonaldAt μ q (q^k))

/-- Permuting shifted parts preserves the entire vector. -/
@[expose] def RearrangedSpecialization : Prop :=
  ∀ {n k : ℕ} {K : Type} [Field K] [Algebra ℚ K] (x : K), x ≠ 0 →
    ∀ (μ ρ : Nat.Partition n) (e : Equiv.Perm (Fin (n+1))),
      shifted μ k = shifted ρ k ∘ e → normalizedF μ k x = normalizedF ρ k x

/-- Positive formula on the actual orbit, after sorting. -/
@[expose] def NormalizedPaths : Prop :=
  ∀ {n k : ℕ} {K : Type} [Field K] [Algebra ℚ K] (x : K), x ≠ 0 → x ≠ 1 →
    ∀ (μ ν : Nat.Partition n) (hk : 1 ≤ k),
      let D := YoungDiagram.ofPartition (sigma μ hk)
      (elementaryBasis K n).repr (normalizedF μ k x) ν =
        positivePathSum x k D wordRow (orbitWords (D.rowLen 0) ν)

/-- Every weight in the actual elementary coefficient counts marked paths. -/
@[expose] def NormalizedMarks : Prop :=
  ∀ {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k) {p : Polynomial ℕ},
    naturalAt q p = (elementaryBasis RationalFunction n).repr (normalizedF μ k q) ν →
    ∀ j : ℕ, let D := YoungDiagram.ofPartition (sigma μ hk)
    p.coeff j =
      Fintype.card {v : MarkedPath D k wordRow (orbitWords (D.rowLen 0) ν) // markWeight v.2 = j}

/-- Negative Jack limit as a count. -/
@[expose] def JackCount : Prop :=
  ∀ {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k),
    let D := YoungDiagram.ofPartition (sigma μ hk)
    (elementaryBasis ℝ n).repr (jackHat μ k) ν =
      (Fintype.card (MarkedPath D k wordRow (orbitWords (D.rowLen 0) ν)) : ℝ)

/-- Product of the cardinalities of available mark intervals. -/
@[expose] def JackProduct : Prop :=
  ∀ {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k),
    let D := YoungDiagram.ofPartition (sigma μ hk)
    (elementaryBasis ℝ n).repr (jackHat μ k) ν =
      (((orbitPaths D wordRow (orbitWords (D.rowLen 0) ν)).map
        (fun p => ∏ u ∈ unused D p.2, (k * cellHeight D u - cellArm D u))).sum : ℕ)

/-- Equality between the two limit vectors. -/
@[expose] def JackScale : Prop :=
  ∀ {n k : ℕ} (μ : Nat.Partition n), 1 ≤ k →
    jackHat μ k = (k : ℝ)^n • jackJ μ (-1 / (k : ℝ))

/-- Jack formula for all real parameters, before sorting. -/
@[expose] def JackParameter : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n) (a : ℝ),
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis ℝ n).repr (jackJ μ a) ν =
      jackPathSum a D wordRow (orbitWords (D.rowLen 0) ν)

/-- The original Schur quotient in the entire certified range. -/
@[expose] def HaglundQuotient : Prop :=
  ∀ {n : ℕ}, n ≤ 9 → ∀ (μ ν : Nat.Partition n) (k : ℕ), 1 ≤ k →
    ∃ w : Polynomial ℕ, naturalAt q w =
      hallForm RationalFunction (macdonaldJAt μ q (q^k)) (schur RationalFunction ν) /
        (1-q)^n

/-- The integral criterion agrees with the field statement at every exponent. -/
@[expose] def HaglundEquivalence : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n) (k : ℕ),
    HaglundCase μ ν k ↔ ∃ w : Polynomial ℕ, naturalAt q w =
      hallForm RationalFunction (macdonaldJAt μ q (q^k)) (schur RationalFunction ν) /
        (1-q)^n

/-- Every monomial coordinate is represented by an integer polynomial. -/
@[expose] def MonomialIntegrality : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n),
    ∃! p : Certificate.Poly, Certificate.realize p =
      (monomialBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν

/-- Both ordinary Kostka conditions in the positive-power case. -/
@[expose] def MultiplicityOne : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n),
    kostkaNumber μ ν = 1 ∨ kostkaNumber ν.conjugate μ.conjugate = 1 →
    ∀ (k : ℕ), 1 ≤ k → HaglundCase μ ν k

/-- The block criterion in the direct orientation. -/
@[expose] def FirstBlocks : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n), kostkaNumber μ ν = 1 → BlockCase μ ν

/-- The block criterion in the conjugate orientation. -/
@[expose] def SecondBlocks : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n),
    kostkaNumber ν.conjugate μ.conjugate = 1 → BlockCase μ ν

open Certificate.Statistics

/-- Exact polynomial degrees before recovering the residual coefficients. -/
@[expose] def ResidualBidegree : Prop :=
  ∀ {s : Split} {k : Key}, (k,s) ∈ splits →
    ∀ {r : Residual}, r ∈ (entry k).terms →
    (exchange r.expr.poly).natDegree ≤ (exchange s.target.poly).natDegree ∧
      r.expr.poly.natDegree ≤ s.target.poly.natDegree

/-- Inverting the word basis yields the independent elementary coefficient. -/
@[expose] def Reduction : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n),
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν =
      macdonaldC μ * ((orbitWords (D.rowLen 0) ν).map
        (fun w => ASEP.coeff asep (initialColumns D (wordRow w)))).sum

/-- A complete circuit gives the normalized recurrence for any reduced
balanced array, including a moving zero at the first position. -/
@[expose] def CyclicStep : Prop :=
  ∀ (m : ℕ) (W : Columns), Balanced W → Reduced W →
    ASEP.coeff asep W =
      ((allExits m W).map (fun e => stepWeight q t e * ASEP.coeff asep e.dest)).sum

/-- Proposition 3.6 for the actual basis over the independent field. -/
theorem asep_cyclic : CyclicStep :=
  asep_rules.cyclic CoeffRules.independent_denominator

/-- The polynomial specialization of the integral coefficients at q equal to one. -/
@[expose] def IntegralAtOne : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n),
    let D := YoungDiagram.ofPartition μ
    (elementaryPolynomial μ ν).map (Polynomial.evalRingHom 1) =
      if ν = μ.conjugate then
        ∏ u ∈ D.cells, (1 - (Polynomial.X : Polynomial ℤ) ^ cellHeight D u) else 0

/-- The corresponding evaluation of the monic polynomial. -/
@[expose] def MonicAtOne : Prop :=
  ∀ {n : ℕ} (μ : Nat.Partition n),
    macdonaldPAt μ 1 t (hookProductAt_one_ne_zero μ) =
      elementaryProduct RationalFunction μ.conjugate

/-- Adding a common full column to the source and target. -/
@[expose] def ColumnExtension : Prop :=
  ∀ {n : ℕ} {μ ν : Nat.Partition n}, BlockCase μ ν → ∀ (N : ℕ)
    (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N),
      BlockCase (partitionColumnShift N μ hμ) (partitionColumnShift N ν hν)

/-- The initial divisions for every nonzero table entry in degrees two
through nine, including the exact sizes of the two branches. -/
@[expose] def InitialDivisions : Prop :=
  selected.Nodup ∧ selected.length = 900 ∧ (selected.filter direct).length = 707 ∧
    residuals.length = 193 ∧
    ∀ k ∈ selected, ∃ μ ν : Nat.Partition k.1, shapeKey μ ν = k ∧
      hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ≠ 0 ∧
      ∃ l r, r ≠ 0 ∧ Exhaustive (schurPolynomial μ ν) l r


/-! ## Results of the six-section revision -/

/-- The diagonal parameters recover the Schur basis. -/
@[expose] def DiagonalOrdinary : Prop :=
  ∀ {n : ℕ} (μ : Nat.Partition n),
    macdonaldPAt μ t t (hookProductAt_diagonal_ne_zero μ) = schur RationalFunction μ

/-- The zero horizontal parameter recovers the Hall–Littlewood basis. -/
@[expose] def ZeroOrdinary : Prop :=
  ∀ {n : ℕ} (μ : Nat.Partition n),
    macdonaldPAt μ 0 t (hookProductAt_zero_ne_zero μ) = hallLittlewoodP μ

/-- The stable diagram evaluation determines the bounded interpolant. -/
@[expose] def UniqueStableEvaluation : Prop :=
  ∀ {r : ℕ} (δ : Nat.Partition r),
    ∃! K : Symmetric, degree K ≤ r ∧ HasIntegralLaurentCoefficients K ∧
      ∀ (n : ℕ) (hn : r + partitionPaddedRow δ 0 ≤ n) (μ : Nat.Partition n),
        hallForm RationalFunction (modifiedMacdonald μ)
          (schur RationalFunction (stablePartition δ hn)) =
          scalarAlphabet (partitionB μ) K

/-- There is always a legal split on a reduced balanced array. -/
@[expose] def SplitExists : Prop :=
  ∀ {W : Columns}, Reduced W → Balanced W → ∀ m : ℕ,
    ∃ e ∈ allExits m W, 2 ≤ e.target.1 ∧ e.label = (e.index, some 1)

/-- Rearranging the shifted coordinates characterizes equality. -/
@[expose] def ShiftCriterion : Prop :=
  ∀ {n k : ℕ} (μ ν : Nat.Partition n), 1 ≤ k →
    (normalizedF μ k q = normalizedF ν k q ↔
      ∃ e : Equiv.Perm (Fin (n+1)), shifted ν k = shifted μ k ∘ e)

/-- The adjacent row condition is equivalent to the full arm bound. -/
@[expose] def RowGapCriterion : Prop :=
  ∀ (D : YoungDiagram) (k : ℕ), (∀ i, D.rowLen i ≤ D.rowLen (i+1) + k) ↔
    (∀ u ∈ D, cellArm D u < k * cellHeight D u)

/-- Each coefficient agrees with its reflection across the indicated center. -/
@[expose] def ReflectedCoefficients : Prop :=
  ∀ {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k) (j : ℕ), j ≤ reciprocitySpan μ k →
    (positiveElementary μ ν hk).coeff j =
      (positiveElementary μ ν hk).coeff (reciprocitySpan μ k - j)

/-- Reflection does not discard any coefficient above the span. -/
@[expose] def BeyondSpan : Prop :=
  ∀ {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k) (j : ℕ), reciprocitySpan μ k < j →
    (positiveElementary μ ν hk).coeff j = 0

/-- The unrestricted question in the concluding remarks. -/
@[expose] def UnimodalityQuestion : Prop :=
  ∀ {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k),
    Certificate.Spectrum.Unimodal (positiveElementary μ ν hk)

/-- The entire finite range reported in the concluding remarks. -/
@[expose] def FiniteUnimodality : Prop :=
  ∀ {n k : ℕ}, n ≤ 11 → ∀ (μ ν : Nat.Partition n) (hk : 1 ≤ k), k ≤ 5 →
    Certificate.Spectrum.Unimodal (positiveElementary μ ν hk)

open PathExamples FiniteGeometric

/-- The two summands for the two-box row need not have the same center. -/
@[expose] def DifferentCenters : Prop :=
  let μ := sigma part2 (k := 2) (by decide)
  let D := YoungDiagram.ofPartition μ
  let terms := (pairPaths μ part2).map
    (fun p => positivePathTerm (Polynomial.X : Polynomial ℕ) 2 D p.2)
  ∃ a ∈ terms, ∃ b ∈ terms,
    (∀ d, CenteredAtHalf a d ↔ d = 5) ∧ (∀ d, CenteredAtHalf b d ↔ d = 1)

/-- The conditional chromatic implication, with its graph positivity input explicit. -/
@[expose] def ChromaticImplication : Prop :=
  ∀ {n k : ℕ}, Chromatic.Question → (∀ d : ℕ, 0 < d → Chromatic.HikitaInput d) →
    0 < n → ∀ (μ ν : Nat.Partition n), 1 ≤ k →
      ∃ m : ℕ, (elementaryBasis ℝ n).repr (jackHat μ k) ν = (m : ℝ)

/-- The signed expansion at positive powers is a statement about ordinary J. -/
@[expose] def SignedFormula : Prop :=
  ∀ {n : ℕ} (μ ν : Nat.Partition n) (k : ℕ),
    (elementaryBasis RationalFunction n).repr
      ⟨macdonaldJAt μ q (q^k), macdonaldJAt_homogeneous μ q (q^k)⟩ ν / (1-q)^n =
      signedElementary μ ν q k

/-- The two-box diagonal at a positive power. -/
@[expose] def SignedTwo : Prop :=
  ∀ k : ℕ, (elementaryBasis RationalFunction 2).repr
    ⟨macdonaldJAt part2 q (q^k), macdonaldJAt_homogeneous part2 q (q^k)⟩ part2 /
      (1-q)^2 = -qInteger q (2*k)

end LeanSF.HKOYEPositivity

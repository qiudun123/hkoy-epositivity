module

public import Papers.HKOYEPositivity.PositivePower
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Explicit block families for partitions of arbitrary size

This module constructs the earlier draft's diagonal, column and column-shift products
and checks their identities in both the integral and Laurent realizations.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Certificate

/-- A single nonnegative q-exponent block. The arguments in applications
have positive second coordinate. -/
def simpleBlock (a b : ℕ) : Block where
  b := max 1 b
  c := a
  r := 1
  b_pos := le_max_left _ _
  c_lower := by omega
  r_pos := le_rfl

/-- The integral binomial associated to one cell with arm a and inclusive leg b. -/
noncomputable def simpleFactor (a b : ℕ) : Certificate.Poly :=
  1 - Polynomial.C (Polynomial.X ^ a) * Polynomial.X ^ b

/-- The coefficients evaluate to the ordinary Macdonald factors. -/
theorem realize_simpleFactor (a b : ℕ) :
    realize (simpleFactor a b) = 1 - q^a * t^b := by
  rw [simpleFactor, map_sub, map_one, map_mul, realize_q, map_pow, realize_t]

/-- A single ordinary factor is a length-one block. -/
theorem extend_simpleFactor (a b : ℕ) (hb : 0 < b) :
    extendCoeffs (simpleFactor a b) = (simpleBlock a b).polynomial := by
  simp [simpleFactor, extendCoeffs, intLaurent, Block.polynomial, simpleBlock,
    max_eq_right (show 1 ≤ b from hb), monomial]
  rw [← map_pow, LaurentPolynomial.T_pow, mul_one]

/-- The product attached to one column of N new boxes. -/
def shiftBlocks {n : ℕ} (μ : Nat.Partition n) (N : ℕ) : List Block :=
  (List.range N).map fun i => simpleBlock (partitionPaddedRow μ i) (N-i)

/-- Clearing a column after any previously certified expansion appends its
blocks to each summand without changing the scalar or the monomial. -/
theorem HasBlockExpansion.append {n m : ℕ} {p : Bivariate} (hp : HasBlockExpansion n p)
    (l : List Block) (hl : totalLength l = m) :
    HasBlockExpansion (n+m) (p * blockProduct l) := by
  obtain ⟨terms,rfl⟩ := hp
  let add (t : BlockTerm n) : BlockTerm (n+m) := {
    weight := t.weight
    weight_pos := t.weight_pos
    qShift := t.qShift
    tShift := t.tShift
    blocks := t.blocks ++ l
    length_eq := by
      rw [totalLength, List.map_append, List.sum_append]
      exact congrArg₂ Nat.add t.length_eq hl }
  refine ⟨terms.map add, ?_⟩
  induction terms with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, add_mul, ih, List.map_cons, List.map_cons, List.sum_cons]
    simp [BlockTerm.polynomial, add, blockProduct, mul_assoc]

/-- Simultaneous column addition with both length bounds and the empty column allowed. -/
theorem BlockCase.addColumn {n : ℕ} {μ ν : Nat.Partition n} (h : BlockCase μ ν) (N : ℕ)
    (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N) :
    BlockCase (partitionColumnShift N μ hμ) (partitionColumnShift N ν hν) := by
  obtain ⟨p,hp,he⟩ := h
  let col := ∏ i ∈ Finset.range N, simpleFactor (partitionPaddedRow μ i) (N-i)
  have hl : totalLength (shiftBlocks μ N) = N := by
    simp [totalLength, shiftBlocks, simpleBlock, Function.comp_def]
  have hc : extendCoeffs col = blockProduct (shiftBlocks μ N) := by
    rw [show col = _ from rfl, map_prod, blockProduct, shiftBlocks, List.map_map,
      ← List.toFinset_range, List.prod_toFinset _ List.nodup_range]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i hi
    exact extend_simpleFactor _ _ (Nat.sub_pos_of_lt (List.mem_range.mp hi))
  refine ⟨p*col, ?_, ?_⟩
  · rw [map_mul, hp, macdonaldJ_fullColumn_schur]
    simp only [col, map_prod, realize_simpleFactor]
  · rw [map_mul, hc]
    exact he.append _ hl

/-- Every row-major pair in the hook table comes from an actual box. -/
theorem hook_mem_iff (D : YoungDiagram) (v : ℕ × ℕ) :
    v ∈ hookExponents D.rowLens ↔
    ∃ i j : ℕ, (i,j) ∈ D ∧ v = (D.rowLen i - j - 1, D.colLen j - i) := by
  rw [hookExponents, rowLens_zipIdx]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, rowLens_count]
  constructor
  · rintro ⟨_, ⟨i,_,rfl⟩, j, hj, rfl⟩
    exact ⟨i,j, YoungDiagram.mem_iff_lt_rowLen.mpr hj, rfl⟩
  · rintro ⟨i,j,hij,rfl⟩
    have hi := YoungDiagram.mem_iff_lt_colLen.mp (D.up_left_mem (le_refl _) (Nat.zero_le _) hij)
    exact ⟨_, ⟨i, hi, rfl⟩, j, YoungDiagram.mem_iff_lt_rowLen.mp hij, rfl⟩

/-- Each hook has a positive inclusive leg. -/
theorem hook_leg_pos {D : YoungDiagram} {v : ℕ × ℕ} (hv : v ∈ hookExponents D.rowLens) :
    0 < v.2 := by
  obtain ⟨i,j,hij,rfl⟩ := (hook_mem_iff D v).mp hv
  exact Nat.sub_pos_of_lt (YoungDiagram.mem_iff_lt_colLen.mp hij)

/-- The number of listed hook factors is the number of cells. -/
theorem hook_count {n : ℕ} (μ : Nat.Partition n) :
    (hookExponents (partitionRows μ)).length = n := by
  have hs := (mem_partitionLists.mp (partitionRows_mem μ)).1
  rw [hookExponents, List.length_flatMap]
  rw [partitionRows, rowLens_zipIdx, List.map_map]
  simp only [List.length_map, List.length_range]
  exact hs

/-- The diagonal expansion has exactly one length-one block per cell. -/
def diagonalBlocks (D : YoungDiagram) : List Block :=
  (hookExponents D.rowLens).map fun v => simpleBlock v.1 v.2

/-- The diagonal product is the Laurent image of the integral hook product. -/
theorem diagonal_product (D : YoungDiagram) :
    extendCoeffs (hooks D.rowLens) = blockProduct (diagonalBlocks D) := by
  rw [hooks, map_list_prod, List.map_map, blockProduct, diagonalBlocks, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun _ hv => extend_simpleFactor _ _ (hook_leg_pos hv))

/-- A pure block product with any integral q-shift is a one-term witness. -/
theorem single_expansion {n : ℕ} (l : List Block) (hl : totalLength l = n) (a : ℤ) :
    HasBlockExpansion n (monomial a 0 * blockProduct l) := by
  refine ⟨[⟨1, one_pos, a, 0, l, hl⟩], ?_⟩
  simp [BlockTerm.polynomial]

/-- Diagonal block expansion with no bound on n. -/
theorem BlockCase.diagonal {n : ℕ} (μ : Nat.Partition n) : BlockCase μ μ := by
  refine ⟨hooks (partitionRows μ), (realize_hooks μ).trans (macdonaldJ_schur_diagonal μ).symm, ?_⟩
  rw [partitionRows, diagonal_product]
  have hl : totalLength (diagonalBlocks (YoungDiagram.ofPartition μ)) = n := by
    simp [totalLength, diagonalBlocks, simpleBlock, Function.comp_def]
    simpa [partitionRows] using hook_count μ
  simpa [monomial] using single_expansion _ hl 0

/-- An integral atomic term evaluated in the independent parameters. -/
theorem realize_atom (x : ℤ) (i j : ℕ) :
    realize (Expr.atom x i j).poly = (x : RationalFunction) * q^i * t^j := by
  change realize (Polynomial.monomial j (Polynomial.monomial i x)) = _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    map_mul, map_mul, map_mul, realize_q, map_pow, realize_t]
  rw [show realize (Polynomial.C (Polynomial.C x)) = _ from realize_constant x]

/-- One row of μ supplies B_{i+1,0,μᵢ}. The auxiliary definition is total
and used only at nonempty rows. -/
def rowBlock (i d : ℕ) : Block where
  b := i+1
  c := 0
  r := max 1 d
  b_pos := Nat.succ_pos _
  c_lower := by omega
  r_pos := le_max_left _ _

/-- The shift clearing the negative exponents gives the binomials q^j−t^(i+1). -/
theorem realize_rowBlock (i d : ℕ) (hd : 0 < d) :
    realize (normalized (rowBlock i d)).poly =
      ∏ j ∈ Finset.range d, (q^j - t^(i+1)) := by
  rw [normalized, Expr.prod_poly, map_list_prod, List.map_map, List.map_map,
    ← List.toFinset_range, List.prod_toFinset _ List.nodup_range]
  have he : (rowBlock i d).r = d := max_eq_right hd
  rw [he]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  change realize ((Expr.atom 1 (-(0 - (j : ℤ))).toNat 0).poly -
    (Expr.atom 1 (0 - (j : ℤ)).toNat (i+1)).poly) = _
  rw [map_sub, realize_atom, realize_atom]
  simp

/-- The full list of row blocks for the single-column Schur coefficient. -/
def columnBlocks (D : YoungDiagram) : List Block :=
  (List.range (D.colLen 0)).map fun i => rowBlock i (D.rowLen i)

/-- Each row counted in the first column is nonempty. -/
theorem row_nonempty (D : YoungDiagram) {i : ℕ} (hi : i < D.colLen 0) : 0 < D.rowLen i :=
  YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)

/-- The blocks account for every cell, including degree zero. -/
theorem column_length {n : ℕ} (μ : Nat.Partition n) :
    totalLength (columnBlocks (YoungDiagram.ofPartition μ)) = n := by
  let D := YoungDiagram.ofPartition μ
  rw [totalLength, columnBlocks, List.map_map]
  have hs := (mem_partitionLists.mp (partitionRows_mem μ)).1
  refine Eq.trans ?_ hs
  rw [partitionRows, YoungDiagram.rowLens]
  exact congrArg List.sum (List.map_congr_left fun _ hi =>
    max_eq_right (show 1 ≤ D.rowLen _ from row_nonempty D (List.mem_range.mp hi)))

/-- The complete row-block product realizes the genuine column coefficient. -/
theorem realize_column {n : ℕ} (μ : Nat.Partition n) :
    realize (normalizedProduct (columnBlocks (YoungDiagram.ofPartition μ))).poly =
    hallForm RationalFunction (macdonaldJ μ)
      (schur RationalFunction (Nat.Partition.indiscrete n).conjugate) := by
  rw [normalizedProduct, Expr.prod_poly, map_list_prod, columnBlocks,
    List.map_map, List.map_map, List.map_map, macdonaldJ_singleColumn_rows,
    ← List.toFinset_range, List.prod_toFinset _ List.nodup_range]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  exact realize_rowBlock i _ (row_nonempty _ (List.mem_range.mp hi))

/-- Single-column block expansion in all degrees. -/
theorem BlockCase.column {n : ℕ} (μ : Nat.Partition n) :
    BlockCase μ (Nat.Partition.indiscrete n).conjugate := by
  refine ⟨_, realize_column μ, ?_⟩
  rw [extend_product]
  exact single_expansion _ (column_length μ) _

end LeanSF.HKOYEPositivity

module

public import SymmetricFunctions.OneLetterShift
public import SymmetricFunctions.PartitionDominance
import Mathlib.Tactic.Ring

/-! # Stable Jacobi–Trudi tails and one-letter translation -/

@[expose] public section

namespace LeanSF

/-- The Young diagram of a finite decreasing sequence of nonnegative row lengths,
including possible zero rows at the end. -/
noncomputable def paddedRowDiagram {N : ℕ} (a : Fin N → ℕ) (ha : Antitone a) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn a) (List.sortedGE_ofFn_iff.mpr ha)

/-- The padded diagram has at most the prescribed number of rows. -/
theorem paddedRowDiagram_length {N : ℕ} (a : Fin N → ℕ) (ha : Antitone a) :
    (paddedRowDiagram a ha).colLen 0 ≤ N := by
  by_contra! h
  have hc : (N,0) ∈ paddedRowDiagram a ha := YoungDiagram.mem_iff_lt_colLen.mpr h
  rw [paddedRowDiagram, YoungDiagram.mem_ofRowLens] at hc
  obtain ⟨h', _⟩ := hc
  simp at h'

/-- Reading a prescribed row recovers its original length, even when zero. -/
theorem paddedRowDiagram_row {N : ℕ} (a : Fin N → ℕ) (ha : Antitone a) (i : Fin N) :
    (paddedRowDiagram a ha).rowLen i = a i := by
  have hi : i.val < (List.ofFn a).length := by simpa only [List.length_ofFn] using i.isLt
  have he := YoungDiagram.rowLen_ofRowLens (hw := List.sortedGE_ofFn_iff.mpr ha) ⟨i.val, hi⟩
  change (paddedRowDiagram a ha).rowLen i = (List.ofFn a)[i.val] at he
  rw [List.getElem_ofFn] at he
  exact he

/-- The cardinality of the padded diagram is the sum of all prescribed lengths. -/
theorem paddedRowDiagram_card {N : ℕ} (a : Fin N → ℕ) (ha : Antitone a) :
    (paddedRowDiagram a ha).card = ∑ i, a i := by
  let D := paddedRowDiagram a ha
  let μ := D.toPartition (n := D.card) rfl
  have hμ : YoungDiagram.ofPartition μ = D := YoungDiagram.ofPartition_toPartition _
  have hlen : partitionLength μ ≤ N := by
    rw [partitionLength, hμ]
    exact paddedRowDiagram_length a ha
  have he : ∑ i : Fin N, partitionPaddedRow μ i = D.card := by
    rw [Fin.sum_univ_eq_sum_range]
    exact partitionRowPrefix_stable μ hlen
  rw [← show D.card = (paddedRowDiagram a ha).card from rfl, ← he]
  apply Finset.sum_congr rfl
  intro i _
  rw [partitionPaddedRow, hμ]
  exact paddedRowDiagram_row a ha i

/-- Prefix an arbitrary first row to the list of rows of a partition. -/
def prefixRows {r : ℕ} (δ : Nat.Partition r) (a : ℕ) :
    Fin (partitionLength δ + 1) → ℕ := Fin.cons a (partitionRow δ)

/-- The prefixed lengths are decreasing if the first row is long enough. -/
theorem prefixRows_antitone {r : ℕ} (δ : Nat.Partition r) (a : ℕ)
    (ha : partitionPaddedRow δ 0 ≤ a) : Antitone (prefixRows δ a) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact le_rfl
    | succ j =>
      rw [prefixRows, Fin.cons_zero, Fin.cons_succ]
      exact (partitionPaddedRow_antitone δ (Nat.zero_le j.val)).trans ha
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim (not_le.mpr (Fin.succ_pos i) hij)
    | succ j =>
      rw [prefixRows, Fin.cons_succ, Fin.cons_succ]
      exact partitionRow_antitone δ (Fin.succ_le_succ_iff.mp hij)

/-- The row lengths of the partition (n−r,δ) satisfy the sorting condition. -/
theorem stablePartition_rows_antitone {r n : ℕ} (δ : Nat.Partition r)
    (hn : r + partitionPaddedRow δ 0 ≤ n) : Antitone (prefixRows δ (n-r)) :=
  prefixRows_antitone δ _ (by omega)

/-- Size of the diagram with first row n−r and tail δ. -/
theorem stablePartition_card {r n : ℕ} (δ : Nat.Partition r)
    (hn : r + partitionPaddedRow δ 0 ≤ n) :
    (paddedRowDiagram _ (stablePartition_rows_antitone δ hn)).card = n := by
  rw [paddedRowDiagram_card, Fin.sum_univ_succ]
  simp only [prefixRows, Fin.cons_zero, Fin.cons_succ, partitionRow_sum]
  omega

/-- The partition (n−r,δ), also defined for the empty tail and n = 0. -/
noncomputable def stablePartition {r n : ℕ} (δ : Nat.Partition r)
    (hn : r + partitionPaddedRow δ 0 ≤ n) : Nat.Partition n :=
  YoungDiagram.toPartition _ (stablePartition_card δ hn)

/-- A Jacobi–Trudi determinant of size one more than the tail length suffices. -/
theorem stablePartition_length {r n : ℕ} (δ : Nat.Partition r)
    (hn : r + partitionPaddedRow δ 0 ≤ n) :
    partitionLength (stablePartition δ hn) ≤ partitionLength δ + 1 := by
  rw [partitionLength, stablePartition, YoungDiagram.ofPartition_toPartition]
  exact paddedRowDiagram_length _ _

/-- Recover the rows of (n−r,δ) in the padded indexing. -/
theorem stablePartition_row {r n : ℕ} (δ : Nat.Partition r)
    (hn : r + partitionPaddedRow δ 0 ≤ n) (i : Fin (partitionLength δ + 1)) :
    partitionPaddedRow (stablePartition δ hn) i = prefixRows δ (n-r) i := by
  rw [partitionPaddedRow, stablePartition, YoungDiagram.ofPartition_toPartition]
  exact paddedRowDiagram_row _ _ i

/-- Every partition splits into its first row and a valid stable tail. The tail
has exactly the remaining rows, including the zero padding. -/
theorem exists_stablePartition {n : ℕ} (τ : Nat.Partition n) :
    ∃ (r : ℕ) (δ : Nat.Partition r) (hn : r + partitionPaddedRow δ 0 ≤ n),
      stablePartition δ hn = τ ∧ n-r = partitionPaddedRow τ 0 ∧
        ∀ i, partitionPaddedRow δ i = partitionPaddedRow τ (i+1) := by
  let N := partitionLength τ
  let a : Fin N → ℕ := fun i => partitionPaddedRow τ (i.val+1)
  have ha : Antitone a := fun _ _ h => partitionPaddedRow_antitone τ
    (Nat.succ_le_succ (Fin.le_def.mp h))
  let D := paddedRowDiagram a ha
  let δ := D.toPartition (n := D.card) rfl
  have hD : YoungDiagram.ofPartition δ = D := YoungDiagram.ofPartition_toPartition _
  have hl : partitionLength δ ≤ N := by
    rw [partitionLength, hD]
    exact paddedRowDiagram_length a ha
  have hrow (i : ℕ) : partitionPaddedRow δ i = partitionPaddedRow τ (i+1) := by
    by_cases hi : i < N
    · rw [partitionPaddedRow, hD]
      exact paddedRowDiagram_row a ha ⟨i, hi⟩
    rw [partitionPaddedRow_eq_zero δ (by omega),
      partitionPaddedRow_eq_zero τ (show N ≤ i+1 by omega)]
  have hs : D.card + partitionPaddedRow τ 0 = n := by
    have h := partitionRowPrefix_stable τ (show partitionLength τ ≤ N+1 from Nat.le_succ _)
    rw [partitionRowPrefix, Finset.sum_range_succ'] at h
    change (paddedRowDiagram a ha).card + _ = _
    rw [paddedRowDiagram_card]
    unfold a
    rw [Fin.sum_univ_eq_sum_range (fun i => partitionPaddedRow τ (i+1))]
    exact h
  have hn : D.card + partitionPaddedRow δ 0 ≤ n := by
    rw [hrow]
    exact (Nat.add_le_add_left (partitionPaddedRow_antitone τ (Nat.zero_le 1)) D.card).trans hs.le
  refine ⟨D.card, δ, hn, ?_, by omega, hrow⟩
  have hlen : partitionLength τ ≤ partitionLength δ + 1 := by
    by_contra! h
    have hp := partitionRow_pos τ ⟨partitionLength δ + 1, h⟩
    change 0 < partitionPaddedRow τ (partitionLength δ + 1) at hp
    rw [← hrow, partitionPaddedRow_eq_zero δ le_rfl] at hp
    omega
  apply partitionPaddedRow_injective _ _ (stablePartition_length δ hn) hlen
  intro i
  rw [stablePartition_row, prefixRows]
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, Fin.val_zero]
    omega
  | succ i =>
    rw [Fin.cons_succ, Fin.val_succ]
    exact hrow i.val

/-- A tail index of a permutation term in the padded Jacobi–Trudi expansion. -/
def schurTailIndex {r : ℕ} (δ : Nat.Partition r)
    (σ : Equiv.Perm (Fin (partitionLength δ + 1))) (i : Fin (partitionLength δ)) : ℤ :=
  (partitionRow δ i : ℤ) - (i.succ : ℕ) + (σ i.succ : ℕ)

/-- The missing degree is exactly the column assigned to the first row. -/
theorem schurTailIndex_sum {r : ℕ} (δ : Nat.Partition r)
    (σ : Equiv.Perm (Fin (partitionLength δ + 1))) :
    ((σ 0 : ℕ) : ℤ) + ∑ i, schurTailIndex δ σ i = (r : ℤ) := by
  have h := permutation_shift_sum (fun i => (prefixRows δ 0 i : ℤ)) σ
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => (prefixRows δ 0 i : ℤ))] at h
  simpa only [prefixRows, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Nat.cast_zero,
    zero_sub, neg_zero, zero_add, ← Nat.cast_sum, partitionRow_sum, schurTailIndex] using h

namespace SymmetricFunction

variable (R : Type*) [CommRing R]

/-- Unsigned product in the Jacobi–Trudi expansion after deleting the first row. -/
noncomputable def schurTailTerm {r : ℕ} (δ : Nat.Partition r)
    (σ : Equiv.Perm (Fin (partitionLength δ+1))) : SymmetricFunction R :=
  ∏ i, completeInt R (schurTailIndex δ σ i)

/-- The homogeneous degree of a tail product depends only on the first column assignment. -/
theorem schurTailTerm_isHomogeneous {r : ℕ} (δ : Nat.Partition r)
    (σ : Equiv.Perm (Fin (partitionLength δ+1))) :
    IsHomogeneous (schurTailTerm R δ σ) (r - (σ 0 : ℕ)) := by
  by_cases h : ∀ i, 0 ≤ schurTailIndex δ σ i
  · have hs := schurTailIndex_sum δ σ
    have hh : (∑ i, (schurTailIndex δ σ i).toNat) = r - (σ 0 : ℕ) := by
      have he : ((∑ i, (schurTailIndex δ σ i).toNat : ℕ) : ℤ) =
          ∑ i, schurTailIndex δ σ i := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (h i)
      omega
    rw [← hh]
    exact MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
      (fun i => completeInt R (schurTailIndex δ σ i))
      (fun i => (schurTailIndex δ σ i).toNat) (w := Nat.succ) (by
        intro i _
        rw [completeInt_of_nonneg R (h i)]
        exact complete_isHomogeneous R _)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [schurTailTerm, Finset.prod_eq_zero (Finset.mem_univ i) (completeInt_of_neg R (not_le.mp hi))]
    exact MvPolynomial.isWeightedHomogeneous_zero R Nat.succ _

/-- The signed sum of the tail products is independent of the first row. -/
noncomputable def schurTail {r : ℕ} (δ : Nat.Partition r) : SymmetricFunction R :=
  ∑ σ : Equiv.Perm (Fin (partitionLength δ+1)),
    ((Equiv.Perm.sign σ : ℤ) : R) • schurTailTerm R δ σ

/-- The ordinary Schur function is obtained by inserting the missing complete function
into each tail product. -/
theorem schur_stablePartition {r n : ℕ} (δ : Nat.Partition r)
    (hn : r + partitionPaddedRow δ 0 ≤ n) :
    schur R (stablePartition δ hn) =
      ∑ σ : Equiv.Perm (Fin (partitionLength δ+1)),
        ((Equiv.Perm.sign σ : ℤ) : R) •
          (complete R (n-r+(σ 0 : ℕ)) * schurTailTerm R δ σ) := by
  rw [← det_jacobiTrudiMatrixAt R _ _ (stablePartition_length δ hn),
    ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_succ, Algebra.smul_def]
  have he : (jacobiTrudiMatrixAt R (stablePartition δ hn) (partitionLength δ+1)).transpose
      (σ 0) 0 = complete R (n-r+(σ 0 : ℕ)) := by
    rw [Matrix.transpose_apply, jacobiTrudiMatrixAt, stablePartition_row,
      prefixRows, Fin.cons_zero, Fin.val_zero, Nat.cast_zero, sub_zero, ← Nat.cast_add,
      completeInt_natCast]
  rw [he]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Matrix.transpose_apply, jacobiTrudiMatrixAt, stablePartition_row, prefixRows, Fin.cons_succ]
  rfl

variable [Algebra ℚ R]

/-- For homogeneous inputs, only the complete adjoint of the missing degree
contributes to the translated Hall pairing. -/
theorem hallForm_oneLetterShift_homogeneous {n r : ℕ} {g f : SymmetricFunction R}
    (hg : IsHomogeneous g r) (hf : IsHomogeneous f n) (hr : r ≤ n) :
    hallForm R g (oneLetterShift R f) = hallForm R (complete R (n-r) * g) f := by
  let m := (addOneAlphabet R f).natDegree + n + 1
  rw [oneLetterShift_eq_sum R _ (n := m) (by unfold m; omega),
    map_sum, Finset.sum_eq_single_of_mem (n-r) (Finset.mem_range.mpr (by unfold m; omega)),
    ← perp_adjoint]
  intro i _ hi
  by_cases hin : n < i
  · rw [perp_eq_zero_of_degree_lt R (complete_isHomogeneous _ _) hf hin, map_zero]
  exact hallForm_homogeneous_orthogonal R (show r ≠ n-i by omega) ⟨_, hg⟩
    ⟨_, perp_isHomogeneous R (complete_isHomogeneous R i) hf⟩

/-- A single test function reads the stable Schur coefficient for every valid first row. -/
theorem hallForm_schurTail_oneLetterShift {n r : ℕ} (δ : Nat.Partition r)
    (hn : r + partitionPaddedRow δ 0 ≤ n) {f : SymmetricFunction R}
    (hf : IsHomogeneous f n) :
    hallForm R (schurTail R δ) (oneLetterShift R f) =
      hallForm R f (schur R (stablePartition δ hn)) := by
  rw [(hallForm_isSymm R).eq f, schur_stablePartition, schurTail,
    map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  have hs : (σ 0 : ℕ) ≤ r := (Nat.le_of_lt_succ (σ 0).isLt).trans
    (LeanSF.partitionLength_le_degree δ)
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    hallForm_oneLetterShift_homogeneous R (schurTailTerm_isHomogeneous R δ σ) hf (by omega),
    show n - (r - (σ 0 : ℕ)) = n-r+(σ 0 : ℕ) by omega]

end SymmetricFunction

end LeanSF

module

public import Papers.HKOYEPositivity.BlockCases
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Supplementary two-column case of Haglund's conjecture (2)

Adding equal first rows to a pair of labels multiplies the Schur
coordinate by a row of ordinary hook factors. Repeated removal gives a
column on the Schur side for every dominated label of width at most two.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Certificate

/-- The list of blocks contributed by a new first row of width N. -/
def firstRowBlocks {n : ℕ} (μ : Nat.Partition n) (N : ℕ) : List Block :=
  (List.range N).map fun j => simpleBlock (N-j-1) (partitionPaddedRow μ.conjugate j+1)

/-- Adding the same top row to both labels preserves the earlier draft's block conjecture. -/
theorem BlockCase.addRow {n : ℕ} {μ ν : Nat.Partition n} (h : BlockCase μ ν) (N : ℕ)
    (hμ : partitionLength μ.conjugate ≤ N) (hν : partitionLength ν.conjugate ≤ N) :
    BlockCase (partitionFirstRowInsert N μ hμ) (partitionFirstRowInsert N ν hν) := by
  obtain ⟨p,hp,he⟩ := h
  let row := ∏ j ∈ Finset.range N, simpleFactor (N-j-1) (partitionPaddedRow μ.conjugate j+1)
  have hl : totalLength (firstRowBlocks μ N) = N := by
    simp [totalLength, firstRowBlocks, simpleBlock, Function.comp_def]
  have hc : extendCoeffs row = blockProduct (firstRowBlocks μ N) := by
    rw [show row = _ from rfl, map_prod, blockProduct, firstRowBlocks, List.map_map,
      ← List.toFinset_range, List.prod_toFinset _ List.nodup_range]
    apply congrArg List.prod
    apply List.map_congr_left
    intro j _
    exact extend_simpleFactor _ _ (Nat.succ_pos _)
  refine ⟨p*row, ?_, ?_⟩
  · rw [map_mul, hp, macdonaldJ_fullRow_schur]
    simp only [row, map_prod, realize_simpleFactor]
  · rw [map_mul, hc]
    exact he.append _ hl

/-- Reduction of an equal-top-row pair to the two remaining shapes. -/
theorem BlockCase.removeRow {N n : ℕ} (μ ν : Nat.Partition (n+N))
    (hμ : partitionLength μ.conjugate = N) (hν : partitionLength ν.conjugate = N)
    (h : BlockCase (partitionColumnRemove N n μ.conjugate hμ).conjugate
      (partitionColumnRemove N n ν.conjugate hν).conjugate) :
    BlockCase μ ν := by
  have he := h.addRow N
    (by rw [Nat.Partition.conjugate_conjugate]; exact partitionColumnRemove_length N n _ hμ)
    (by rw [Nat.Partition.conjugate_conjugate]; exact partitionColumnRemove_length N n _ hν)
  rw [partitionFirstRowInsert_remove, partitionFirstRowInsert_remove] at he
  exact he

/-- A partition with at most one row is the unique row shape of its degree. -/
theorem row_of_length_le_one {n : ℕ} (μ : Nat.Partition n) (hμ : partitionLength μ ≤ 1) :
    μ = Nat.Partition.indiscrete n := by
  have hν : partitionLength (Nat.Partition.indiscrete n) ≤ 1 := by
    rw [partitionLength, partitionDiagram_indiscrete]
    by_contra h
    have hh := YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_not_ge h)
    simp at hh
  apply partitionRowPrefix_injective
  rintro (_ | j)
  · simp
  rw [partitionRowPrefix_stable μ (by omega), partitionRowPrefix_stable _ (by omega)]

/-- Every Schur coordinate of an integral form of width at most two admits a
block expansion. This includes the empty partition and all zero coordinates. -/
theorem BlockCase.two_columns {n : ℕ} (μ ν : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ 2) : BlockCase μ ν := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : partitionDominanceLE ν μ
    · have hw := partitionDominanceLE_length _ _ (partitionDominanceLE_conjugate h)
      by_cases hν : partitionLength ν.conjugate ≤ 1
      · have hc := congrArg Nat.Partition.conjugate (row_of_length_le_one _ hν)
        rw [Nat.Partition.conjugate_conjugate] at hc
        rw [hc]
        exact BlockCase.column _
      have he : partitionLength ν.conjugate = 2 := by omega
      have hf : partitionLength μ.conjugate = 2 := by omega
      have hn : 2 ≤ n := he ▸ LeanSF.partitionLength_le_degree ν.conjugate
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact BlockCase.removeRow μ ν hf he (ih r (by omega) _ _ (by
        rw [Nat.Partition.conjugate_conjugate]
        exact partitionColumnRemove_length _ _ _ _))
    · exact BlockCase.outside _ _ h

/-- The cited two-column case of Haglund positivity, without a degree bound. -/
theorem HaglundCase.two_columns {n : ℕ} (μ ν : Nat.Partition n)
    (hμ : partitionLength μ.conjugate ≤ 2) (k : ℕ) (hk : 1 ≤ k) :
    HaglundCase μ ν k := (BlockCase.two_columns μ ν hμ).haglund k hk

end LeanSF.HKOYEPositivity

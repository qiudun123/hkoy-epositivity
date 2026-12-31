module

public import Papers.HKOYEPositivity.PartitionLists
public import Papers.HKOYEPositivity.BlockTable0
public import Papers.HKOYEPositivity.BlockTable1
public import Papers.HKOYEPositivity.BlockTable2
public import Papers.HKOYEPositivity.BlockTable3
public import Papers.HKOYEPositivity.BlockTable4
public import Papers.HKOYEPositivity.BlockTable5
public import Papers.HKOYEPositivity.BlockTable6
public import Papers.HKOYEPositivity.BlockTable7
public import Papers.HKOYEPositivity.BlockTable8
public import Papers.HKOYEPositivity.BlockTable9

/-! # The finite block tables cover all partitions through degree nine

The exact character and polynomial identities for the coefficient candidates
are independent of the comparison of those candidates with Macdonald J.
-/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- The finite data for the relevant degree. No rows are supplied beyond nine. -/
@[expose] def tableByDegree : ℕ → Table
  | 0 => table0
  | 1 => table1
  | 2 => table2
  | 3 => table3
  | 4 => table4
  | 5 => table5
  | 6 => table6
  | 7 => table7
  | 8 => table8
  | 9 => table9
  | _ => ⟨[], [], []⟩

/-- Every row passes the same finite checks, also in degrees zero and one. -/
theorem table_checked {n : ℕ} (hn : n ≤ 9) : (tableByDegree n).Checked n := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9

/-- The data cover the complete ordered list of partitions. -/
theorem table_shapes {n : ℕ} (hn : n ≤ 9) :
    (tableByDegree n).shapes = partitionLists n := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Each partition key appears in the checked table. -/
theorem table_mem {n : ℕ} (hn : n ≤ 9) (μ : Nat.Partition n) :
    partitionRows μ ∈ (tableByDegree n).shapes := by
  rw [table_shapes hn]
  exact partitionRows_mem μ

/-- The character-weighted sum equals a sum indexed by bona fide partitions. -/
theorem table_pairing {n : ℕ} (hn : n ≤ 9) (μ ρ : Shape) :
    (tableByDegree n).pairing μ ρ =
      ∑ ν : Nat.Partition n, constant ((tableByDegree n).chi ρ (partitionRows ν)) *
        ((tableByDegree n).row μ).coeff (partitionRows ν) := by
  rw [Table.pairing, table_shapes hn]
  exact (sum_partitionLists n (fun τ =>
    constant ((tableByDegree n).chi ρ τ) * ((tableByDegree n).row μ).coeff τ)).symm

/-- Positive block expansions for all candidate coefficients with no restriction
on the two partitions, including the coefficients that are zero. -/
theorem table_expansion {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    HasBlockExpansion n (((tableByDegree n).row (partitionRows μ)).laurent (partitionRows ν)) :=
  (table_checked hn).expansion (table_mem hn μ) _

end LeanSF.HKOYEPositivity.Certificate

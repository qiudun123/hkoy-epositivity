module

public import SymmetricFunctions.MacdonaldPrefixShapes
public import SymmetricFunctions.YoungDiagramRectangles

/-! # Partition cuts at a rectangular corner -/

@[expose] public section

namespace LeanSF

open CoefficientField

variable {n m p r w : ℕ} {μ ν : Nat.Partition n} {u x : Nat.Partition m} {v y : Nat.Partition p}

/-- A diagram consisting of a rectangle, a right part u and a lower part v.
The bounds also specify the convention when the rectangle has size zero. -/
def PartitionCorner (r w : ℕ) (μ : Nat.Partition n) (u : Nat.Partition m)
    (v : Nat.Partition p) : Prop :=
  partitionLength u ≤ r ∧ partitionPaddedRow v 0 ≤ w ∧
  (∀ i, i < r → partitionPaddedRow μ i = w + partitionPaddedRow u i) ∧
  (∀ j, partitionPaddedRow μ (r+j) = partitionPaddedRow v j)

/-- Reading a column as a row of the conjugate partition. -/
theorem partitionPaddedRow_conjugate (μ : Nat.Partition n) (j : ℕ) :
    partitionPaddedRow μ.conjugate j = (YoungDiagram.ofPartition μ).colLen j := by
  rw [partitionPaddedRow, partitionDiagram_conjugate, YoungDiagram.rowLen_transpose]

/-- Width and height are interchanged by transposition. -/
theorem partitionLength_conjugate (μ : Nat.Partition n) :
    partitionLength μ.conjugate = partitionPaddedRow μ 0 := by
  rw [partitionLength, partitionDiagram_conjugate, YoungDiagram.colLen_transpose]
  rfl

/-- The columns in the rectangle continue down into v. -/
theorem PartitionCorner.left (h : PartitionCorner r w μ u v) (j : ℕ) (hj : j < w) :
    (YoungDiagram.ofPartition μ).colLen j = r + (YoungDiagram.ofPartition v).colLen j := by
  have hh (i : ℕ) : i < (YoungDiagram.ofPartition μ).colLen j ↔
      i < r + (YoungDiagram.ofPartition v).colLen j := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    change j < partitionPaddedRow μ i ↔ _
    by_cases hi : i < r
    · rw [h.2.2.1 i hi]
      omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
    rw [h.2.2.2, Nat.add_lt_add_iff_left, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen]
    rfl
  exact eq_of_forall_lt_iff hh

/-- The columns beyond the rectangle are exactly those of u. -/
theorem PartitionCorner.right (h : PartitionCorner r w μ u v) (j : ℕ) :
    (YoungDiagram.ofPartition μ).colLen (w+j) = (YoungDiagram.ofPartition u).colLen j := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  change w+j < partitionPaddedRow μ i ↔ j < partitionPaddedRow u i
  by_cases hi : i < r
  · rw [h.2.2.1 i hi]
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
  rw [h.2.2.2, partitionPaddedRow_eq_zero u (h.1.trans (by omega))]
  have ha := (partitionPaddedRow_antitone v (Nat.zero_le a)).trans h.2.1
  omega

/-- Transposition swaps both parts and transposes the rectangle. -/
theorem PartitionCorner.conjugate (h : PartitionCorner r w μ u v) :
    PartitionCorner w r μ.conjugate v.conjugate u.conjugate := by
  refine ⟨by rw [partitionLength_conjugate]; exact h.2.1,
    by rw [partitionPaddedRow_conjugate]; exact h.1, ?_, ?_⟩
  · intro j hj
    rw [partitionPaddedRow_conjugate, partitionPaddedRow_conjugate, h.left j hj]
  · intro j
    rw [partitionPaddedRow_conjugate, partitionPaddedRow_conjugate, h.right]

/-- A rectangle together with its upper-right part accounts for all the
weight above the cut. -/
theorem PartitionCorner.weight (h : PartitionCorner r w μ u v) :
    partitionRowPrefix μ r = m + r*w := by
  rw [partitionRowPrefix, Finset.sum_congr (s₂ := Finset.range r) rfl
    (fun i hi => h.2.2.1 i (Finset.mem_range.mp hi)), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, ← partitionRowPrefix,
    partitionRowPrefix_stable u h.1, add_comm]

/-- Degrees of a partition cut around a rectangle. -/
theorem PartitionCorner.degree (h : PartitionCorner r w μ u v) : m + r*w + p = n := by
  have he := partitionRowPrefix_stable μ
    (k := r + max (partitionLength μ) (partitionLength v)) (by omega)
  rw [partitionRowPrefix, Finset.sum_range_add, ← partitionRowPrefix, h.weight,
    Finset.sum_congr (s₂ := Finset.range (max (partitionLength μ) (partitionLength v))) rfl
      (fun i _ => h.2.2.2 i), ← partitionRowPrefix, partitionRowPrefix_stable v (by omega)] at he
  exact he

end LeanSF

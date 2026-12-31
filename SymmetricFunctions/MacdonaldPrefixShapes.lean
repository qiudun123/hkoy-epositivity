module

public import SymmetricFunctions.StableSchurTail
public import SymmetricFunctions.FiniteMacdonaldSpectrum

/-! # Splitting partitions along a horizontal cut

We keep all degree indices explicit, so that equal prefixes yield two pairs
of partitions of matching degrees. Upper rows can include trailing zeros.
-/

@[expose] public section

namespace LeanSF

open CoefficientField

variable {n m p r L : ℕ}

/-- Any decreasing, eventually zero sequence of prescribed sum is the padded
row sequence of a partition of that sum. -/
theorem exists_partitionPaddedRows (x : ℕ → ℕ) (ha : Antitone x)
    (hs : ∑ i ∈ Finset.range L, x i = n) (hz : ∀ i, L ≤ i → x i = 0) :
    ∃ μ : Nat.Partition n, partitionPaddedRow μ = x := by
  let a : Fin L → ℕ := fun i => x i
  have hd : Antitone a := fun _ _ h => ha h
  let D := paddedRowDiagram a hd
  have hc : D.card = n := by
    rw [show D = paddedRowDiagram a hd from rfl, paddedRowDiagram_card]
    simpa only [a, Fin.sum_univ_eq_sum_range] using hs
  let μ := D.toPartition hc
  have he : YoungDiagram.ofPartition μ = D := YoungDiagram.ofPartition_toPartition _
  refine ⟨μ, funext fun i => ?_⟩
  by_cases hi : i < L
  · rw [partitionPaddedRow, he]
    exact paddedRowDiagram_row a hd ⟨i, hi⟩
  · have hl : partitionLength μ ≤ L := by
      rw [partitionLength, he]
      exact paddedRowDiagram_length a hd
    rw [partitionPaddedRow_eq_zero μ (by omega), hz i (by omega)]

/-- A horizontal cut after the first `r` rows, retaining both pieces. -/
def PartitionRowSplit (r : ℕ) (μ : Nat.Partition n)
    (u : Nat.Partition m) (v : Nat.Partition p) : Prop :=
  (∀ i, partitionPaddedRow u i = if i < r then partitionPaddedRow μ i else 0) ∧
  (∀ i, partitionPaddedRow v i = partitionPaddedRow μ (r+i))

variable {μ : Nat.Partition n} {u : Nat.Partition m} {v : Nat.Partition p}

/-- Existence of both pieces whenever the degree equations hold. -/
theorem exists_partitionRowSplit (h : partitionRowPrefix μ r = m) (hp : m + p = n) :
    ∃ (u : Nat.Partition m) (v : Nat.Partition p), PartitionRowSplit r μ u v := by
  let a (i : ℕ) := if i < r then partitionPaddedRow μ i else 0
  have ha : Antitone a := by
    intro i j hij
    dsimp [a]
    split_ifs with hi hj
    · exact partitionPaddedRow_antitone μ hij
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  have sa : ∑ i ∈ Finset.range r, a i = m :=
    (Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)).trans h
  obtain ⟨x, hx⟩ := exists_partitionPaddedRows a ha sa (fun i hi => ite_eq_right (by omega))
  let b (i : ℕ) := partitionPaddedRow μ (r+i)
  have hb : Antitone b := fun _ _ hij => partitionPaddedRow_antitone μ (Nat.add_le_add_left hij r)
  have sb : ∑ i ∈ Finset.range (partitionLength μ), b i = p := by
    have hh := partitionRowPrefix_stable μ (k := r + partitionLength μ) (by omega)
    rw [partitionRowPrefix, Finset.sum_range_add, ← partitionRowPrefix, h] at hh
    exact Nat.add_left_cancel (hh.trans hp.symm)
  obtain ⟨y, hy⟩ := exists_partitionPaddedRows b hb sb
    (fun i hi => partitionPaddedRow_eq_zero μ (by omega))
  exact ⟨x, y, congrFun hx, congrFun hy⟩

/-- The upper piece fits in the prescribed number of rows. -/
theorem PartitionRowSplit.length (h : PartitionRowSplit r μ u v) : partitionLength u ≤ r := by
  by_contra! ht
  have hh : 0 < partitionPaddedRow u r := partitionRow_pos u ⟨r, ht⟩
  simp [h.1] at hh

/-- Prefixes of the upper piece agree with the original through the cut. -/
theorem PartitionRowSplit.upper (h : PartitionRowSplit r μ u v) {k : ℕ} (hk : k ≤ r) :
    partitionRowPrefix u k = partitionRowPrefix μ k :=
  Finset.sum_congr rfl fun i hi => (h.1 i).trans (ite_eq_left ((Finset.mem_range.mp hi).trans_le hk))

/-- The partial sum at a cut is the size of the upper piece. -/
theorem PartitionRowSplit.weight (h : PartitionRowSplit r μ u v) : partitionRowPrefix μ r = m :=
  (h.upper le_rfl).symm.trans (partitionRowPrefix_stable u h.length)

/-- Prefixes below a cut consist of the upper piece and a lower prefix. -/
theorem PartitionRowSplit.lower (h : PartitionRowSplit r μ u v) (j : ℕ) :
    partitionRowPrefix μ (r+j) = m + partitionRowPrefix v j := by
  rw [partitionRowPrefix, Finset.sum_range_add, ← partitionRowPrefix, h.weight]
  exact congrArg (m + ·) (Finset.sum_congr rfl fun i _ => (h.2 i).symm)

/-- A cut preserves total degree. -/
theorem PartitionRowSplit.degree (h : PartitionRowSplit r μ u v) : m + p = n := by
  let k := max (partitionLength μ) (partitionLength v)
  have hm : partitionLength μ ≤ k := le_max_left _ _
  have hv : partitionLength v ≤ k := le_max_right _ _
  rw [← partitionRowPrefix_stable v hv, ← h.lower, partitionRowPrefix_stable μ (by omega)]

end LeanSF

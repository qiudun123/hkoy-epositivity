module

public import Papers.HKOYEPositivity.CellWeights

/-! # Counting columns in the tail of a row

All coordinates in this file are zero-based. Column heights and the
length of an inclusive leg are actual counts.
-/

@[expose] public section
namespace LeanSF.HKOYEPositivity

open Finset

/-- The interval of columns starting at a cell and ending at the right
edge has exactly one more column than the length of the arm. -/
theorem rowTail_card (D : YoungDiagram) {u : ℕ × ℕ} (hu : u ∈ D) :
    (Ico u.2 (D.rowLen u.1)).card = cellArm D u + 1 := by
  have h := YoungDiagram.mem_iff_lt_rowLen.mp hu
  rw [Nat.card_Ico, cellArm]
  omega

/-- The possible heights of the columns in this row segment lie between
the one-based row index and the height of the leftmost column. -/
theorem rowTail_heights (D : YoungDiagram) (u : ℕ × ℕ) :
    Set.MapsTo D.colLen ↑(Ico u.2 (D.rowLen u.1)) ↑(Icc (u.1+1) (D.colLen u.2)) := by
  intro j hj
  obtain ⟨hl, hr⟩ := mem_Ico.mp hj
  exact mem_Icc.mpr ⟨YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr hr), D.colLen_anti _ _ hl⟩

/-- The interval of possible column heights has cardinality L. -/
theorem rowTail_height_count (D : YoungDiagram) (u : ℕ × ℕ) :
    (Icc (u.1+1) (D.colLen u.2)).card = cellHeight D u := by
  rw [Nat.card_Icc, cellHeight]
  omega

/-- The columns of height p+1 form the interval between two consecutive
row ends. -/
theorem columns_exact_height (D : YoungDiagram) (p : ℕ) :
    (range (D.rowLen 0)).filter (fun j => D.colLen j = p+1) =
      Ico (D.rowLen (p+1)) (D.rowLen p) := by
  ext j
  rw [mem_filter, mem_range, mem_Ico]
  have ha := D.rowLen_anti 0 p (Nat.zero_le p)
  have hb : j < D.rowLen p ↔ p < D.colLen j :=
    YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen
  have hc : j < D.rowLen (p+1) ↔ p+1 < D.colLen j :=
    YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen
  omega

/-- For every positive height the number of columns is a row difference,
and is at most k under the adjacent-row bound. -/
theorem column_height_count (D : YoungDiagram) {k : ℕ}
    (h : ∀ i, D.rowLen i ≤ D.rowLen (i+1) + k) (p : ℕ) :
    let s := (range (D.rowLen 0)).filter (fun j => D.colLen j = p+1)
    s.card = D.rowLen p - D.rowLen (p+1) ∧ s.card ≤ k := by
  dsimp only
  rw [columns_exact_height, Nat.card_Ico]
  exact ⟨rfl, Nat.sub_le_iff_le_add'.mpr (h p)⟩

/-- The counting argument of Lemma 5.3. The tail columns are grouped by
their possible heights, with at most k columns in each of L groups. -/
theorem arm_succ_le_by_columns (D : YoungDiagram) {k : ℕ}
    (h : ∀ i, D.rowLen i ≤ D.rowLen (i+1) + k) (u : ℕ × ℕ) (hu : u ∈ D) :
    cellArm D u + 1 ≤ k * cellHeight D u := by
  have hs : Ico u.2 (D.rowLen u.1) ⊆ range (D.rowLen 0) := by
    intro j hj
    exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le (D.rowLen_anti _ _ (Nat.zero_le _)))
  rw [← rowTail_card D hu, card_eq_sum_card_fiberwise (rowTail_heights D u),
    ← rowTail_height_count D u, mul_comm, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro p hp
  cases p with
  | zero =>
    have := (mem_Icc.mp hp).1
    omega
  | succ p =>
    exact (card_le_card (filter_subset_filter _ hs)).trans (column_height_count D h p).2

end LeanSF.HKOYEPositivity

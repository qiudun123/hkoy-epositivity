module

public import Papers.HKOYEPositivity.Marked
public import Papers.HKOYEPositivity.CyclicExamples

/-! # The sorting calculations of Section 5 -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

namespace PathExamples

/-- A row list determines all padded rows, including those beyond its end. -/
theorem row_at {n : ℕ} (μ : Nat.Partition n) (i : ℕ) :
    partitionPaddedRow μ i = wordRow (partitionRows μ) i := by
  by_cases hi : i < (partitionRows μ).length
  · rw [wordRow, List.getElem?_eq_getElem hi]
    simp only [partitionRows, YoungDiagram.get_rowLens, Option.getD_some, partitionPaddedRow]
  · rw [wordRow, List.getElem?_eq_none (not_lt.mp hi)]
    rw [partitionRows, YoungDiagram.length_rowLens] at hi
    exact partitionPaddedRow_eq_zero μ (not_lt.mp hi)

theorem shifted_list {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    List.ofFn (shifted μ k) =
      (List.range (n+1)).map (fun i => wordRow (partitionRows μ) i + k*i) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_ofFn, shifted, row_at, List.getElem_map, List.getElem_range]

/-- A sorted list and a permutation proof suffice to verify a proposed
rearrangement, independently of the sorting algorithm. -/
theorem ordered_list {n k : ℕ} {μ : Nat.Partition n} {l : List ℕ}
    (hp : (List.ofFn (shifted μ k)).Perm l) (hl : l.Pairwise (· ≤ ·)) :
    List.ofFn (ordered μ k) = l := by
  exact (((Tuple.sort (shifted μ k)).ofFn_comp_perm (shifted μ k)).trans hp).eq_of_pairwise'
    (ordered_monotone μ k).sortedLE_ofFn.pairwise hl

theorem sigma_of_ordered {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (he : List.ofFn (ordered μ k) = List.ofFn (shifted ν k)) : sigma μ hk = ν := by
  have hs := (sigma_shifted μ hk).trans (List.ofFn_injective he)
  apply partitionPaddedRow_injective _ _ (N := n+1)
    ((partitionLength_le_degree _).trans (Nat.le_succ _))
    ((partitionLength_le_degree _).trans (Nat.le_succ _))
  intro i
  exact Nat.add_right_cancel (congrFun hs i)

def part52 : Nat.Partition 7 := Nat.Partition.ofSums 7 ([5,2] : List ℕ) rfl

def part421 : Nat.Partition 7 := Nat.Partition.ofSums 7 ([4,2,1] : List ℕ) rfl

def part331 : Nat.Partition 7 := Nat.Partition.ofSums 7 ([3,3,1] : List ℕ) rfl

/-- The diagram in Example 4.3, also used in the earlier draft's two tables. -/
def big : YoungDiagram := YoungDiagram.ofRowLens [4,2,1] (by decide)

theorem big_card : big.card = 7 := by decide +kernel

theorem big_diagram : YoungDiagram.ofPartition part421 = big := by
  have he : part421 = big.toPartition big_card := by
    apply Nat.Partition.ext
    change _ = (big.rowLens : Multiset ℕ)
    unfold big
    rw [YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl
  rw [he, YoungDiagram.ofPartition_toPartition]

theorem rows_eq {n : ℕ} {μ : Nat.Partition n} {l : List ℕ}
    (he : (l : Multiset ℕ) = μ.parts) (hl : l.Pairwise (· ≥ ·)) : partitionRows μ = l := by
  rw [partitionRows, YoungDiagram.rowLens_ofPartition_eq_sort_parts, ← he, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hl

theorem big_rows :
    partitionRows part52 = [5,2] ∧ partitionRows part421 = [4,2,1] ∧
      partitionRows part331 = [3,3,1] := by
  refine ⟨?_, ?_, ?_⟩ <;> exact rows_eq rfl (by decide)

theorem shifted52 : List.ofFn (shifted part52 2) = [5,4,4,6,8,10,12,14] := by
  rw [shifted_list, big_rows.1]
  decide +kernel

theorem ordered52 : List.ofFn (ordered part52 2) = [4,4,5,6,8,10,12,14] := by
  apply ordered_list
  · rw [shifted52]
    decide +kernel
  · decide

theorem sigma52 : sigma part52 (k := 2) (by decide) = part421 := by
  apply sigma_of_ordered
  rw [ordered52, shifted_list, big_rows.2.1]
  decide +kernel

def columnTwo : YoungDiagram := YoungDiagram.ofRowLens [1,1] (by decide)

theorem columnTwo_diagram : YoungDiagram.ofPartition part11 = columnTwo := by
  have h : columnTwo.card = 2 := by decide +kernel
  have he : part11 = columnTwo.toPartition h := by
    apply Nat.Partition.ext
    change _ = (columnTwo.rowLens : Multiset ℕ)
    unfold columnTwo
    rw [YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl
  rw [he, YoungDiagram.ofPartition_toPartition]

theorem columnTwo_cells :
    columnTwo.cells = {(0,0),(1,0)} ∧
    columnTwo.rowLen 0 = 1 ∧ columnTwo.rowLen 1 = 1 ∧ columnTwo.colLen 0 = 2 := by
  simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem shifted2 : List.ofFn (shifted part2 1) = [2,1,2] := by
  have he : partitionRows part2 = [2] := rows_eq rfl (by decide)
  rw [shifted_list, he]
  decide +kernel

theorem ordered2 : List.ofFn (ordered part2 1) = [1,2,2] := by
  apply ordered_list
  · rw [shifted2]
    decide +kernel
  · decide

theorem sigma2 : sigma part2 (k := 1) (by decide) = part11 := by
  have he : partitionRows part11 = [1,1] := rows_eq rfl (by decide)
  apply sigma_of_ordered
  rw [ordered2, shifted_list, he]
  decide +kernel

theorem sigma11 {k : ℕ} (hk : 1 ≤ k) : sigma part11 hk = part11 := by
  have he : partitionRows part11 = [1,1] := rows_eq rfl (by decide)
  apply sigma_fixed
  intro i
  have h : partitionPaddedRow part11 i ≤ 1 := by
    refine (partitionPaddedRow_antitone part11 (Nat.zero_le i)).trans ?_
    rw [row_at, he]
    exact le_refl _
  omega

theorem sigma2_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    sigma part2 (k := k) (by omega) = part2 := by
  apply sigma_fixed
  intro i
  have h : partitionPaddedRow part2 i ≤ 2 := by
    refine (partitionPaddedRow_antitone part2 (Nat.zero_le i)).trans ?_
    rw [partitionPaddedRow, small_diagrams.1, two_cells.2.1]
  omega

open Finset FiniteGeometric

variable {R : Type*} [CommSemiring R]

theorem diagram_two (q t : R) :
    diagramWeightSum R q t (YoungDiagram.ofPartition part2) = 1 + q ∧
    diagramWeightSum R q t (YoungDiagram.ofPartition part11) = 1 + t := by
  simp [diagramWeightSum, small_diagrams.1, columnTwo_diagram, two_cells.1, columnTwo_cells.1]

/-- The degree-two alphabets agree on the diagonal. -/
theorem diagram_two_equal (q : R) :
    diagramWeightSum R q q (YoungDiagram.ofPartition part2) =
      diagramWeightSum R q q (YoungDiagram.ofPartition part11) :=
  (diagram_two q q).1.trans (diagram_two q q).2.symm

/-- Unused cells and the two summands of the exponent B+kH. -/
def exponentData (D : YoungDiagram) (es : List Exit) : Finset (ℕ × ℕ) × ℕ × ℕ :=
  (unused D es, (es.map Exit.beta).sum, (es.map fun e => (1-e.epsilon)*e.h).sum)

def exponentTerm (q : R) (k : ℕ) (D : YoungDiagram)
    (p : Finset (ℕ × ℕ) × ℕ × ℕ) : R :=
  (∏ u ∈ p.1, positiveHook q k D u) * q ^ (p.2.1 + k*p.2.2)

theorem exponent_sum (k : ℕ) (es : List Exit) :
    (es.map (exitExponent k)).sum =
      (es.map Exit.beta).sum + k * (es.map fun e => (1-e.epsilon)*e.h).sum := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.map_cons, List.sum_cons, ih, exitExponent]; ring

theorem exponent_terms (q : R) (k : ℕ) {n : ℕ} (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (pairPaths μ ν).map (fun p => positivePathTerm q k D p.2) =
      ((pairPaths μ ν).map (fun p => exponentData D p.2)).map (exponentTerm q k D) := by
  dsimp only
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  rw [positivePathTerm, pathWeight_power, exponent_sum]
  rfl

theorem exponent_total (q : R) (k : ℕ) {n : ℕ} (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    positivePathSum q k D wordRow (orbitWords (D.rowLen 0) ν) =
      (((pairPaths μ ν).map (fun p => exponentData D p.2)).map (exponentTerm q k D)).sum :=
  congrArg List.sum (exponent_terms q k μ ν)

theorem degree_two_data :
    (pairPaths part2 part11).map (fun p => exponentData two p.2) = [({(0,0),(0,1)},0,0)] ∧
    (pairPaths part2 part2).map (fun p => exponentData two p.2) =
      [({(0,1)},0,1), ({(0,1)},0,0)] ∧
    (pairPaths part11 part2).map (fun p => exponentData columnTwo p.2) =
      [({(0,0),(1,0)},0,0)] ∧ pairPaths part11 part11 = [] := by
  have h : columnTwo.card = 2 := by decide +kernel
  have hor : orbitWords 1 part2 = [[2]] ∧ orbitWords 1 part11 = [] := by decide +kernel
  simp only [pairPaths, small_diagrams.1, columnTwo_diagram, two_cells.2.1,
    columnTwo_cells.2.1, small_orbits.1, small_orbits.2.1, hor.1, hor.2]
  simp only [orbitPaths, List.flatMap_cons, List.flatMap_nil, diagramPaths, initialColumns,
    diagram_counts.1, h, List.range_succ, List.range_zero, List.append_nil, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, two_cells.2.1, two_cells.2.2.1,
    two_cells.2.2.2, columnTwo_cells.2.1, columnTwo_cells.2.2.2]
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · trivial

theorem double_qInteger (q : R) (k : ℕ) :
    qInteger q (2*k) = qInteger q k + q^k * qInteger q k := by
  rw [two_mul, qInteger, Finset.sum_range_add, qInteger, Finset.mul_sum]
  simp only [pow_add]

theorem degree_two_positive (q : R) (k : ℕ) :
    positivePathSum q k (YoungDiagram.ofPartition part2) wordRow (orbitWords 2 part2) =
      qInteger q (2*k) ∧
    positivePathSum q k (YoungDiagram.ofPartition part2) wordRow (orbitWords 2 part11) =
      q * qInteger q k * qInteger q (k-1) ∧
    positivePathSum q k (YoungDiagram.ofPartition part11) wordRow (orbitWords 1 part2) =
      qInteger q k * qInteger q (2*k) ∧
    positivePathSum q k (YoungDiagram.ofPartition part11) wordRow (orbitWords 1 part11) = 0 := by
  have hw : (YoungDiagram.ofPartition part2).rowLen 0 = 2 := by
    rw [small_diagrams.1, two_cells.2.1]
  have hc : (YoungDiagram.ofPartition part11).rowLen 0 = 1 := by
    rw [columnTwo_diagram, columnTwo_cells.2.1]
  have hw' (ν : Nat.Partition 2) := congrArg (fun s => orbitWords s ν) hw
  have hc' (ν : Nat.Partition 2) := congrArg (fun s => orbitWords s ν) hc
  rw [← hw' part2, ← hw' part11, ← hc' part2, ← hc' part11, exponent_total q k part2 part2, exponent_total q k part2 part11,
    exponent_total q k part11 part2, exponent_total q k part11 part11, small_diagrams.1,
    columnTwo_diagram, degree_two_data.1, degree_two_data.2.1, degree_two_data.2.2.1,
    degree_two_data.2.2.2]
  simp [exponentTerm, positiveHook, cellArm, cellHeight, two_cells.2.1, two_cells.2.2.1,
    two_cells.2.2.2, columnTwo_cells.2.1, columnTwo_cells.2.2.1, columnTwo_cells.2.2.2,
    Nat.mul_comm k 2, double_qInteger]
  exact ⟨by ring, by ring, by ring⟩

/-- Evaluation of the sorted positive sum in the earlier draft's small examples. -/
noncomputable def sortedEvaluation (q : R) {n k : ℕ} (μ : Nat.Partition n)
    (hk : 1 ≤ k) (ν : Nat.Partition n) : R :=
  let D := YoungDiagram.ofPartition (sigma μ hk)
  positivePathSum q k D wordRow (orbitWords (D.rowLen 0) ν)

theorem degree_two_sorted (q : R) {k : ℕ} (hk : 1 ≤ k) :
    sortedEvaluation q part2 hk part2 = qInteger q (2*k) ∧
    sortedEvaluation q part2 hk part11 = q * qInteger q k * qInteger q (k-1) ∧
    sortedEvaluation q part11 hk part2 = qInteger q k * qInteger q (2*k) ∧
    sortedEvaluation q part11 hk part11 = 0 := by
  have hw : (YoungDiagram.ofPartition part2).rowLen 0 = 2 := by
    rw [small_diagrams.1, two_cells.2.1]
  have hc : (YoungDiagram.ofPartition part11).rowLen 0 = 1 := by
    rw [columnTwo_diagram, columnTwo_cells.2.1]
  simp only [sortedEvaluation, sigma11, hc]
  rcases eq_or_lt_of_le hk with he | ht
  · subst k
    obtain ⟨_, _, h₁, h₂⟩ := degree_two_positive q 1
    simp [sigma2, hc, h₁, h₂, qInteger_succ, qInteger_zero]
  · rw [sigma2_of_two_le ht, hw]
    exact degree_two_positive q k

theorem degree_two_at_one (q : R) :
    sortedEvaluation q part2 (k := 1) (by decide) part2 = 1+q ∧
    sortedEvaluation q part2 (k := 1) (by decide) part11 = 0 ∧
    sortedEvaluation q part11 (k := 1) (by decide) part2 = 1+q ∧
    sortedEvaluation q part11 (k := 1) (by decide) part11 = 0 := by
  simpa [qInteger_succ, qInteger_zero] using degree_two_sorted q (k := 1) le_rfl

end PathExamples

end LeanSF.HKOYEPositivity

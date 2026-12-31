module

public import Papers.HKOYEPositivity.Cyclic
public import Papers.HKOYEPositivity.PathExamples
public import Papers.HKOYEPositivity.PathTotal
public import Papers.HKOYEPositivity.CellWeights

/-! # Small-degree calculations with actual orbits

The expressions below use the entire list of paths for each partition
pair.  The terms are evaluated directly as products, without division.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

namespace PathExamples

open Finset

/-- The local identities of Example 3.3, including the empty array. -/
theorem three_three_local {K : Type*} [Field K] {q t : K} {C : Columns → K}
    (c : CoeffRules q t C) :
    C [(2,0),(0,2)] = 0 ∧ C [(1,1),(1,1)] = C [(0,0),(0,0)] ∧ C [(0,0),(0,0)] = 1 ∧
    C [(0,1),(2,1)] = q * C [(2,1),(0,1)] + (q-1) * 1 ∧
    C [(2,1),(0,1)] = t * C [(0,1),(2,1)] := by
  have hd : C [(1,1),(1,1)] = C [(0,0),(0,0)] :=
    c.lower _ (by rfl) (by simp) (by simp)
  have he : C [(0,0),(0,0)] = 1 := by
    exact (c.erase [] [(0,0)] rfl).trans ((c.erase [] [] rfl).trans c.empty)
  refine ⟨c.obstruction _ rfl 2 (by decide) (by simp), hd, he, ?_, ?_⟩
  · simpa [List.range_succ, hd, he] using c.swapPos [] [] 1 2 1 (by decide) rfl
  · simpa using c.rotate_zero [(2,1)] 1 rfl

theorem three_three {K : Type*} [Field K] {q t : K} {C : Columns → K}
    (c : CoeffRules q t C) (h : 1 - q * t ≠ 0) :
    C [(2,1),(0,1)] = (q-1) * t / (1 - q*t) ∧
    C [(0,1),(2,1)] = (q-1) / (1 - q*t) ∧
    C [(1,1),(1,1)] = 1 ∧ C [(2,0),(0,2)] = 0 := by
  obtain ⟨hz, hd, he, hb, hr⟩ := three_three_local c
  obtain ⟨ha, hf⟩ := three_three_values q t _ _ h hb hr
  obtain ⟨_, hs, ht⟩ := four_four_values q t
  exact ⟨hf.trans ht, ha.trans hs, hd.trans he, hz⟩

/-- Concrete input partitions of sizes two through four. -/
def part2 : Nat.Partition 2 := Nat.Partition.ofSums 2 ([2] : List ℕ) rfl

def part11 : Nat.Partition 2 := Nat.Partition.ofSums 2 ([1,1] : List ℕ) rfl

def part3 : Nat.Partition 3 := Nat.Partition.ofSums 3 ([3] : List ℕ) rfl

def part21 : Nat.Partition 3 := Nat.Partition.ofSums 3 ([2,1] : List ℕ) rfl

def part22 : Nat.Partition 4 := Nat.Partition.ofSums 4 ([2,2] : List ℕ) rfl

def part31 : Nat.Partition 4 := Nat.Partition.ofSums 4 ([3,1] : List ℕ) rfl

theorem small_diagrams :
    YoungDiagram.ofPartition part2 = two ∧ YoungDiagram.ofPartition part21 = twoOne ∧
    YoungDiagram.ofPartition part22 = square := by
  have ha : part2 = two.toPartition diagram_counts.1 := by
    apply Nat.Partition.ext
    change _ = (two.rowLens : Multiset ℕ)
    unfold two
    rw [YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl
  have hb : part21 = twoOne.toPartition diagram_counts.2.1 := by
    apply Nat.Partition.ext
    change _ = (twoOne.rowLens : Multiset ℕ)
    unfold twoOne
    rw [YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl
  have hc : part22 = square.toPartition diagram_counts.2.2 := by
    apply Nat.Partition.ext
    change _ = (square.rowLens : Multiset ℕ)
    unfold square
    rw [YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl
  simp only [ha, hb, hc, YoungDiagram.ofPartition_toPartition, and_self]

theorem small_orbits :
    orbitWords 2 part11 = [[1,1]] ∧
    orbitWords 2 part2 = [[0,2],[2,0]] ∧
    orbitWords 2 part3 = [[0,3],[3,0]] ∧
    orbitWords 2 part31 = [[1,3],[3,1]] ∧
    orbitWords 2 part21 = [[1,2],[2,1]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Record the cells remaining in the hook product, and both exponents
of the exit factors in chronological order. -/
def termData (D : YoungDiagram) (es : List Exit) : Finset (ℕ × ℕ) × List (ℕ × ℕ) :=
  (unused D es, es.map (fun e => (e.beta, e.epsilon * e.h)))

theorem small_data :
    (pairPaths part2 part11).map (fun p => termData two p.2) =
      [({(0,0),(0,1)},[])] ∧
    (pairPaths part2 part2).map (fun p => termData two p.2) =
      [({(0,1)},[(0,0)]), ({(0,1)},[(0,1)])] ∧
    (pairPaths part21 part3).map (fun p => termData twoOne p.2) =
      [({(0,1),(1,0)},[(0,0)]), ({(0,0),(1,0)},[(0,1)]), ({(1,0)},[(0,1),(0,2)])] ∧
    (pairPaths part22 part31).map (fun p => termData square p.2) =
      [({(0,0),(0,1),(1,1)},[(0,0)]), ({(0,0),(0,1),(1,1)},[(0,1)])] ∧
    (pairPaths part21 part21).map (fun p => termData twoOne p.2) =
      [({(0,0),(0,1),(1,0)},[])] := by
  simp only [pairPaths, small_diagrams.1, small_diagrams.2.1, small_diagrams.2.2,
    two_cells.2.1, twoOne_cells.2.1, square_cells.2.1, small_orbits.1, small_orbits.2.1,
    small_orbits.2.2.1, small_orbits.2.2.2.1, small_orbits.2.2.2.2]
  simp only [orbitPaths, List.flatMap_cons, List.flatMap_nil, diagramPaths, initialColumns,
    diagram_counts.1, diagram_counts.2.1, diagram_counts.2.2, List.range_succ, List.range_zero,
    List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    two_cells.2.1, two_cells.2.2.1, two_cells.2.2.2, twoOne_cells.2.1,
    twoOne_cells.2.2.2.1, twoOne_cells.2.2.2.2, square_cells.2.1, square_cells.2.2.2.1,
    square_cells.2.2.2.2]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

variable {R : Type*} [CommRing R]

def weightData (q t : R) (D : YoungDiagram)
    (p : Finset (ℕ × ℕ) × List (ℕ × ℕ)) : R :=
  (∏ u ∈ p.1, hookFactor q t D u) *
    (p.2.map (fun e => (q-1) * q ^ e.1 * t ^ e.2)).prod

theorem weighted (q t : R) {n : ℕ} (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    pathSum q t D wordRow (orbitWords (D.rowLen 0) ν) =
      (((pairPaths μ ν).map (fun p => termData D p.2)).map (weightData q t D)).sum := by
  dsimp only
  rw [List.map_map]
  simp only [Function.comp_def, weightData, termData, List.map_map]
  rfl

theorem two_hook (q t : R) :
    (∏ u ∈ two.cells, hookFactor q t two u) = (1-t) * (1-q*t) := by
  simp [two_cells.1, hookFactor, cellArm, cellHeight,
    two_cells.2.1, two_cells.2.2.1, two_cells.2.2.2]
  ring

theorem twoOne_hook (q t : R) :
    (∏ u ∈ twoOne.cells, hookFactor q t twoOne u) = (1-q*t^2) * (1-t)^2 := by
  simp [twoOne_cells.1, hookFactor, cellArm, cellHeight, twoOne_cells.2.1,
    twoOne_cells.2.2.1, twoOne_cells.2.2.2.1, twoOne_cells.2.2.2.2]
  ring

theorem square_hook (q t : R) :
    (∏ u ∈ square.cells, hookFactor q t square u) = (1-q*t^2) * (1-t^2) * (1-q*t) * (1-t) := by
  simp [square_cells.1, hookFactor, cellArm, cellHeight, square_cells.2.1,
    square_cells.2.2.1, square_cells.2.2.2.1, square_cells.2.2.2.2]
  ring

/-- Example 3.7 and the other elementary coordinate for μ = (2). -/
theorem four_four (q t : R) :
    let D := YoungDiagram.ofPartition part2
    pathSum q t D wordRow (orbitWords (D.rowLen 0) part11) = (1-t) * (1-q*t) ∧
    pathSum q t D wordRow (orbitWords (D.rowLen 0) part2) = (q-1) * (1-t^2) := by
  dsimp only
  rw [weighted q t part2 part11, weighted q t part2 part2, small_diagrams.1,
    small_data.1, small_data.2.1]
  simp [weightData, hookFactor, cellArm, cellHeight,
    two_cells.2.1, two_cells.2.2.1, two_cells.2.2.2]
  constructor <;> ring

/-- Example 4.4 and the additional orbit with just one empty path. -/
theorem five_three (q t : R) :
    let D := YoungDiagram.ofPartition part21
    pathSum q t D wordRow (orbitWords (D.rowLen 0) part3) = (q-1) * (1-t) * (1-t^3) ∧
    pathSum q t D wordRow (orbitWords (D.rowLen 0) part21) = (1-q*t^2) * (1-t)^2 := by
  dsimp only
  rw [weighted q t part21 part3, weighted q t part21 part21, small_diagrams.2.1,
    small_data.2.2.1, small_data.2.2.2.2]
  simp [weightData, hookFactor, cellArm, cellHeight, twoOne_cells.2.1,
    twoOne_cells.2.2.1, twoOne_cells.2.2.2.1, twoOne_cells.2.2.2.2]
  constructor <;> ring

/-- Supplementary coefficient from an earlier draft for the square in Example 4.3. -/
theorem five_four (q t : R) :
    let D := YoungDiagram.ofPartition part22
    pathSum q t D wordRow (orbitWords (D.rowLen 0) part31) = (q-1) * (1-q*t^2) * (1-t^2)^2 := by
  dsimp only
  rw [weighted q t part22 part31, small_diagrams.2.2, small_data.2.2.2.1]
  simp [weightData, hookFactor, cellArm, cellHeight, square_cells.2.1,
    square_cells.2.2.1, square_cells.2.2.2.1, square_cells.2.2.2.2]
  ring

end PathExamples

end LeanSF.HKOYEPositivity

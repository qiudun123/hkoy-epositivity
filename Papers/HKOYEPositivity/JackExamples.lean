module

public import Papers.HKOYEPositivity.CyclicExamples
public import Papers.HKOYEPositivity.JackTerm

/-! # Supplementary calculations of the signed Jack sum before sorting

The example of degree three is evaluated in any commutative ring.
A witness in degree five exhibits a negative individual summand.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

namespace PathExamples

open Finset

variable {R : Type*} [CommRing R]

def jackData (a : R) (D : YoungDiagram)
    (p : Finset (ℕ × ℕ) × List (ℕ × ℕ)) : R :=
  (-a)^p.2.length * ∏ u ∈ p.1, (a * (cellArm D u : R) + (cellHeight D u : R))

theorem jack_terms (a : R) {n : ℕ} (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (pairPaths μ ν).map (fun p => jackPathTerm a D p.2) =
      ((pairPaths μ ν).map (fun p => termData D p.2)).map (jackData a D) := by
  dsimp only
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, termData, jackData, List.length_map, jackPathTerm]

/-- With the word 03 listed first, followed by the two paths for 30. -/
theorem jack21_terms (a : R) :
    let D := YoungDiagram.ofPartition part21
    (pairPaths part21 part3).map (fun p => jackPathTerm a D p.2) =
      [-a, -a * (a + 2), (-a)^2] ∧
    (pairPaths part21 part21).map (fun p => jackPathTerm a D p.2) = [a + 2] := by
  dsimp only
  rw [jack_terms a part21 part3, jack_terms a part21 part21, small_diagrams.2.1,
    small_data.2.2.1, small_data.2.2.2.2]
  simp [jackData, cellArm, cellHeight, twoOne_cells.2.1,
    twoOne_cells.2.2.1, twoOne_cells.2.2.2.1, twoOne_cells.2.2.2.2]

theorem jack21_one_path :
    (pairPaths part21 part21).map (fun p => (p.1, pathLabels p.2)) = [([2,1], [])] := by
  simp only [pairPaths, small_diagrams.2.1, twoOne_cells.2.1, small_orbits.2.2.2.2,
    orbitPaths, List.flatMap_cons, List.flatMap_nil, diagramPaths, initialColumns,
    diagram_counts.2.1, List.range_succ, List.range_zero, List.append_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    twoOne_cells.2.2.2.1, twoOne_cells.2.2.2.2]
  decide +kernel

def part111 : Nat.Partition 3 := Nat.Partition.ofSums 3 ([1,1,1] : List ℕ) rfl

theorem partition_three_cases (ν : Nat.Partition 3) :
    ν = part3 ∨ ν = part21 ∨ ν = part111 := by
  have hs := partitionRows_mem ν
  rw [show partitionLists 3 = [[1,1,1],[2,1],[3]] by decide +kernel] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  have hν := partitionRows_multiset ν
  rcases hs with h | h | h <;> rw [h] at hν
  · exact Or.inr (Or.inr (Nat.Partition.ext hν.symm))
  · exact Or.inr (Or.inl (Nat.Partition.ext hν.symm))
  · exact Or.inl (Nat.Partition.ext hν.symm)

/-- All three elementary coordinates, with the zero case included. -/
theorem jack21 (a : R) (ν : Nat.Partition 3) :
    let D := YoungDiagram.ofPartition part21
    jackPathSum a D wordRow (orbitWords (D.rowLen 0) ν) =
      if ν = part21 then a + 2 else if ν = part3 then -3*a else 0 := by
  change ((pairPaths part21 ν).map
    (fun p => jackPathTerm a (YoungDiagram.ofPartition part21) p.2)).sum = _
  rcases partition_three_cases ν with rfl | rfl | rfl
  · rw [(jack21_terms a).1, ite_eq_right (by decide +kernel), ite_eq_left rfl]
    simp only [List.sum_cons, List.sum_nil]
    ring
  · rw [(jack21_terms a).2, ite_eq_left rfl, List.sum_singleton]
  · have hor : orbitWords 2 part111 = [] := by decide +kernel
    rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
    simp [pairPaths, small_diagrams.2.1, twoOne_cells.2.1, hor, orbitPaths]

def part41 : Nat.Partition 5 := Nat.Partition.ofSums 5 ([4,1] : List ℕ) rfl

def part32 : Nat.Partition 5 := Nat.Partition.ofSums 5 ([3,2] : List ℕ) rfl

def fourOne : YoungDiagram := YoungDiagram.ofRowLens [4,1] (by decide)

theorem fourOne_diagram : YoungDiagram.ofPartition part41 = fourOne := by
  have h : fourOne.card = 5 := by decide +kernel
  have he : part41 = fourOne.toPartition h := by
    apply Nat.Partition.ext
    change _ = (fourOne.rowLens : Multiset ℕ)
    unfold fourOne
    rw [YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl
  rw [he, YoungDiagram.ofPartition_toPartition]

theorem fourOne_cells :
    fourOne.rowLen 0 = 4 ∧ fourOne.rowLen 1 = 1 ∧ fourOne.colLen 0 = 2 ∧
    fourOne.colLen 1 = 1 ∧ fourOne.colLen 2 = 1 ∧ fourOne.colLen 3 = 1 := by
  simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- The unsorted formula can contain negative summands. For k=1 the
path from 3200 with used cells (1,3),(1,2) has product -1. -/
theorem negative_summand :
    let D := YoungDiagram.ofPartition part41
    ∃ es, ([3,2,0,0],es) ∈ pairPaths part41 part32 ∧
      es.map Exit.cell = [(0,2),(0,1)] ∧
      (∏ u ∈ unused D es, ((cellHeight D u : ℤ) - (cellArm D u : ℤ))) = -1 := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := fourOne_cells
  have h : ∃ es ∈ diagramPaths fourOne (wordRow [3,2,0,0]),
      es.map Exit.cell = [(0,2),(0,1)] ∧ unused fourOne es = {(0,0),(0,3),(1,0)} := by
    rw [diagramPaths, show fourOne.card = 5 by decide +kernel]
    simp only [initialColumns, ha, List.range_succ, List.range_zero,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, hc, hd, he, hf]
    decide +kernel
  obtain ⟨es, hes, hused, hun⟩ := h
  refine ⟨es, mem_pairPaths.mpr ?_, hused, ?_⟩
  · rw [fourOne_diagram, ha]
    exact ⟨mem_orbitWords.mpr ⟨rfl,rfl,rfl⟩, mem_diagramPaths.mp hes⟩
  · simp [fourOne_diagram, hun, cellHeight, cellArm, ha, hb, hc, hf]

end PathExamples

end LeanSF.HKOYEPositivity

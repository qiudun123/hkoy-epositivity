module

public import Papers.HKOYEPositivity.SortedExamples

/-! # Supplementary tables for (4,2,1) and (3,3,1) from an earlier draft

The rows are obtained from the complete orbit of (3,3,1) and all
successful paths, in the order used in the earlier draft. Cell coordinates
in the displayed rows start at one.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

namespace PathExamples

open Finset FiniteGeometric

theorem big_size :
    big.rowLen 0 = 4 ∧ big.rowLen 1 = 2 ∧ big.rowLen 2 = 1 ∧
    big.colLen 0 = 3 ∧ big.colLen 1 = 2 ∧ big.colLen 2 = 1 ∧ big.colLen 3 = 1 := by
  simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem big_conjugate : partitionRows part421.conjugate = [3,2,1,1] := by
  rw [PathCount.conjugate_rows, big_diagram]
  apply List.ext_getElem
  · rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose, big_size.1]
    rfl
  · intro i hi hj
    rw [YoungDiagram.get_rowLens, YoungDiagram.rowLen_transpose]
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases i
    · exact big_size.2.2.2.1
    · exact big_size.2.2.2.2.1
    · exact big_size.2.2.2.2.2.1
    · exact big_size.2.2.2.2.2.2

/-- The cells in the order of the cell table, internally zero-based. -/
def tableCells : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0)]

theorem table_cells :
    tableCells.Nodup ∧ tableCells.toFinset = big.cells ∧
    tableCells.map (fun u => (u.1+1,u.2+1)) =
      [(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(3,1)] ∧
    tableCells.map (cellArm big) = [3,2,1,0,1,0,0] ∧
    tableCells.map (cellHeight big) = [3,2,1,1,2,1,1] ∧
    tableCells.map (fun u => 2 * cellHeight big u - cellArm big u) = [3,2,1,2,3,2,2] := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := big_size
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_,?_,?_⟩ <;>
    simp only [tableCells, List.map_cons, List.map_nil, cellArm, cellHeight,
      ha, hb, hc, hd, he, hf, hg]

theorem big_orbit :
    orbitWords 4 part331 =
      [[0,1,3,3], [0,3,1,3], [0,3,3,1], [1,0,3,3], [1,3,0,3], [1,3,3,0],
       [3,0,1,3], [3,0,3,1], [3,1,0,3], [3,1,3,0], [3,3,0,1], [3,3,1,0]] := by
  decide +kernel

/-- One step in the path table with its label, cell, wrap flag and crossing count. -/
def tableStep (e : Exit) : (ℕ × Option ℕ) × (ℕ × ℕ) × ℕ × ℕ :=
  (e.label, (e.cell.1+1,e.cell.2+1), e.epsilon, e.beta)

/-- The five cells appearing in every complement. -/
def shared : Finset (ℕ × ℕ) := {(0,0),(0,3),(1,0),(1,1),(2,0)}

/-- The remaining columns of the path table, including the unused cells and
the aggregate exponents that determine the contribution. -/
abbrev TableItem :=
    (List ℕ × List ((ℕ × Option ℕ) × (ℕ × ℕ) × ℕ × ℕ)) ×
      Finset (ℕ × ℕ) × ℕ × ℕ

def tableRow (p : List ℕ × List Exit) : TableItem :=
  ((p.1, p.2.map tableStep), exponentData big p.2)

abbrev tableDecEq : DecidableEq TableItem := by
  let _ : DecidableEq ((ℕ × Option ℕ) × (ℕ × ℕ) × ℕ × ℕ) := inferInstance
  let _ : DecidableEq (Finset (ℕ × ℕ) × ℕ × ℕ) := inferInstance
  exact inferInstance

attribute [local instance] tableDecEq

theorem table_paths :
    (pairPaths part421 part331).map tableRow =
      [(([3,0,1,3], [((2,some 2),(1,2),0,1)]), insert (0,2) shared, 1,2),
       (([3,0,3,1], [((1,some 2),(1,2),0,0)]), insert (0,2) shared, 0,2),
       (([3,1,0,3], [((3,none),(1,3),1,1), ((1,some 2),(1,2),0,0)]), shared, 1,2),
       (([3,1,3,0], [((2,none),(1,3),1,0), ((1,some 2),(1,2),0,0)]), shared, 0,2),
       (([3,3,0,1], [((3,some 1),(1,3),1,1)]), insert (0,1) shared, 1,0),
       (([3,3,0,1], [((3,none),(1,3),1,1), ((3,some 2),(1,2),1,1)]), shared, 2,0),
       (([3,3,1,0], [((2,some 1),(1,3),1,0)]), insert (0,1) shared, 0,0),
       (([3,3,1,0], [((2,none),(1,3),1,0), ((3,some 2),(1,2),1,1)]), shared, 1,0)] := by
  obtain ⟨ha,_,_,hd,he,hf,hg⟩ := big_size
  simp only [pairPaths, big_diagram, ha, big_orbit, orbitPaths, List.flatMap_cons,
    List.flatMap_nil, diagramPaths, initialColumns, big_card, List.range_succ, List.range_zero,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, hd, he, hf, hg]
  decide +kernel

theorem table_counts :
    (orbitWords 4 part331).length = 12 ∧
    ((pairPaths part421 part331).map Prod.fst).toFinset.card = 6 ∧
    (pairPaths part421 part331).length = 8 := by
  have he : (pairPaths part421 part331).map Prod.fst =
      ((pairPaths part421 part331).map tableRow).map (fun u => u.1.1) := by
    rw [List.map_map]
    rfl
  rw [big_orbit, he, ← List.length_map (f := tableRow), table_paths]
  decide +kernel

/-- The path starting at 3103 in Example 4.3, with both intermediate
arrays before the final reduction. -/
theorem table_exchange :
    initialColumns big (wordRow [3,1,0,3]) = [(3,3),(1,2),(0,1),(3,1)] ∧
    ∃ es ∈ diagramPaths big (wordRow [3,1,0,3]),
      es.map statistics = [(3,1,1,2,1), (3,2,1,3,2)] ∧
      es.map describe =
        [((3,none),1,1,[(3,3),(1,1),(0,2),(3,1)]),
         ((1,some 2),0,0,[(3,3),(1,1),(2,2),(1,1)])] ∧
      reduction [(3,3),(1,1),(2,2),(1,1)] = [] := by
  obtain ⟨ha,_,_,hd,he,hf,hg⟩ := big_size
  simp only [diagramPaths, initialColumns, ha, big_card, List.range_succ, List.range_zero,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, hd, he, hf, hg]
  constructor
  · rfl
  · let ps := allPaths 7 0 [(3,3),(1,2),(0,1),(3,1)]
    let hz : 0 < ps.length := by unfold ps; decide +kernel
    refine ⟨ps[0], List.getElem_mem hz, ?_,?_,?_⟩
    · unfold hz ps
      decide +kernel
    · unfold hz ps
      decide +kernel
    · decide +kernel

theorem table_exponents :
    (pairPaths part421 part331).map (fun p => exponentData big p.2) =
      [(insert (0,2) shared,1,2), (insert (0,2) shared,0,2), (shared,1,2), (shared,0,2),
       (insert (0,1) shared,1,0), (shared,2,0), (insert (0,1) shared,0,0), (shared,1,0)] := by
  have h := congrArg (List.map Prod.snd) table_paths
  rw [List.map_map] at h
  exact h

variable {R : Type*} [CommSemiring R]

/-- The common factor V from the five cells which never occur as exits. -/
def common (q : R) : R := q^4 * qInteger q 3 ^ 2 * qInteger q 2 ^ 3

theorem common_eq (q : R) :
    (∏ u ∈ shared, positiveHook q 2 big u) = common q := by
  obtain ⟨ha,hb,hc,hd,he,_,hg⟩ := big_size
  simp [shared, positiveHook, cellArm, cellHeight, ha,hb,hc,hd,he,hg,common]
  ring

theorem extra_cells (q : R) :
    positiveHook q 2 big (0,2) = q ∧
    positiveHook q 2 big (0,1) = q^2 * qInteger q 2 := by
  obtain ⟨ha,_,_,_,he,hf,_⟩ := big_size
  simp [positiveHook, cellArm, cellHeight, ha,he,hf, qInteger_succ]

theorem table_terms (q : R) :
    (pairPaths part421 part331).map (fun p => positivePathTerm q 2 big p.2) =
      [q^6 * common q, q^5 * common q, q^5 * common q, q^4 * common q,
       q^3 * qInteger q 2 * common q, q^2 * common q, q^2 * qInteger q 2 * common q,
       q * common q] := by
  have ht := exponent_terms q 2 part421 part331
  dsimp only at ht
  rw [big_diagram, table_exponents] at ht
  rw [ht]
  have h₁ : (0,1) ∉ shared := by decide +kernel
  have h₂ : (0,2) ∉ shared := by decide +kernel
  simp only [List.map_cons, List.map_nil, exponentTerm, Finset.prod_insert h₁,
    Finset.prod_insert h₂, common_eq, (extra_cells q).1, (extra_cells q).2, List.cons.injEq,
    and_true]
  repeat' first | constructor | ring

/-- The last column summed in the universal commutative semiring. -/
theorem table_total (q : R) :
    positivePathSum q 2 big wordRow (orbitWords 4 part331) =
      common q * (q + 2*q^2 + 2*q^3 + 2*q^4 + 2*q^5 + q^6) := by
  have h : (YoungDiagram.ofPartition part421).rowLen 0 = 4 := by
    rw [big_diagram, big_size.1]
  have he : pairPaths part421 part331 = orbitPaths big wordRow (orbitWords 4 part331) := by
    rw [pairPaths]
    rw [h, big_diagram]
  have hs : qInteger q 2 = 1+q := by simp [qInteger_succ]
  rw [positivePathSum, ← he, table_terms, hs]
  simp only [List.sum_cons, List.sum_nil]
  ring

theorem table_factored (q : R) :
    sortedEvaluation q part52 (k := 2) (by decide) part331 =
      q^5 * qInteger q 2 ^ 4 * qInteger q 3 ^ 2 * qInteger q 5 := by
  have h : q + 2*q^2 + 2*q^3 + 2*q^4 + 2*q^5 + q^6 = q * qInteger q 2 * qInteger q 5 := by
    simp [qInteger_succ]
    ring
  simp only [sortedEvaluation, sigma52, big_diagram, big_size.1, table_total, h, common]
  ring

theorem table_one : sortedEvaluation (1 : ℕ) part52 (k := 2) (by decide) part331 = 720 := by
  rw [table_factored]
  decide +kernel

theorem table_marked :
    Fintype.card (MarkedPath big 2 wordRow (orbitWords 4 part331)) = 720 := by
  rw [← marked_total big 2 wordRow (orbitWords_nodup _ _)]
  simpa only [sortedEvaluation, sigma52, big_diagram, big_size.1] using table_one

theorem table_sorted_witness :
    sortedWitness part52 (k := 2) (by decide) wordRow (orbitWords 4 part331) =
      (Polynomial.X : Polynomial ℕ)^5 * qInteger Polynomial.X 2 ^ 4 *
        qInteger Polynomial.X 3 ^ 2 * qInteger Polynomial.X 5 := by
  simpa only [sortedWitness, sortedEvaluation, sigma52, big_diagram, big_size.1] using
    table_factored (Polynomial.X : Polynomial ℕ)

end PathExamples

end LeanSF.HKOYEPositivity

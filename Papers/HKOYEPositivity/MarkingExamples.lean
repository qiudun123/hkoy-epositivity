module

public import Papers.HKOYEPositivity.SortedExamples
public import Papers.HKOYEPositivity.NormalizedVector
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Empty and marked paths in degrees zero, two and three -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.PathExamples

open CoefficientField SymmetricFunction Finset FiniteGeometric

open scoped Classical

/-- The empty shape admits one initial word and one path with no steps. -/
theorem empty_pair_paths (μ ν : Nat.Partition 0) : pairPaths μ ν = [([],[])] := by
  let D := YoungDiagram.ofPartition μ
  have hc : D.card = 0 := YoungDiagram.card_ofPartition μ
  have he : D.cells = ∅ := card_eq_zero.mp hc
  have hw : D.rowLen 0 = 0 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, he]
    simp
  have ho : orbitWords 0 ν = [[]] := by
    rw [show ν = Nat.Partition.indiscrete 0 from Subsingleton.elim _ _]
    decide +kernel
  change orbitPaths D wordRow (orbitWords (D.rowLen 0) ν) = _
  rw [hw, ho]
  simp only [orbitPaths, List.flatMap_cons, List.flatMap_nil, List.append_nil, diagramPaths,
    initialColumns, hc, hw, List.range_zero, List.map_nil]
  decide +kernel

/-- The degree-zero path contributes the empty product. -/
theorem empty_positive_sum {R : Type*} [CommSemiring R] (x : R) (k : ℕ)
    (μ ν : Nat.Partition 0) :
    let D := YoungDiagram.ofPartition μ
    positivePathSum x k D wordRow (orbitWords (D.rowLen 0) ν) = 1 := by
  let D := YoungDiagram.ofPartition μ
  have he : D.cells = ∅ := card_eq_zero.mp (YoungDiagram.card_ofPartition μ)
  change ((pairPaths μ ν).map (fun p => positivePathTerm x k D p.2)).sum = 1
  rw [empty_pair_paths]
  simp [positivePathTerm, unused, he, pathWeight]

/-- One marking in total and one of weight zero, including for every positive k. -/
theorem empty_marked_path (μ ν : Nat.Partition 0) (k : ℕ) :
    let D := YoungDiagram.ofPartition μ
    let O := orbitWords (D.rowLen 0) ν
    Fintype.card (MarkedPath D k wordRow O) = 1 ∧
      ∀ j : ℕ, Fintype.card {p : MarkedPath D k wordRow O // markWeight p.2 = j} =
        if j = 0 then 1 else 0 := by
  let D := YoungDiagram.ofPartition μ
  have ho := orbitWords_nodup (D.rowLen 0) ν
  constructor
  · exact (marked_total D k wordRow ho).symm.trans (empty_positive_sum _ _ _ _)
  intro j
  exact (marked_coeff D k wordRow ho j).symm.trans
    ((congrArg (fun p : Polynomial ℕ => p.coeff j) (empty_positive_sum _ k μ ν)).trans
      Polynomial.coeff_one)

/-- Both paths of shape and index (2) have two independent choices at
their sole unused cell when k=2. -/
theorem two_markings_each :
    (pairPaths part2 part2).map (fun p => Fintype.card (Marks two 2 p.2)) = [2,2] := by
  let count := fun d : Finset (ℕ × ℕ) × ℕ × ℕ =>
    ∏ u ∈ d.1, (2 * cellHeight two u - cellArm two u)
  calc
    _ = ((pairPaths part2 part2).map (fun p => exponentData two p.2)).map count := by
      rw [List.map_map]
      exact List.map_congr_left fun p _ => marks_card _ _ _
    _ = _ := by
      rw [degree_two_data.2.1]
      simp [count, cellHeight, cellArm, two_cells.2.1, two_cells.2.2.2]

/-- Each of the four weights is attained exactly once, and there are no others. -/
theorem two_markings_by_weight (j : ℕ) :
    let D := YoungDiagram.ofPartition part2
    let O := orbitWords (D.rowLen 0) part2
    Fintype.card {p : MarkedPath D 2 wordRow O // markWeight p.2 = j} =
      if j < 4 then 1 else 0 := by
  have h := positiveElementary_marks part2 part2 (k := 2) (by decide) j
  have hp : positiveElementary part2 part2 (k := 2) (by decide) =
      qInteger Polynomial.X 4 := (degree_two_sorted _ (k := 2) (by decide)).1
  dsimp only at h ⊢
  rw [sigma2_of_two_le le_rfl, hp, qInteger, Polynomial.finsetSum_coeff] at h
  rw [← h]
  simp only [Polynomial.coeff_X_pow, sum_ite_eq, mem_range]

/-- The original row has a first cell with arm two and inclusive leg one. -/
theorem three_bad_arm :
    let D := YoungDiagram.ofPartition part3
    (0,0) ∈ D ∧ cellArm D (0,0) = 2 ∧ cellHeight D (0,0) = 1 := by
  let D := YoungDiagram.ofPartition part3
  have hr : partitionRows part3 = [3] := rows_eq rfl (by decide)
  have h₀ : D.rowLen 0 = 3 := (row_at part3 0).trans (by rw [hr]; rfl)
  have h₁ : D.rowLen 1 = 0 := (row_at part3 1).trans (by rw [hr]; rfl)
  have hu : (0,0) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < D.rowLen 0)
  have hl : 0 < D.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hu
  have hh : D.colLen 0 ≤ 1 := by
    by_contra! he
    have : 0 < D.rowLen 1 := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr he)
    omega
  exact ⟨hu, show D.rowLen 0 - 0 - 1 = 2 by omega, show D.colLen 0 - 0 = 1 by omega⟩

/-- The full padded rearrangement and the resulting representative for the row of three. -/
theorem three_sorted :
    List.ofFn (shifted part3 1) = [3,1,2,3] ∧ List.ofFn (ordered part3 1) = [1,2,3,3] ∧
      sigma part3 (k := 1) le_rfl = part111 := by
  have hr : partitionRows part3 = [3] := rows_eq rfl (by decide)
  have hc : partitionRows part111 = [1,1,1] := rows_eq rfl (by decide)
  have ha : List.ofFn (shifted part3 1) = [3,1,2,3] := by
    rw [shifted_list,hr]
    decide +kernel
  have hb : List.ofFn (ordered part3 1) = [1,2,3,3] := by
    apply ordered_list
    · rw [ha]
      decide +kernel
    · decide
  refine ⟨ha,hb,sigma_of_ordered _ _ _ ?_⟩
  rw [hb,shifted_list,hc]
  decide +kernel

/-- The diagram after sorting the row of length three. -/
def columnThree : YoungDiagram := YoungDiagram.ofRowLens [1,1,1] (by decide)

/-- The partition and its explicit diagram agree. -/
theorem columnThree_diagram : YoungDiagram.ofPartition part111 = columnThree := by
  have h : columnThree.card = 3 := by decide +kernel
  have he : part111 = columnThree.toPartition h := by
    apply Nat.Partition.ext
    change _ = (columnThree.rowLens : Multiset ℕ)
    unfold columnThree
    rw [YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl
  rw [he, YoungDiagram.ofPartition_toPartition]

/-- The cells have zero arms and their inclusive legs run from three down to one. -/
theorem columnThree_cells :
    columnThree.cells = {(0,0),(1,0),(2,0)} ∧ columnThree.rowLen 0 = 1 ∧
      columnThree.rowLen 1 = 1 ∧ columnThree.rowLen 2 = 1 ∧ columnThree.colLen 0 = 3 ∧
    [(0,0),(1,0),(2,0)].map (fun u => (cellArm columnThree u, cellHeight columnThree u)) =
      [(0,3),(0,2),(0,1)] := by
  simp only [cellArm, cellHeight, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- A single allowed top word, a diagonal column and its unique path of length zero. -/
theorem columnThree_path :
    orbitWords 1 part3 = [[3]] ∧
      initialColumns columnThree (wordRow [3]) = [(3,3)] ∧ reduction [(3,3)] = [] ∧
      pairPaths part111 part3 = [([3],[])] := by
  have ho : orbitWords 1 part3 = [[3]] := by decide +kernel
  have hi : initialColumns columnThree (wordRow [3]) = [(3,3)] := by
    simp only [initialColumns, columnThree_cells.2.1, List.range_succ, List.range_zero,
      List.nil_append, List.map_cons, List.map_nil, columnThree_cells.2.2.2.2.1]
    rfl
  have hc : columnThree.card = 3 := by decide +kernel
  refine ⟨ho,hi,by decide +kernel,?_⟩
  simp only [pairPaths, columnThree_diagram, columnThree_cells.2.1, ho, orbitPaths,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, diagramPaths, hi,hc]
  decide +kernel

/-- At every other elementary index even the initial orbit is empty. -/
theorem columnThree_no_path (ν : Nat.Partition 3) (h : ν ≠ part3) :
    orbitWords 1 ν = [] ∧ pairPaths part111 ν = [] := by
  have he : orbitWords 1 ν = [] := by
    rcases partition_three_cases ν with hν | rfl | rfl
    · exact (h hν).elim
    · decide +kernel
    · decide +kernel
  refine ⟨he,?_⟩
  simp [pairPaths, columnThree_diagram, columnThree_cells.2.1, he, orbitPaths]

/-- Multiplying the three unused factors gives the elementary coefficient of the sorted path. -/
theorem three_sorted_term {R : Type*} [CommSemiring R] (x : R) :
    sortedEvaluation x part3 (k := 1) le_rfl part3 =
      qInteger x 3 * qInteger x 2 * qInteger x 1 := by
  unfold sortedEvaluation
  rw [three_sorted.2.2]
  change ((pairPaths part111 part3).map
    (fun p => positivePathTerm x 1 (YoungDiagram.ofPartition part111) p.2)).sum = _
  rw [columnThree_path.2.2.2, columnThree_diagram]
  obtain ⟨he,h₀,h₁,h₂,hh,_⟩ := columnThree_cells
  simp [positivePathTerm, unused, used, he, pathWeight, positiveHook, cellHeight, cellArm,
    h₀,h₁,h₂,hh, mul_assoc]

/-- The complete normalized vector of the original row, in product and expanded form. -/
theorem normalizedF_three_at_one {K : Type} [Field K] [Algebra ℚ K]
    (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) :
    (normalizedF part3 1 x).val =
      (qInteger x 3 * qInteger x 2 * qInteger x 1) • elementary K 3 ∧
    (normalizedF part3 1 x).val =
      (1 + 2*x + 2*x^2 + x^3) • elementary K 3 := by
  rw [normalizedF_sigma x hx part3 (k := 1) le_rfl, three_sorted.2.2,
    normalizedF_low _ (by decide), LowDegree.negative_column_three x hx h1]
  constructor
  · congr 1
    simp only [mul_one]
    ring
  · congr 1
    simp only [mul_one, qInteger_succ, qInteger_zero]
    ring

end LeanSF.HKOYEPositivity.PathExamples

module

public import Papers.HKOYEPositivity.Enumeration
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Concrete cyclic arrays and successful and failed continuations. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

namespace PathExamples

/-- Step data for Examples 3.5, 3.7, 4.3 and 4.4. -/
def describe (e : Exit) : (ℕ × Option ℕ) × ℕ × ℕ × Columns :=
  (e.label, e.beta, e.epsilon, e.dest)

/-- Moving position, h and d from Section 3.2, with two auxiliary counts. -/
def statistics (e : Exit) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (e.position, e.h, e.multiplicity, e.low, e.arm)

/-- The displayed cells are one-based in the manuscript. -/
def marked (e : Exit) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((e.cell.1 + 1, e.cell.2 + 1), (e.h, e.arm), (e.beta, e.epsilon))

/-- The six steps of Example 3.5 in cyclic order, with the output of each step. -/
theorem four_two :
    (allExits 0 [(3,3),(1,2),(0,1),(3,1)]).map describe =
      [((1, some 1), 0, 0, [(3,3),(1,2),(1,1),(2,1)]),
       ((1, some 2), 0, 0, [(3,3),(1,2),(2,1),(1,1)]),
       ((2, some 1), 1, 1, [(1,1),(2,3),(1,2),(3,1)]),
       ((2, some 2), 1, 1, [(2,1),(1,3),(1,2),(3,1)]),
       ((2, none), 1, 1, [(3,1),(0,3),(1,2),(3,1)]),
       ((3, none), 1, 1, [(3,3),(1,1),(0,2),(3,1)])] := by
  decide +kernel

/-- The diagram with a row of size two. -/
def two : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)

/-- The diagram with rows of sizes two and one. -/
def twoOne : YoungDiagram := YoungDiagram.ofRowLens [2,1] (by decide)

/-- The two by two square. -/
def square : YoungDiagram := YoungDiagram.ofRowLens [2,2] (by decide)

/-- A two-letter top row, extended by zero. -/
def pair (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | _ + 2 => 0

theorem two_array (a b : ℕ) : initialColumns two (pair a b) = [(a,1),(b,1)] := by
  have hl : two.rowLen 0 = 2 := by rw [YoungDiagram.rowLen_eq_card]; decide +kernel
  have h₁ : two.colLen 0 = 1 := by rw [YoungDiagram.colLen_eq_card]; decide +kernel
  have h₂ : two.colLen 1 = 1 := by rw [YoungDiagram.colLen_eq_card]; decide +kernel
  rw [initialColumns, hl]
  change [(a,two.colLen 0),(b,two.colLen 1)] = _
  rw [h₁, h₂]

theorem diagram_counts : two.card = 2 ∧ twoOne.card = 3 ∧ square.card = 4 := by
  decide +kernel

theorem twoOne_array (a b : ℕ) : initialColumns twoOne (pair a b) = [(a,2),(b,1)] := by
  have hl : twoOne.rowLen 0 = 2 := by rw [YoungDiagram.rowLen_eq_card]; decide +kernel
  have h₁ : twoOne.colLen 0 = 2 := by rw [YoungDiagram.colLen_eq_card]; decide +kernel
  have h₂ : twoOne.colLen 1 = 1 := by rw [YoungDiagram.colLen_eq_card]; decide +kernel
  rw [initialColumns, hl]
  change [(a,twoOne.colLen 0),(b,twoOne.colLen 1)] = _
  rw [h₁, h₂]

theorem square_array (a b : ℕ) : initialColumns square (pair a b) = [(a,2),(b,2)] := by
  have hl : square.rowLen 0 = 2 := by rw [YoungDiagram.rowLen_eq_card]; decide +kernel
  have h₁ : square.colLen 0 = 2 := by rw [YoungDiagram.colLen_eq_card]; decide +kernel
  have h₂ : square.colLen 1 = 2 := by rw [YoungDiagram.colLen_eq_card]; decide +kernel
  rw [initialColumns, hl]
  change [(a,square.colLen 0),(b,square.colLen 1)] = _
  rw [h₁, h₂]

/-- Example 3.5 with auxiliary counts r and D in the tuple (i,h,r,D,d). -/
theorem four_two_counts :
    (allExits 0 [(3,3),(1,2),(0,1),(3,1)]).map statistics =
      List.replicate 6 (3,1,1,2,1) := by
  decide +kernel

/-- The two one-step exits of Example 3.7, distinguished by their wrap flags. -/
theorem four_four_steps :
    (allExits 0 [(0,1),(2,1)]).map describe = [((1,some 1),0,0,[(1,1),(1,1)])] ∧
    (allExits 0 [(2,1),(0,1)]).map describe = [((1,some 1),0,1,[(1,1),(1,1)])] ∧
    (allExits 0 [(0,1),(2,1)]).map statistics = [(1,1,1,2,1)] ∧
    (allExits 0 [(2,1),(0,1)]).map statistics = [(2,1,1,2,1)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem four_four_paths :
    (diagramPaths two (pair 1 1)).map (List.map marked) = [[]] ∧
    (diagramPaths two (pair 0 2)).map (List.map marked) = [[((1,1),(1,1),(0,0))]] ∧
    (diagramPaths two (pair 2 0)).map (List.map marked) = [[((1,1),(1,1),(0,1))]] := by
  simp only [diagramPaths, diagram_counts.1, two_array]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- All first exits and exits after the exchange in Example 4.4 (Figure 3). -/
theorem five_three_steps :
    (allExits 0 [(3,2),(0,1)]).map describe =
      [((1,some 1),0,1,[(1,1),(2,2)]), ((1,some 2),0,1,[(2,1),(1,2)]),
       ((1,none),0,1,[(3,1),(0,2)])] ∧
    (allExits 0 [(3,1),(0,2)]).map describe =
      [((1,some 1),0,1,[(1,2),(2,1)]), ((1,some 2),0,1,[(2,2),(1,1)])] ∧
    (allExits 0 [(0,2),(3,1)]).map describe =
      [((1,some 1),0,0,[(1,2),(2,1)]), ((1,some 2),0,0,[(2,2),(1,1)])] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem five_three_counts :
    (allExits 0 [(3,2),(0,1)]).map statistics = List.replicate 3 (2,1,1,1,0) ∧
    (allExits 0 [(3,1),(0,2)]).map statistics = List.replicate 2 (2,2,1,2,1) ∧
    (allExits 0 [(0,2),(3,1)]).map statistics = List.replicate 2 (1,2,1,2,1) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem five_three_reductions :
    reduction [(1,1),(2,2)] = [] ∧ reduction [(2,1),(1,2)] = [(1,0),(0,1)] ∧
    reduction [(3,1),(0,2)] = [(3,1),(0,2)] ∧
    reduction [(1,2),(2,1)] = [(0,1),(1,0)] ∧ reduction [(2,2),(1,1)] = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem five_three_labels :
    (diagramPaths twoOne (pair 3 0)).map pathLabels =
      [[(1,some 1)], [(1,none),(1,some 2)]] ∧
    (diagramPaths twoOne (pair 0 3)).map pathLabels = [[(1,some 2)]] := by
  simp only [diagramPaths, diagram_counts.2.1, twoOne_array]
  constructor <;> decide +kernel

theorem five_three_paths :
    (diagramPaths twoOne (pair 3 0)).map (List.map marked) =
      [[((1,2),(1,0),(0,1))], [((1,2),(1,0),(0,1)), ((1,1),(2,1),(0,1))]] ∧
    (diagramPaths twoOne (pair 0 3)).map (List.map marked) = [[((1,1),(2,1),(0,0))]] := by
  simp only [diagramPaths, diagram_counts.2.1, twoOne_array]
  constructor <;> decide +kernel

theorem five_four_reductions :
    normalForm 0 [(3,2),(1,2)] = (1,[(2,1),(0,1)]) ∧
    normalForm 0 [(1,2),(3,2)] = (1,[(0,1),(2,1)]) := by
  decide +kernel

/-- In Example 4.3 the square selects a cell in row two after one subtraction. -/
theorem five_four_paths :
    (diagramPaths square (pair 3 1)).map (List.map marked) = [[((2,1),(1,1),(0,1))]] ∧
    (diagramPaths square (pair 1 3)).map (List.map marked) = [[((2,1),(1,1),(0,0))]] := by
  simp only [diagramPaths, diagram_counts.2.2, square_array]
  constructor <;> decide +kernel

/-- A failed terminal condition has no path, whereas the empty array has one. -/
theorem zero_vs_one :
    (allPaths 1 0 [(1,0),(0,1)]).map pathLabels = [] ∧
    (allPaths 0 0 []).map pathLabels = [[]] := by
  decide +kernel

/-- The one-step factor as a function of the displayed coordinates and statistics. -/
def markedFactor {K : Type*} [Field K] (q t : K)
    (u : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : K :=
  (q - 1) * q ^ u.2.2.1 * t ^ (u.2.2.2 * u.2.1.1) / (1 - q ^ u.2.1.2 * t ^ u.2.1.1)

/-- The sum in the path expansion for a fixed top word. -/
def response {K : Type*} [Field K] (q t : K) (D : YoungDiagram) (γ : ℕ → ℕ) : K :=
  ((diagramPaths D γ).map (pathWeight (stepWeight q t))).sum

theorem response_marked {K : Type*} [Field K] (q t : K) (D : YoungDiagram) (γ : ℕ → ℕ) :
    response q t D γ =
      (((diagramPaths D γ).map (List.map marked)).map
        (fun us => (us.map (markedFactor q t)).prod)).sum := by
  simp only [response, List.map_map, Function.comp_def]
  rfl

theorem four_four_values {K : Type*} [Field K] (q t : K) :
    response q t two (pair 1 1) = 1 ∧
    response q t two (pair 0 2) = (q - 1) / (1 - q * t) ∧
    response q t two (pair 2 0) = (q - 1) * t / (1 - q * t) := by
  simp [response_marked, four_four_paths.1, four_four_paths.2.1, four_four_paths.2.2,
    markedFactor]

theorem five_three_values {K : Type*} [Field K] (q t : K) :
    response q t twoOne (pair 3 0) =
      (q - 1) * t / (1 - t) + (q - 1) * t / (1 - t) * ((q - 1) * t ^ 2 / (1 - q * t ^ 2)) ∧
    response q t twoOne (pair 0 3) = (q - 1) / (1 - q * t ^ 2) := by
  simp [response_marked, five_three_paths.1, five_three_paths.2, markedFactor]

theorem five_four_values {K : Type*} [Field K] (q t : K) :
    response q t square (pair 3 1) = (q - 1) * t / (1 - q * t) ∧
    response q t square (pair 1 3) = (q - 1) / (1 - q * t) := by
  simp [response_marked, five_four_paths.1, five_four_paths.2, markedFactor]

/-- Multiply the two size-two responses by their common integral factor. -/
theorem four_four_expansion {K : Type*} [Field K] (q t : K) (h : 1 - q * t ≠ 0) :
    (1 - t) * (1 - q * t) * response q t two (pair 1 1) = (1 - t) * (1 - q * t) ∧
    (1 - t) * (1 - q * t) *
      (response q t two (pair 0 2) + response q t two (pair 2 0)) = (q - 1) * (1 - t ^ 2) := by
  rw [(four_four_values q t).1, (four_four_values q t).2.1, (four_four_values q t).2.2]
  refine ⟨mul_one _, ?_⟩
  rw [← add_div, mul_assoc, mul_div_cancel₀ _ h]
  ring

theorem five_three_expansion {K : Type*} [Field K] (q t : K) (h : 1 - t ≠ 0)
    (h' : 1 - q * t ^ 2 ≠ 0) :
    (1 - q * t ^ 2) * (1 - t) ^ 2 *
      (response q t twoOne (pair 3 0) + response q t twoOne (pair 0 3)) =
        (q - 1) * t * (1 - q * t ^ 2) * (1 - t) +
        (q - 1) * t * ((q - 1) * t ^ 2) * (1 - t) +
        (q - 1) * (1 - t) ^ 2 := by
  rw [(five_three_values q t).1, (five_three_values q t).2]
  field_simp

theorem five_four_expansion {K : Type*} [Field K] (q t : K) (h : 1 - q * t ≠ 0) :
    (1 - q * t ^ 2) * (1 - t ^ 2) * (1 - q * t) * (1 - t) *
      (response q t square (pair 3 1) + response q t square (pair 1 3)) =
        (q - 1) * (t + 1) * (1 - q * t ^ 2) * (1 - t ^ 2) * (1 - t) := by
  rw [(five_four_values q t).1, (five_four_values q t).2]
  field_simp

/-- The polynomial simplifications remain valid even at singular evaluations. -/
theorem five_three_polynomial {R : Type*} [CommRing R] (q t : R) :
    (q - 1) * t * (1 - q * t ^ 2) * (1 - t) +
      (q - 1) * t * ((q - 1) * t ^ 2) * (1 - t) +
      (q - 1) * (1 - t) ^ 2 = (q - 1) * (1 - t) * (1 - t ^ 3) := by
  ring

theorem five_four_polynomial {R : Type*} [CommRing R] (q t : R) :
    (q - 1) * (t + 1) * (1 - q * t ^ 2) * (1 - t ^ 2) * (1 - t) =
      (q - 1) * (1 - q * t ^ 2) * (1 - t ^ 2) ^ 2 := by
  ring

/-- The actual cells of the diagram of the partition (2). -/
theorem two_cells :
    two.cells = {(0,0), (0,1)} ∧
    two.rowLen 0 = 2 ∧ two.colLen 0 = 1 ∧ two.colLen 1 = 1 := by
  simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem twoOne_cells :
    twoOne.cells = {(0,0), (0,1), (1,0)} ∧
    twoOne.rowLen 0 = 2 ∧ twoOne.rowLen 1 = 1 ∧
    twoOne.colLen 0 = 2 ∧ twoOne.colLen 1 = 1 := by
  simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem square_cells :
    square.cells = {(0,0), (0,1), (1,0), (1,1)} ∧
    square.rowLen 0 = 2 ∧ square.rowLen 1 = 2 ∧
    square.colLen 0 = 2 ∧ square.colLen 1 = 2 := by
  simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem path_counts :
    (diagramPaths two (pair 1 1)).length = 1 ∧
    (diagramPaths two (pair 0 2)).length = 1 ∧ (diagramPaths two (pair 2 0)).length = 1 ∧
    (diagramPaths twoOne (pair 3 0)).length = 2 ∧ (diagramPaths twoOne (pair 0 3)).length = 1 ∧
    (diagramPaths square (pair 3 1)).length = 1 ∧ (diagramPaths square (pair 1 3)).length = 1 := by
  simp only [diagramPaths, diagram_counts.1, diagram_counts.2.1, diagram_counts.2.2, two_array,
    twoOne_array, square_array]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The reduced equations of Example 3.3 give the same two path responses. -/
theorem three_three_values {K : Type*} [Field K] (q t a b : K) (h : 1 - q * t ≠ 0)
    (hneighbour : a = q * b + (q - 1) * 1) (hrotate : b = t * a) :
    a = response q t two (pair 0 2) ∧ b = response q t two (pair 2 0) := by
  have ha : (1 - q * t) * a = q - 1 := by
    calc
      _ = a - q * b := by rw [hrotate]; ring
      _ = q - 1 := by rw [hneighbour]; ring
  have heq : a = (q - 1) / (1 - q * t) := (eq_div_iff h).mpr ((mul_comm _ _).trans ha)
  rw [(four_four_values q t).2.1, (four_four_values q t).2.2, hrotate, heq]
  exact ⟨rfl, by ring⟩

end PathExamples

end LeanSF.HKOYEPositivity

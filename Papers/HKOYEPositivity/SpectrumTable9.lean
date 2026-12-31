module

public import Papers.HKOYEPositivity.SpectrumDegree9A
public import Papers.HKOYEPositivity.SpectrumDegree9B
public import Papers.HKOYEPositivity.SpectrumDegree9C
public import Papers.HKOYEPositivity.SpectrumDegree9D

/-! # Completeness in degree 9
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table9 (μ : Shape) : List Code :=
  (([
   ([1, 1, 1, 1, 1, 1, 1, 1, 1], data9_0),
   ([2, 1, 1, 1, 1, 1, 1, 1], data9_1),
   ([2, 2, 1, 1, 1, 1, 1], data9_2),
   ([2, 2, 2, 1, 1, 1], data9_3),
   ([2, 2, 2, 2, 1], data9_4),
   ([3, 1, 1, 1, 1, 1, 1], data9_5),
   ([3, 2, 1, 1, 1, 1], data9_6),
   ([3, 2, 2, 1, 1], data9_7),
   ([3, 2, 2, 2], data9_8),
   ([3, 3, 1, 1, 1], data9_9),
   ([3, 3, 2, 1], data9_10),
   ([3, 3, 3], data9_11),
   ([4, 1, 1, 1, 1, 1], data9_12),
   ([4, 2, 1, 1, 1], data9_13),
   ([4, 2, 2, 1], data9_14),
   ([4, 3, 1, 1], data9_15),
   ([4, 3, 2], data9_16),
   ([4, 4, 1], data9_17),
   ([5, 1, 1, 1, 1], data9_18),
   ([5, 2, 1, 1], data9_19),
   ([5, 2, 2], data9_20),
   ([5, 3, 1], data9_21),
   ([5, 4], data9_22),
   ([6, 1, 1, 1], data9_23),
   ([6, 2, 1], data9_24),
   ([6, 3], data9_25),
   ([7, 1, 1], data9_26),
   ([7, 2], data9_27),
   ([8, 1], data9_28),
   ([9], data9_29)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete9 : Complete 9 table9 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1], [2, 2, 2, 2, 1], [3, 1, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1, 1], [3, 2, 2, 1, 1], [3, 2, 2, 2], [3, 3, 1, 1, 1], [3, 3, 2, 1], [3, 3, 3], [4, 1, 1, 1, 1, 1], [4, 2, 1, 1, 1], [4, 2, 2, 1], [4, 3, 1, 1], [4, 3, 2], [4, 4, 1], [5, 1, 1, 1, 1], [5, 2, 1, 1], [5, 2, 2], [5, 3, 1], [5, 4], [6, 1, 1, 1], [6, 2, 1], [6, 3], [7, 1, 1], [7, 2], [8, 1], [9]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact accepted9_0
  · exact accepted9_1
  · exact accepted9_2
  · exact accepted9_3
  · exact accepted9_4
  · exact accepted9_5
  · exact accepted9_6
  · exact accepted9_7
  · exact accepted9_8
  · exact accepted9_9
  · exact accepted9_10
  · exact accepted9_11
  · exact accepted9_12
  · exact accepted9_13
  · exact accepted9_14
  · exact accepted9_15
  · exact accepted9_16
  · exact accepted9_17
  · exact accepted9_18
  · exact accepted9_19
  · exact accepted9_20
  · exact accepted9_21
  · exact accepted9_22
  · exact accepted9_23
  · exact accepted9_24
  · exact accepted9_25
  · exact accepted9_26
  · exact accepted9_27
  · exact accepted9_28
  · exact accepted9_29

end LeanSF.HKOYEPositivity.Certificate.Spectrum

module

public import Papers.HKOYEPositivity.SpectrumDegree7A
public import Papers.HKOYEPositivity.SpectrumDegree7B

/-! # Completeness in degree 7
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table7 (μ : Shape) : List Code :=
  (([
   ([1, 1, 1, 1, 1, 1, 1], data7_0),
   ([2, 1, 1, 1, 1, 1], data7_1),
   ([2, 2, 1, 1, 1], data7_2),
   ([2, 2, 2, 1], data7_3),
   ([3, 1, 1, 1, 1], data7_4),
   ([3, 2, 1, 1], data7_5),
   ([3, 2, 2], data7_6),
   ([3, 3, 1], data7_7),
   ([4, 1, 1, 1], data7_8),
   ([4, 2, 1], data7_9),
   ([4, 3], data7_10),
   ([5, 1, 1], data7_11),
   ([5, 2], data7_12),
   ([6, 1], data7_13),
   ([7], data7_14)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete7 : Complete 7 table7 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1], [2, 2, 2, 1], [3, 1, 1, 1, 1], [3, 2, 1, 1], [3, 2, 2], [3, 3, 1], [4, 1, 1, 1], [4, 2, 1], [4, 3], [5, 1, 1], [5, 2], [6, 1], [7]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact accepted7_0
  · exact accepted7_1
  · exact accepted7_2
  · exact accepted7_3
  · exact accepted7_4
  · exact accepted7_5
  · exact accepted7_6
  · exact accepted7_7
  · exact accepted7_8
  · exact accepted7_9
  · exact accepted7_10
  · exact accepted7_11
  · exact accepted7_12
  · exact accepted7_13
  · exact accepted7_14

end LeanSF.HKOYEPositivity.Certificate.Spectrum

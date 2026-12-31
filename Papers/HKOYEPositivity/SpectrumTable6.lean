module

public import Papers.HKOYEPositivity.SpectrumDegree6A

/-! # Completeness in degree 6
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table6 (μ : Shape) : List Code :=
  (([
   ([1, 1, 1, 1, 1, 1], data6_0),
   ([2, 1, 1, 1, 1], data6_1),
   ([2, 2, 1, 1], data6_2),
   ([2, 2, 2], data6_3),
   ([3, 1, 1, 1], data6_4),
   ([3, 2, 1], data6_5),
   ([3, 3], data6_6),
   ([4, 1, 1], data6_7),
   ([4, 2], data6_8),
   ([5, 1], data6_9),
   ([6], data6_10)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete6 : Complete 6 table6 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1], [2, 2, 1, 1], [2, 2, 2], [3, 1, 1, 1], [3, 2, 1], [3, 3], [4, 1, 1], [4, 2], [5, 1], [6]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact accepted6_0
  · exact accepted6_1
  · exact accepted6_2
  · exact accepted6_3
  · exact accepted6_4
  · exact accepted6_5
  · exact accepted6_6
  · exact accepted6_7
  · exact accepted6_8
  · exact accepted6_9
  · exact accepted6_10

end LeanSF.HKOYEPositivity.Certificate.Spectrum

module

public import Papers.HKOYEPositivity.SpectrumDegree5A

/-! # Completeness in degree 5
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table5 (μ : Shape) : List Code :=
  (([
   ([1, 1, 1, 1, 1], data5_0),
   ([2, 1, 1, 1], data5_1),
   ([2, 2, 1], data5_2),
   ([3, 1, 1], data5_3),
   ([3, 2], data5_4),
   ([4, 1], data5_5),
   ([5], data5_6)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete5 : Complete 5 table5 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1, 1], [2, 1, 1, 1], [2, 2, 1], [3, 1, 1], [3, 2], [4, 1], [5]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact accepted5_0
  · exact accepted5_1
  · exact accepted5_2
  · exact accepted5_3
  · exact accepted5_4
  · exact accepted5_5
  · exact accepted5_6

end LeanSF.HKOYEPositivity.Certificate.Spectrum

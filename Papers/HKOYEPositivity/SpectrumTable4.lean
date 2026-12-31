module

public import Papers.HKOYEPositivity.SpectrumDegree4A

/-! # Completeness in degree 4
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table4 (μ : Shape) : List Code :=
  (([
   ([1, 1, 1, 1], data4_0),
   ([2, 1, 1], data4_1),
   ([2, 2], data4_2),
   ([3, 1], data4_3),
   ([4], data4_4)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete4 : Complete 4 table4 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1], [2, 1, 1], [2, 2], [3, 1], [4]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact accepted4_0
  · exact accepted4_1
  · exact accepted4_2
  · exact accepted4_3
  · exact accepted4_4

end LeanSF.HKOYEPositivity.Certificate.Spectrum

module

public import Papers.HKOYEPositivity.SpectrumDegree3A

/-! # Completeness in degree 3
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table3 (μ : Shape) : List Code :=
  (([
   ([1, 1, 1], data3_0),
   ([2, 1], data3_1),
   ([3], data3_2)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete3 : Complete 3 table3 := by
  intro μ hm
  change μ ∈ [[1, 1, 1], [2, 1], [3]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact accepted3_0
  · exact accepted3_1
  · exact accepted3_2

end LeanSF.HKOYEPositivity.Certificate.Spectrum

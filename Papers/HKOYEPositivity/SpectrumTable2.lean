module

public import Papers.HKOYEPositivity.SpectrumDegree2A

/-! # Completeness in degree 2
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table2 (μ : Shape) : List Code :=
  (([
   ([1, 1], data2_0),
   ([2], data2_1)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete2 : Complete 2 table2 := by
  intro μ hm
  change μ ∈ [[1, 1], [2]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact accepted2_0
  · exact accepted2_1

end LeanSF.HKOYEPositivity.Certificate.Spectrum

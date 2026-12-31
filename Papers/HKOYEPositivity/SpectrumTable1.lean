module

public import Papers.HKOYEPositivity.SpectrumDegree1A

/-! # Completeness in degree 1
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table1 (μ : Shape) : List Code :=
  (([
   ([1], data1_0)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete1 : Complete 1 table1 := by
  intro μ hm
  change μ ∈ [[1]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact accepted1_0

end LeanSF.HKOYEPositivity.Certificate.Spectrum

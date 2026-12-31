module

public import Papers.HKOYEPositivity.SpectrumDegree0A

/-! # Completeness in degree 0
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table0 (μ : Shape) : List Code :=
  (([
   ([], data0_0)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete0 : Complete 0 table0 := by
  intro μ hm
  change μ ∈ [[]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact accepted0_0

end LeanSF.HKOYEPositivity.Certificate.Spectrum

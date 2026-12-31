module

public import Papers.HKOYEPositivity.SpectrumChecks

/-! # Elementary rows in degree 0, group 1 of 1

The table uses the canonical partition order, with signed bytes stored
by increasing t-degree. The power identities are checked once per
conjugate pair. All five specializations are checked in both rows.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- The elementary row of shape [], ordered by partition content. -/
def data0_0 : List Code := [
    [129]]

/-- Power-product identities between shapes [] and []. -/
theorem power0_0 :
    exchanges 0 [] data0_0 data0_0 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for []. -/
theorem accepted0_0 :
    CheckedRow 0 [] data0_0 data0_0 := by
  refine ⟨?_, Or.inl power0_0, ?_⟩
  · decide +kernel
  · decide +kernel


end LeanSF.HKOYEPositivity.Certificate.Spectrum

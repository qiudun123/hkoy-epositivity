module

public import Papers.HKOYEPositivity.SpectrumChecks

/-! # Elementary rows in degree 1, group 1 of 1

The table uses the canonical partition order, with signed bytes stored
by increasing t-degree. The power identities are checked once per
conjugate pair. All five specializations are checked in both rows.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- The elementary row of shape [1], ordered by partition content. -/
def data1_0 : List Code := [
    [129, 127]]

/-- Power-product identities between shapes [1] and [1]. -/
theorem power1_0 :
    exchanges 1 [1] data1_0 data1_0 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for [1]. -/
theorem accepted1_0 :
    CheckedRow 1 [1] data1_0 data1_0 := by
  refine ⟨?_, Or.inl power1_0, ?_⟩
  · decide +kernel
  · decide +kernel


end LeanSF.HKOYEPositivity.Certificate.Spectrum

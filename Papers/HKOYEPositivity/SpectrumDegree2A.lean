module

public import Papers.HKOYEPositivity.SpectrumChecks

/-! # Elementary rows in degree 2, group 1 of 1

The table uses the canonical partition order, with signed bytes stored
by increasing t-degree. The power identities are checked once per
conjugate pair. All five specializations are checked in both rows.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- The elementary row of shape [1, 1], ordered by partition content. -/
def data2_0 : List Code := [
    [],
    [129, 127, 127, 129]]

/-- The elementary row of shape [2], ordered by partition content. -/
def data2_1 : List Code := [
    [32897, 32639, 33152],
    [33151, 32896, 32641]]

/-- Power-product identities between shapes [1, 1] and [2]. -/
theorem power2_0 :
    exchanges 2 [1, 1] data2_0 data2_1 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for [1, 1]. -/
theorem accepted2_0 :
    CheckedRow 2 [1, 1] data2_0 data2_1 := by
  refine ⟨?_, Or.inl power2_0, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Normalization, elementary support and all finite comparisons for [2]. -/
theorem accepted2_1 :
    CheckedRow 2 [2] data2_1 data2_0 := by
  refine ⟨?_, Or.inr power2_0, ?_⟩
  · decide +kernel
  · decide +kernel


end LeanSF.HKOYEPositivity.Certificate.Spectrum

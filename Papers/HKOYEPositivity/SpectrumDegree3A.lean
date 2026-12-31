module

public import Papers.HKOYEPositivity.SpectrumChecks

/-! # Elementary rows in degree 3, group 1 of 1

The table uses the canonical partition order, with signed bytes stored
by increasing t-degree. The power identities are checked once per
conjugate pair. All five specializations are checked in both rows.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- The elementary row of shape [1, 1, 1], ordered by partition content. -/
def data3_0 : List Code := [
    [],
    [],
    [129, 127, 127, 128, 129, 129, 127]]

/-- The elementary row of shape [2, 1], ordered by partition content. -/
def data3_1 : List Code := [
    [],
    [32897, 32894, 32641, 33408, 32640],
    [33151, 32641, 32896, 32641, 33151]]

/-- The elementary row of shape [3], ordered by partition content. -/
def data3_2 : List Code := [
    [2155905153, 2155839359, 2172748160, 2139127936],
    [2155970942, 2139127937, 2139127937, 2189393792],
    [2172616577, 2155905152, 2155905152, 2139193727]]

/-- Power-product identities between shapes [1, 1, 1] and [3]. -/
theorem power3_0 :
    exchanges 3 [1, 1, 1] data3_0 data3_2 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for [1, 1, 1]. -/
theorem accepted3_0 :
    CheckedRow 3 [1, 1, 1] data3_0 data3_2 := by
  refine ⟨?_, Or.inl power3_0, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Normalization, elementary support and all finite comparisons for [3]. -/
theorem accepted3_2 :
    CheckedRow 3 [3] data3_2 data3_0 := by
  refine ⟨?_, Or.inr power3_0, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Power-product identities between shapes [2, 1] and [2, 1]. -/
theorem power3_1 :
    exchanges 3 [2, 1] data3_1 data3_1 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for [2, 1]. -/
theorem accepted3_1 :
    CheckedRow 3 [2, 1] data3_1 data3_1 := by
  refine ⟨?_, Or.inl power3_1, ?_⟩
  · decide +kernel
  · decide +kernel


end LeanSF.HKOYEPositivity.Certificate.Spectrum

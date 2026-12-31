module

public import Papers.HKOYEPositivity.SpectrumChecks

/-! # Elementary rows in degree 4, group 1 of 1

The table uses the canonical partition order, with signed bytes stored
by increasing t-degree. The power identities are checked once per
conjugate pair. All five specializations are checked in both rows.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- The elementary row of shape [1, 1, 1, 1], ordered by partition content. -/
def data4_0 : List Code := [
    [],
    [],
    [],
    [],
    [129, 127, 127, 128, 128, 130, 128, 128, 127, 127, 129]]

/-- The elementary row of shape [2, 1, 1], ordered by partition content. -/
def data4_1 : List Code := [
    [],
    [],
    [],
    [32897, 32894, 32896, 32642, 33407, 32896, 32384, 33152],
    [33151, 32641, 32641, 33151, 32641, 33151, 33151, 32641]]

/-- The elementary row of shape [2, 2], ordered by partition content. -/
def data4_2 : List Code := [
    [],
    [],
    [8421505, 8421247, 8421503, 8487553, 8355968, 8355712, 8487040],
    [8421759, 8421504, 8355714, 8421504, 8552319, 8421504, 8356224],
    [8486784, 8355969, 8421759, 8421504, 8356224, 8487039, 8421249]]

/-- The elementary row of shape [3, 1], ordered by partition content. -/
def data4_3 : List Code := [
    [],
    [2155905153, 2155904894, 2155840129, 2172813184, 2122285184, 2172682368],
    [2155905407, 2155904897, 2139193217, 2172617087, 2172616832, 2139193472],
    [2155970687, 2155774082, 2155970687, 2139128192, 2189459072, 2139128192],
    [2172616577, 2139193727, 2155905152, 2155905152, 2139193727, 2172616577]]

/-- The elementary row of shape [4], ordered by partition content. -/
def data4_4 : List Code := [
    [36170086419038337, 36170086402195327, 36171190259253632, 35887507618955392, 36451561395748992],
    [36170086435881341, 36168978317476226, 36450466145599361, 36734135883956096, 35326765312278656],
    [36170090697228161, 36170086419038336, 35889706692477311, 36170086419038336, 36450461867409536],
    [36171185930534786, 35888615737360511, 36170086419038336, 35888615737360511, 36731928270897536],
    [36450457589219711, 36170086419038336, 36170086419038336, 36170086419038336, 35889715248856961]]

/-- Power-product identities between shapes [1, 1, 1, 1] and [4]. -/
theorem power4_0 :
    exchanges 4 [1, 1, 1, 1] data4_0 data4_4 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for [1, 1, 1, 1]. -/
theorem accepted4_0 :
    CheckedRow 4 [1, 1, 1, 1] data4_0 data4_4 := by
  refine ⟨?_, Or.inl power4_0, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Normalization, elementary support and all finite comparisons for [4]. -/
theorem accepted4_4 :
    CheckedRow 4 [4] data4_4 data4_0 := by
  refine ⟨?_, Or.inr power4_0, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Power-product identities between shapes [2, 1, 1] and [3, 1]. -/
theorem power4_1 :
    exchanges 4 [2, 1, 1] data4_1 data4_3 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for [2, 1, 1]. -/
theorem accepted4_1 :
    CheckedRow 4 [2, 1, 1] data4_1 data4_3 := by
  refine ⟨?_, Or.inl power4_1, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Normalization, elementary support and all finite comparisons for [3, 1]. -/
theorem accepted4_3 :
    CheckedRow 4 [3, 1] data4_3 data4_1 := by
  refine ⟨?_, Or.inr power4_1, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Power-product identities between shapes [2, 2] and [2, 2]. -/
theorem power4_2 :
    exchanges 4 [2, 2] data4_2 data4_2 = true := by
  decide +kernel

/-- Normalization, elementary support and all finite comparisons for [2, 2]. -/
theorem accepted4_2 :
    CheckedRow 4 [2, 2] data4_2 data4_2 := by
  refine ⟨?_, Or.inl power4_2, ?_⟩
  · decide +kernel
  · decide +kernel


end LeanSF.HKOYEPositivity.Certificate.Spectrum

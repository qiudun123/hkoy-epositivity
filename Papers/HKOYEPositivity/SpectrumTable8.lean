module

public import Papers.HKOYEPositivity.SpectrumDegree8A
public import Papers.HKOYEPositivity.SpectrumDegree8B
public import Papers.HKOYEPositivity.SpectrumDegree8C

/-! # Completeness in degree 8
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table8 (μ : Shape) : List Code :=
  (([
   ([1, 1, 1, 1, 1, 1, 1, 1], data8_0),
   ([2, 1, 1, 1, 1, 1, 1], data8_1),
   ([2, 2, 1, 1, 1, 1], data8_2),
   ([2, 2, 2, 1, 1], data8_3),
   ([2, 2, 2, 2], data8_4),
   ([3, 1, 1, 1, 1, 1], data8_5),
   ([3, 2, 1, 1, 1], data8_6),
   ([3, 2, 2, 1], data8_7),
   ([3, 3, 1, 1], data8_8),
   ([3, 3, 2], data8_9),
   ([4, 1, 1, 1, 1], data8_10),
   ([4, 2, 1, 1], data8_11),
   ([4, 2, 2], data8_12),
   ([4, 3, 1], data8_13),
   ([4, 4], data8_14),
   ([5, 1, 1, 1], data8_15),
   ([5, 2, 1], data8_16),
   ([5, 3], data8_17),
   ([6, 1, 1], data8_18),
   ([6, 2], data8_19),
   ([7, 1], data8_20),
   ([8], data8_21)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete8 : Complete 8 table8 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1], [2, 2, 2, 2], [3, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1], [3, 2, 2, 1], [3, 3, 1, 1], [3, 3, 2], [4, 1, 1, 1, 1], [4, 2, 1, 1], [4, 2, 2], [4, 3, 1], [4, 4], [5, 1, 1, 1], [5, 2, 1], [5, 3], [6, 1, 1], [6, 2], [7, 1], [8]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact accepted8_0
  · exact accepted8_1
  · exact accepted8_2
  · exact accepted8_3
  · exact accepted8_4
  · exact accepted8_5
  · exact accepted8_6
  · exact accepted8_7
  · exact accepted8_8
  · exact accepted8_9
  · exact accepted8_10
  · exact accepted8_11
  · exact accepted8_12
  · exact accepted8_13
  · exact accepted8_14
  · exact accepted8_15
  · exact accepted8_16
  · exact accepted8_17
  · exact accepted8_18
  · exact accepted8_19
  · exact accepted8_20
  · exact accepted8_21

end LeanSF.HKOYEPositivity.Certificate.Spectrum

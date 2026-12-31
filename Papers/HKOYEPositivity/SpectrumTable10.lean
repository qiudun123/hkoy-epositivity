module

public import Papers.HKOYEPositivity.SpectrumDegree10A
public import Papers.HKOYEPositivity.SpectrumDegree10B
public import Papers.HKOYEPositivity.SpectrumDegree10C
public import Papers.HKOYEPositivity.SpectrumDegree10D
public import Papers.HKOYEPositivity.SpectrumDegree10E

/-! # Completeness in degree 10
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table10 (μ : Shape) : List Code :=
  (([
   ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1], data10_0),
   ([2, 1, 1, 1, 1, 1, 1, 1, 1], data10_1),
   ([2, 2, 1, 1, 1, 1, 1, 1], data10_2),
   ([2, 2, 2, 1, 1, 1, 1], data10_3),
   ([2, 2, 2, 2, 1, 1], data10_4),
   ([2, 2, 2, 2, 2], data10_5),
   ([3, 1, 1, 1, 1, 1, 1, 1], data10_6),
   ([3, 2, 1, 1, 1, 1, 1], data10_7),
   ([3, 2, 2, 1, 1, 1], data10_8),
   ([3, 2, 2, 2, 1], data10_9),
   ([3, 3, 1, 1, 1, 1], data10_10),
   ([3, 3, 2, 1, 1], data10_11),
   ([3, 3, 2, 2], data10_12),
   ([3, 3, 3, 1], data10_13),
   ([4, 1, 1, 1, 1, 1, 1], data10_14),
   ([4, 2, 1, 1, 1, 1], data10_15),
   ([4, 2, 2, 1, 1], data10_16),
   ([4, 2, 2, 2], data10_17),
   ([4, 3, 1, 1, 1], data10_18),
   ([4, 3, 2, 1], data10_19),
   ([4, 3, 3], data10_20),
   ([4, 4, 1, 1], data10_21),
   ([4, 4, 2], data10_22),
   ([5, 1, 1, 1, 1, 1], data10_23),
   ([5, 2, 1, 1, 1], data10_24),
   ([5, 2, 2, 1], data10_25),
   ([5, 3, 1, 1], data10_26),
   ([5, 3, 2], data10_27),
   ([5, 4, 1], data10_28),
   ([5, 5], data10_29),
   ([6, 1, 1, 1, 1], data10_30),
   ([6, 2, 1, 1], data10_31),
   ([6, 2, 2], data10_32),
   ([6, 3, 1], data10_33),
   ([6, 4], data10_34),
   ([7, 1, 1, 1], data10_35),
   ([7, 2, 1], data10_36),
   ([7, 3], data10_37),
   ([8, 1, 1], data10_38),
   ([8, 2], data10_39),
   ([9, 1], data10_40),
   ([10], data10_41)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete10 : Complete 10 table10 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1, 1], [2, 2, 2, 2, 1, 1], [2, 2, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1, 1, 1], [3, 2, 2, 1, 1, 1], [3, 2, 2, 2, 1], [3, 3, 1, 1, 1, 1], [3, 3, 2, 1, 1], [3, 3, 2, 2], [3, 3, 3, 1], [4, 1, 1, 1, 1, 1, 1], [4, 2, 1, 1, 1, 1], [4, 2, 2, 1, 1], [4, 2, 2, 2], [4, 3, 1, 1, 1], [4, 3, 2, 1], [4, 3, 3], [4, 4, 1, 1], [4, 4, 2], [5, 1, 1, 1, 1, 1], [5, 2, 1, 1, 1], [5, 2, 2, 1], [5, 3, 1, 1], [5, 3, 2], [5, 4, 1], [5, 5], [6, 1, 1, 1, 1], [6, 2, 1, 1], [6, 2, 2], [6, 3, 1], [6, 4], [7, 1, 1, 1], [7, 2, 1], [7, 3], [8, 1, 1], [8, 2], [9, 1], [10]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact accepted10_0
  · exact accepted10_1
  · exact accepted10_2
  · exact accepted10_3
  · exact accepted10_4
  · exact accepted10_5
  · exact accepted10_6
  · exact accepted10_7
  · exact accepted10_8
  · exact accepted10_9
  · exact accepted10_10
  · exact accepted10_11
  · exact accepted10_12
  · exact accepted10_13
  · exact accepted10_14
  · exact accepted10_15
  · exact accepted10_16
  · exact accepted10_17
  · exact accepted10_18
  · exact accepted10_19
  · exact accepted10_20
  · exact accepted10_21
  · exact accepted10_22
  · exact accepted10_23
  · exact accepted10_24
  · exact accepted10_25
  · exact accepted10_26
  · exact accepted10_27
  · exact accepted10_28
  · exact accepted10_29
  · exact accepted10_30
  · exact accepted10_31
  · exact accepted10_32
  · exact accepted10_33
  · exact accepted10_34
  · exact accepted10_35
  · exact accepted10_36
  · exact accepted10_37
  · exact accepted10_38
  · exact accepted10_39
  · exact accepted10_40
  · exact accepted10_41

end LeanSF.HKOYEPositivity.Certificate.Spectrum

module

public import Papers.HKOYEPositivity.SpectrumDegree11A
public import Papers.HKOYEPositivity.SpectrumDegree11B
public import Papers.HKOYEPositivity.SpectrumDegree11C
public import Papers.HKOYEPositivity.SpectrumDegree11D
public import Papers.HKOYEPositivity.SpectrumDegree11E
public import Papers.HKOYEPositivity.SpectrumDegree11F

/-! # Completeness in degree 11
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum

/-- Elementary codes indexed by the shape of the integral form. -/
def table11 (μ : Shape) : List Code :=
  (([
   ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], data11_0),
   ([2, 1, 1, 1, 1, 1, 1, 1, 1, 1], data11_1),
   ([2, 2, 1, 1, 1, 1, 1, 1, 1], data11_2),
   ([2, 2, 2, 1, 1, 1, 1, 1], data11_3),
   ([2, 2, 2, 2, 1, 1, 1], data11_4),
   ([2, 2, 2, 2, 2, 1], data11_5),
   ([3, 1, 1, 1, 1, 1, 1, 1, 1], data11_6),
   ([3, 2, 1, 1, 1, 1, 1, 1], data11_7),
   ([3, 2, 2, 1, 1, 1, 1], data11_8),
   ([3, 2, 2, 2, 1, 1], data11_9),
   ([3, 2, 2, 2, 2], data11_10),
   ([3, 3, 1, 1, 1, 1, 1], data11_11),
   ([3, 3, 2, 1, 1, 1], data11_12),
   ([3, 3, 2, 2, 1], data11_13),
   ([3, 3, 3, 1, 1], data11_14),
   ([3, 3, 3, 2], data11_15),
   ([4, 1, 1, 1, 1, 1, 1, 1], data11_16),
   ([4, 2, 1, 1, 1, 1, 1], data11_17),
   ([4, 2, 2, 1, 1, 1], data11_18),
   ([4, 2, 2, 2, 1], data11_19),
   ([4, 3, 1, 1, 1, 1], data11_20),
   ([4, 3, 2, 1, 1], data11_21),
   ([4, 3, 2, 2], data11_22),
   ([4, 3, 3, 1], data11_23),
   ([4, 4, 1, 1, 1], data11_24),
   ([4, 4, 2, 1], data11_25),
   ([4, 4, 3], data11_26),
   ([5, 1, 1, 1, 1, 1, 1], data11_27),
   ([5, 2, 1, 1, 1, 1], data11_28),
   ([5, 2, 2, 1, 1], data11_29),
   ([5, 2, 2, 2], data11_30),
   ([5, 3, 1, 1, 1], data11_31),
   ([5, 3, 2, 1], data11_32),
   ([5, 3, 3], data11_33),
   ([5, 4, 1, 1], data11_34),
   ([5, 4, 2], data11_35),
   ([5, 5, 1], data11_36),
   ([6, 1, 1, 1, 1, 1], data11_37),
   ([6, 2, 1, 1, 1], data11_38),
   ([6, 2, 2, 1], data11_39),
   ([6, 3, 1, 1], data11_40),
   ([6, 3, 2], data11_41),
   ([6, 4, 1], data11_42),
   ([6, 5], data11_43),
   ([7, 1, 1, 1, 1], data11_44),
   ([7, 2, 1, 1], data11_45),
   ([7, 2, 2], data11_46),
   ([7, 3, 1], data11_47),
   ([7, 4], data11_48),
   ([8, 1, 1, 1], data11_49),
   ([8, 2, 1], data11_50),
   ([8, 3], data11_51),
   ([9, 1, 1], data11_52),
   ([9, 2], data11_53),
   ([10, 1], data11_54),
   ([11], data11_55)] : List (Shape × List Code)).lookup μ).getD []

/-- Every partition is covered, including those with zero entries. -/
theorem complete11 : Complete 11 table11 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1, 1, 1], [2, 2, 2, 2, 1, 1, 1], [2, 2, 2, 2, 2, 1], [3, 1, 1, 1, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1, 1, 1, 1], [3, 2, 2, 1, 1, 1, 1], [3, 2, 2, 2, 1, 1], [3, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1], [3, 3, 2, 1, 1, 1], [3, 3, 2, 2, 1], [3, 3, 3, 1, 1], [3, 3, 3, 2], [4, 1, 1, 1, 1, 1, 1, 1], [4, 2, 1, 1, 1, 1, 1], [4, 2, 2, 1, 1, 1], [4, 2, 2, 2, 1], [4, 3, 1, 1, 1, 1], [4, 3, 2, 1, 1], [4, 3, 2, 2], [4, 3, 3, 1], [4, 4, 1, 1, 1], [4, 4, 2, 1], [4, 4, 3], [5, 1, 1, 1, 1, 1, 1], [5, 2, 1, 1, 1, 1], [5, 2, 2, 1, 1], [5, 2, 2, 2], [5, 3, 1, 1, 1], [5, 3, 2, 1], [5, 3, 3], [5, 4, 1, 1], [5, 4, 2], [5, 5, 1], [6, 1, 1, 1, 1, 1], [6, 2, 1, 1, 1], [6, 2, 2, 1], [6, 3, 1, 1], [6, 3, 2], [6, 4, 1], [6, 5], [7, 1, 1, 1, 1], [7, 2, 1, 1], [7, 2, 2], [7, 3, 1], [7, 4], [8, 1, 1, 1], [8, 2, 1], [8, 3], [9, 1, 1], [9, 2], [10, 1], [11]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact accepted11_0
  · exact accepted11_1
  · exact accepted11_2
  · exact accepted11_3
  · exact accepted11_4
  · exact accepted11_5
  · exact accepted11_6
  · exact accepted11_7
  · exact accepted11_8
  · exact accepted11_9
  · exact accepted11_10
  · exact accepted11_11
  · exact accepted11_12
  · exact accepted11_13
  · exact accepted11_14
  · exact accepted11_15
  · exact accepted11_16
  · exact accepted11_17
  · exact accepted11_18
  · exact accepted11_19
  · exact accepted11_20
  · exact accepted11_21
  · exact accepted11_22
  · exact accepted11_23
  · exact accepted11_24
  · exact accepted11_25
  · exact accepted11_26
  · exact accepted11_27
  · exact accepted11_28
  · exact accepted11_29
  · exact accepted11_30
  · exact accepted11_31
  · exact accepted11_32
  · exact accepted11_33
  · exact accepted11_34
  · exact accepted11_35
  · exact accepted11_36
  · exact accepted11_37
  · exact accepted11_38
  · exact accepted11_39
  · exact accepted11_40
  · exact accepted11_41
  · exact accepted11_42
  · exact accepted11_43
  · exact accepted11_44
  · exact accepted11_45
  · exact accepted11_46
  · exact accepted11_47
  · exact accepted11_48
  · exact accepted11_49
  · exact accepted11_50
  · exact accepted11_51
  · exact accepted11_52
  · exact accepted11_53
  · exact accepted11_54
  · exact accepted11_55

end LeanSF.HKOYEPositivity.Certificate.Spectrum

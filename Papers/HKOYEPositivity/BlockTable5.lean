module

public import Papers.HKOYEPositivity.CertificateRows

/-! # Certified block table in degree 5 -/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- Partitions of 5, in increasing lexicographic order. -/
@[expose] def shapes5 : List Shape :=
  [[1, 1, 1, 1, 1], [2, 1, 1, 1], [2, 2, 1], [3, 1, 1], [3, 2], [4, 1], [5]]

/-- Degree 5, row [1, 1, 1, 1, 1], column [1, 1, 1, 1, 1]. -/
@[expose] def entry_5_0_0 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 15⟩, ⟨0, 4, 20⟩, ⟨0, 5, 22⟩, ⟨0, 6, 20⟩, ⟨0, 7, 15⟩, ⟨0, 8, 9⟩, ⟨0, 9, 4⟩, ⟨0, 10, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [1, 1, 1, 1, 1]. -/
@[expose] def row_5_0 : Row :=
  ⟨1, [([1, 1, 1, 1, 1], entry_5_0_0)]⟩

/-- Character column for cycle type [1, 1, 1, 1, 1]. -/
@[expose] def chi_5_0 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1], 1), ([2, 1, 1, 1], 4), ([2, 2, 1], 5), ([3, 1, 1], 6), ([3, 2], 5), ([4, 1], 4), ([5], 1)]

/-- Degree 5, row [2, 1, 1, 1], column [1, 1, 1, 1, 1]. -/
@[expose] def entry_5_1_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [2, 1, 1, 1], column [2, 1, 1, 1]. -/
@[expose] def entry_5_1_1 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 1, 1, 1]. -/
@[expose] def row_5_1 : Row :=
  ⟨1, [([1, 1, 1, 1, 1], entry_5_1_0), ([2, 1, 1, 1], entry_5_1_1)]⟩

/-- Character column for cycle type [2, 1, 1, 1]. -/
@[expose] def chi_5_1 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1], -1), ([2, 1, 1, 1], -2), ([2, 2, 1], -1), ([3, 2], 1), ([4, 1], 2), ([5], 1)]

/-- Degree 5, row [2, 2, 1], column [1, 1, 1, 1, 1]. -/
@[expose] def entry_5_2_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [2, 2, 1], column [2, 1, 1, 1]. -/
@[expose] def entry_5_2_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [2, 2, 1], column [2, 2, 1]. -/
@[expose] def entry_5_2_2 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 2, 1]. -/
@[expose] def row_5_2 : Row :=
  ⟨1, [([1, 1, 1, 1, 1], entry_5_2_0), ([2, 1, 1, 1], entry_5_2_1), ([2, 2, 1], entry_5_2_2)]⟩

/-- Character column for cycle type [2, 2, 1]. -/
@[expose] def chi_5_2 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1], 1), ([2, 2, 1], 1), ([3, 1, 1], -2), ([3, 2], 1), ([5], 1)]

/-- Degree 5, row [3, 1, 1], column [1, 1, 1, 1, 1]. -/
@[expose] def entry_5_3_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [3, 1, 1], column [2, 1, 1, 1]. -/
@[expose] def entry_5_3_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [3, 1, 1], column [2, 2, 1]. -/
@[expose] def entry_5_3_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [3, 1, 1], column [3, 1, 1]. -/
@[expose] def entry_5_3_3 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 1, 1]. -/
@[expose] def row_5_3 : Row :=
  ⟨1, [([1, 1, 1, 1, 1], entry_5_3_0), ([2, 1, 1, 1], entry_5_3_1), ([2, 2, 1], entry_5_3_2), ([3, 1, 1], entry_5_3_3)]⟩

/-- Character column for cycle type [3, 1, 1]. -/
@[expose] def chi_5_3 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1], 1), ([2, 1, 1, 1], 1), ([2, 2, 1], -1), ([3, 2], -1), ([4, 1], 1), ([5], 1)]

/-- Degree 5, row [3, 2], column [1, 1, 1, 1, 1]. -/
@[expose] def entry_5_4_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [3, 2], column [2, 1, 1, 1]. -/
@[expose] def entry_5_4_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [3, 2], column [2, 2, 1]. -/
@[expose] def entry_5_4_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [3, 2], column [3, 1, 1]. -/
@[expose] def entry_5_4_3 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [3, 2], column [3, 2]. -/
@[expose] def entry_5_4_4 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 2]. -/
@[expose] def row_5_4 : Row :=
  ⟨1, [([1, 1, 1, 1, 1], entry_5_4_0), ([2, 1, 1, 1], entry_5_4_1), ([2, 2, 1], entry_5_4_2), ([3, 1, 1], entry_5_4_3), ([3, 2], entry_5_4_4)]⟩

/-- Character column for cycle type [3, 2]. -/
@[expose] def chi_5_4 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1], -1), ([2, 1, 1, 1], 1), ([2, 2, 1], -1), ([3, 2], 1), ([4, 1], -1), ([5], 1)]

/-- Degree 5, row [4, 1], column [1, 1, 1, 1, 1]. -/
@[expose] def entry_5_5_0 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [4, 1], column [2, 1, 1, 1]. -/
@[expose] def entry_5_5_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [4, 1], column [2, 2, 1]. -/
@[expose] def entry_5_5_2 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [4, 1], column [3, 1, 1]. -/
@[expose] def entry_5_5_3 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [4, 1], column [3, 2]. -/
@[expose] def entry_5_5_4 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [4, 1], column [4, 1]. -/
@[expose] def entry_5_5_5 : Entry :=
  ⟨[mkBlock 0 3 2, mkBlock 0 1 0, mkBlock 1 5 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [4, 1]. -/
@[expose] def row_5_5 : Row :=
  ⟨1, [([1, 1, 1, 1, 1], entry_5_5_0), ([2, 1, 1, 1], entry_5_5_1), ([2, 2, 1], entry_5_5_2), ([3, 1, 1], entry_5_5_3), ([3, 2], entry_5_5_4), ([4, 1], entry_5_5_5)]⟩

/-- Character column for cycle type [4, 1]. -/
@[expose] def chi_5_5 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1], -1), ([2, 2, 1], 1), ([3, 2], -1), ([5], 1)]

/-- Degree 5, row [5], column [1, 1, 1, 1, 1]. -/
@[expose] def entry_5_6_0 : Entry :=
  ⟨[mkBlock 0 1 4], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [5], column [2, 1, 1, 1]. -/
@[expose] def entry_5_6_1 : Entry :=
  ⟨[mkBlock 0 2 4], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [5], column [2, 2, 1]. -/
@[expose] def entry_5_6_2 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [5], column [3, 1, 1]. -/
@[expose] def entry_5_6_3 : Entry :=
  ⟨[mkBlock 0 3 4], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [5], column [3, 2]. -/
@[expose] def entry_5_6_4 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [5], column [4, 1]. -/
@[expose] def entry_5_6_5 : Entry :=
  ⟨[mkBlock 0 4 4], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 5, row [5], column [5]. -/
@[expose] def entry_5_6_6 : Entry :=
  ⟨[mkBlock 0 5 4], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [5]. -/
@[expose] def row_5_6 : Row :=
  ⟨1, [([1, 1, 1, 1, 1], entry_5_6_0), ([2, 1, 1, 1], entry_5_6_1), ([2, 2, 1], entry_5_6_2), ([3, 1, 1], entry_5_6_3), ([3, 2], entry_5_6_4), ([4, 1], entry_5_6_5), ([5], entry_5_6_6)]⟩

/-- Character column for cycle type [5]. -/
@[expose] def chi_5_6 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1], 1), ([2, 1, 1, 1], -1), ([3, 1, 1], 1), ([4, 1], -1), ([5], 1)]

/-- Integer certificate data in degree 5. -/
@[expose] def table5 : Table :=
  ⟨shapes5, [([1, 1, 1, 1, 1], row_5_0), ([2, 1, 1, 1], row_5_1), ([2, 2, 1], row_5_2), ([3, 1, 1], row_5_3), ([3, 2], row_5_4), ([4, 1], row_5_5), ([5], row_5_6)], [([1, 1, 1, 1, 1], chi_5_0), ([2, 1, 1, 1], chi_5_1), ([2, 2, 1], chi_5_2), ([3, 1, 1], chi_5_3), ([3, 2], chi_5_4), ([4, 1], chi_5_5), ([5], chi_5_6)]⟩

/-- All finite checks in degree 5 for row [1, 1, 1, 1, 1]. -/
theorem rowChecked_5_0 : table5.checkRow 5 [1, 1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 5 for row [2, 1, 1, 1]. -/
theorem rowChecked_5_1 : table5.checkRow 5 [2, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 5 for row [2, 2, 1]. -/
theorem rowChecked_5_2 : table5.checkRow 5 [2, 2, 1] = true := by
  decide +kernel

/-- All finite checks in degree 5 for row [3, 1, 1]. -/
theorem rowChecked_5_3 : table5.checkRow 5 [3, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 5 for row [3, 2]. -/
theorem rowChecked_5_4 : table5.checkRow 5 [3, 2] = true := by
  decide +kernel

/-- All finite checks in degree 5 for row [4, 1]. -/
theorem rowChecked_5_5 : table5.checkRow 5 [4, 1] = true := by
  decide +kernel

/-- All finite checks in degree 5 for row [5]. -/
theorem rowChecked_5_6 : table5.checkRow 5 [5] = true := by
  decide +kernel

/-- The complete list of degree-5 rows satisfies the certificate checks. -/
theorem checked5 : table5.Checked 5 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1, 1], [2, 1, 1, 1], [2, 2, 1], [3, 1, 1], [3, 2], [4, 1], [5]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowChecked_5_0
  · exact rowChecked_5_1
  · exact rowChecked_5_2
  · exact rowChecked_5_3
  · exact rowChecked_5_4
  · exact rowChecked_5_5
  · exact rowChecked_5_6

end LeanSF.HKOYEPositivity.Certificate

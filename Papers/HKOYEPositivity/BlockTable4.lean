module

public import Papers.HKOYEPositivity.CertificateRows

/-! # Certified block table in degree 4 -/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- Partitions of 4, in increasing lexicographic order. -/
@[expose] def shapes4 : List Shape :=
  [[1, 1, 1, 1], [2, 1, 1], [2, 2], [3, 1], [4]]

/-- Degree 4, row [1, 1, 1, 1], column [1, 1, 1, 1]. -/
@[expose] def entry_4_0_0 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [1, 1, 1, 1]. -/
@[expose] def row_4_0 : Row :=
  ⟨1, [([1, 1, 1, 1], entry_4_0_0)]⟩

/-- Character column for cycle type [1, 1, 1, 1]. -/
@[expose] def chi_4_0 : List (Shape × ℤ) :=
  [([1, 1, 1, 1], 1), ([2, 1, 1], 3), ([2, 2], 2), ([3, 1], 3), ([4], 1)]

/-- Degree 4, row [2, 1, 1], column [1, 1, 1, 1]. -/
@[expose] def entry_4_1_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 4, row [2, 1, 1], column [2, 1, 1]. -/
@[expose] def entry_4_1_1 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 1, 1]. -/
@[expose] def row_4_1 : Row :=
  ⟨1, [([1, 1, 1, 1], entry_4_1_0), ([2, 1, 1], entry_4_1_1)]⟩

/-- Character column for cycle type [2, 1, 1]. -/
@[expose] def chi_4_1 : List (Shape × ℤ) :=
  [([1, 1, 1, 1], -1), ([2, 1, 1], -1), ([3, 1], 1), ([4], 1)]

/-- Degree 4, row [2, 2], column [1, 1, 1, 1]. -/
@[expose] def entry_4_2_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 4, row [2, 2], column [2, 1, 1]. -/
@[expose] def entry_4_2_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 4, row [2, 2], column [2, 2]. -/
@[expose] def entry_4_2_2 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 2]. -/
@[expose] def row_4_2 : Row :=
  ⟨1, [([1, 1, 1, 1], entry_4_2_0), ([2, 1, 1], entry_4_2_1), ([2, 2], entry_4_2_2)]⟩

/-- Character column for cycle type [2, 2]. -/
@[expose] def chi_4_2 : List (Shape × ℤ) :=
  [([1, 1, 1, 1], 1), ([2, 1, 1], -1), ([2, 2], 2), ([3, 1], -1), ([4], 1)]

/-- Degree 4, row [3, 1], column [1, 1, 1, 1]. -/
@[expose] def entry_4_3_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 4, row [3, 1], column [2, 1, 1]. -/
@[expose] def entry_4_3_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 4, row [3, 1], column [2, 2]. -/
@[expose] def entry_4_3_2 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 4, row [3, 1], column [3, 1]. -/
@[expose] def entry_4_3_3 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 1]. -/
@[expose] def row_4_3 : Row :=
  ⟨1, [([1, 1, 1, 1], entry_4_3_0), ([2, 1, 1], entry_4_3_1), ([2, 2], entry_4_3_2), ([3, 1], entry_4_3_3)]⟩

/-- Character column for cycle type [3, 1]. -/
@[expose] def chi_4_3 : List (Shape × ℤ) :=
  [([1, 1, 1, 1], 1), ([2, 2], -1), ([4], 1)]

/-- Degree 4, row [4], column [1, 1, 1, 1]. -/
@[expose] def entry_4_4_0 : Entry :=
  ⟨[mkBlock 0 1 3], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 4, row [4], column [2, 1, 1]. -/
@[expose] def entry_4_4_1 : Entry :=
  ⟨[mkBlock 0 2 3], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 4, row [4], column [2, 2]. -/
@[expose] def entry_4_4_2 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨3, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 4, row [4], column [3, 1]. -/
@[expose] def entry_4_4_3 : Entry :=
  ⟨[mkBlock 0 3 3], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 4, row [4], column [4]. -/
@[expose] def entry_4_4_4 : Entry :=
  ⟨[mkBlock 0 4 3], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [4]. -/
@[expose] def row_4_4 : Row :=
  ⟨1, [([1, 1, 1, 1], entry_4_4_0), ([2, 1, 1], entry_4_4_1), ([2, 2], entry_4_4_2), ([3, 1], entry_4_4_3), ([4], entry_4_4_4)]⟩

/-- Character column for cycle type [4]. -/
@[expose] def chi_4_4 : List (Shape × ℤ) :=
  [([1, 1, 1, 1], -1), ([2, 1, 1], 1), ([3, 1], -1), ([4], 1)]

/-- Integer certificate data in degree 4. -/
@[expose] def table4 : Table :=
  ⟨shapes4, [([1, 1, 1, 1], row_4_0), ([2, 1, 1], row_4_1), ([2, 2], row_4_2), ([3, 1], row_4_3), ([4], row_4_4)], [([1, 1, 1, 1], chi_4_0), ([2, 1, 1], chi_4_1), ([2, 2], chi_4_2), ([3, 1], chi_4_3), ([4], chi_4_4)]⟩

/-- All finite checks in degree 4 for row [1, 1, 1, 1]. -/
theorem rowChecked_4_0 : table4.checkRow 4 [1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 4 for row [2, 1, 1]. -/
theorem rowChecked_4_1 : table4.checkRow 4 [2, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 4 for row [2, 2]. -/
theorem rowChecked_4_2 : table4.checkRow 4 [2, 2] = true := by
  decide +kernel

/-- All finite checks in degree 4 for row [3, 1]. -/
theorem rowChecked_4_3 : table4.checkRow 4 [3, 1] = true := by
  decide +kernel

/-- All finite checks in degree 4 for row [4]. -/
theorem rowChecked_4_4 : table4.checkRow 4 [4] = true := by
  decide +kernel

/-- The complete list of degree-4 rows satisfies the certificate checks. -/
theorem checked4 : table4.Checked 4 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1], [2, 1, 1], [2, 2], [3, 1], [4]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact rowChecked_4_0
  · exact rowChecked_4_1
  · exact rowChecked_4_2
  · exact rowChecked_4_3
  · exact rowChecked_4_4

end LeanSF.HKOYEPositivity.Certificate

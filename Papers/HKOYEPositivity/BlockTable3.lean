module

public import Papers.HKOYEPositivity.CertificateRows

/-! # Certified block table in degree 3 -/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- Partitions of 3, in increasing lexicographic order. -/
@[expose] def shapes3 : List Shape :=
  [[1, 1, 1], [2, 1], [3]]

/-- Degree 3, row [1, 1, 1], column [1, 1, 1]. -/
@[expose] def entry_3_0_0 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [1, 1, 1]. -/
@[expose] def row_3_0 : Row :=
  ⟨1, [([1, 1, 1], entry_3_0_0)]⟩

/-- Character column for cycle type [1, 1, 1]. -/
@[expose] def chi_3_0 : List (Shape × ℤ) :=
  [([1, 1, 1], 1), ([2, 1], 2), ([3], 1)]

/-- Degree 3, row [2, 1], column [1, 1, 1]. -/
@[expose] def entry_3_1_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 3, row [2, 1], column [2, 1]. -/
@[expose] def entry_3_1_1 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 1]. -/
@[expose] def row_3_1 : Row :=
  ⟨1, [([1, 1, 1], entry_3_1_0), ([2, 1], entry_3_1_1)]⟩

/-- Character column for cycle type [2, 1]. -/
@[expose] def chi_3_1 : List (Shape × ℤ) :=
  [([1, 1, 1], -1), ([3], 1)]

/-- Degree 3, row [3], column [1, 1, 1]. -/
@[expose] def entry_3_2_0 : Entry :=
  ⟨[mkBlock 0 1 2], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 3, row [3], column [2, 1]. -/
@[expose] def entry_3_2_1 : Entry :=
  ⟨[mkBlock 0 2 2], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 3, row [3], column [3]. -/
@[expose] def entry_3_2_2 : Entry :=
  ⟨[mkBlock 0 3 2], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3]. -/
@[expose] def row_3_2 : Row :=
  ⟨1, [([1, 1, 1], entry_3_2_0), ([2, 1], entry_3_2_1), ([3], entry_3_2_2)]⟩

/-- Character column for cycle type [3]. -/
@[expose] def chi_3_2 : List (Shape × ℤ) :=
  [([1, 1, 1], 1), ([2, 1], -1), ([3], 1)]

/-- Integer certificate data in degree 3. -/
@[expose] def table3 : Table :=
  ⟨shapes3, [([1, 1, 1], row_3_0), ([2, 1], row_3_1), ([3], row_3_2)], [([1, 1, 1], chi_3_0), ([2, 1], chi_3_1), ([3], chi_3_2)]⟩

/-- All finite checks in degree 3 for row [1, 1, 1]. -/
theorem rowChecked_3_0 : table3.checkRow 3 [1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 3 for row [2, 1]. -/
theorem rowChecked_3_1 : table3.checkRow 3 [2, 1] = true := by
  decide +kernel

/-- All finite checks in degree 3 for row [3]. -/
theorem rowChecked_3_2 : table3.checkRow 3 [3] = true := by
  decide +kernel

/-- The complete list of degree-3 rows satisfies the certificate checks. -/
theorem checked3 : table3.Checked 3 := by
  intro μ hm
  change μ ∈ [[1, 1, 1], [2, 1], [3]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact rowChecked_3_0
  · exact rowChecked_3_1
  · exact rowChecked_3_2

end LeanSF.HKOYEPositivity.Certificate

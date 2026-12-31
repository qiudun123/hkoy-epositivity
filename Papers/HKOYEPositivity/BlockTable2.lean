module

public import Papers.HKOYEPositivity.CertificateRows

/-! # Certified block table in degree 2 -/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- Partitions of 2, in increasing lexicographic order. -/
@[expose] def shapes2 : List Shape :=
  [[1, 1], [2]]

/-- Degree 2, row [1, 1], column [1, 1]. -/
@[expose] def entry_2_0_0 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [1, 1]. -/
@[expose] def row_2_0 : Row :=
  ⟨1, [([1, 1], entry_2_0_0)]⟩

/-- Character column for cycle type [1, 1]. -/
@[expose] def chi_2_0 : List (Shape × ℤ) :=
  [([1, 1], 1), ([2], 1)]

/-- Degree 2, row [2], column [1, 1]. -/
@[expose] def entry_2_1_0 : Entry :=
  ⟨[mkBlock 0 1 1], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 2, row [2], column [2]. -/
@[expose] def entry_2_1_1 : Entry :=
  ⟨[mkBlock 0 2 1], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2]. -/
@[expose] def row_2_1 : Row :=
  ⟨1, [([1, 1], entry_2_1_0), ([2], entry_2_1_1)]⟩

/-- Character column for cycle type [2]. -/
@[expose] def chi_2_1 : List (Shape × ℤ) :=
  [([1, 1], -1), ([2], 1)]

/-- Integer certificate data in degree 2. -/
@[expose] def table2 : Table :=
  ⟨shapes2, [([1, 1], row_2_0), ([2], row_2_1)], [([1, 1], chi_2_0), ([2], chi_2_1)]⟩

/-- All finite checks in degree 2 for row [1, 1]. -/
theorem rowChecked_2_0 : table2.checkRow 2 [1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 2 for row [2]. -/
theorem rowChecked_2_1 : table2.checkRow 2 [2] = true := by
  decide +kernel

/-- The complete list of degree-2 rows satisfies the certificate checks. -/
theorem checked2 : table2.Checked 2 := by
  intro μ hm
  change μ ∈ [[1, 1], [2]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact rowChecked_2_0
  · exact rowChecked_2_1

end LeanSF.HKOYEPositivity.Certificate

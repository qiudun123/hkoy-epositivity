module

public import Papers.HKOYEPositivity.CertificateRows

/-! # Certified block table in degree 1 -/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- Partitions of 1, in increasing lexicographic order. -/
@[expose] def shapes1 : List Shape :=
  [[1]]

/-- Degree 1, row [1], column [1]. -/
@[expose] def entry_1_0_0 : Entry :=
  ⟨[mkBlock 0 1 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [1]. -/
@[expose] def row_1_0 : Row :=
  ⟨1, [([1], entry_1_0_0)]⟩

/-- Character column for cycle type [1]. -/
@[expose] def chi_1_0 : List (Shape × ℤ) :=
  [([1], 1)]

/-- Integer certificate data in degree 1. -/
@[expose] def table1 : Table :=
  ⟨shapes1, [([1], row_1_0)], [([1], chi_1_0)]⟩

/-- All finite checks in degree 1 for row [1]. -/
theorem rowChecked_1_0 : table1.checkRow 1 [1] = true := by
  decide +kernel

/-- The complete list of degree-1 rows satisfies the certificate checks. -/
theorem checked1 : table1.Checked 1 := by
  intro μ hm
  change μ ∈ [[1]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  exact rowChecked_1_0

end LeanSF.HKOYEPositivity.Certificate

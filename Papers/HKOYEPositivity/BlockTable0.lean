module

public import Papers.HKOYEPositivity.CertificateRows

/-! # Certified block table in degree 0 -/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- Partitions of 0, in increasing lexicographic order. -/
@[expose] def shapes0 : List Shape :=
  [[]]

/-- Degree 0, row [], column []. -/
@[expose] def entry_0_0_0 : Entry :=
  ⟨[], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for []. -/
@[expose] def row_0_0 : Row :=
  ⟨1, [([], entry_0_0_0)]⟩

/-- Character column for cycle type []. -/
@[expose] def chi_0_0 : List (Shape × ℤ) :=
  [([], 1)]

/-- Integer certificate data in degree 0. -/
@[expose] def table0 : Table :=
  ⟨shapes0, [([], row_0_0)], [([], chi_0_0)]⟩

/-- All finite checks in degree 0 for row []. -/
theorem rowChecked_0_0 : table0.checkRow 0 [] = true := by
  decide +kernel

/-- The complete list of degree-0 rows satisfies the certificate checks. -/
theorem checked0 : table0.Checked 0 := by
  intro μ hm
  change μ ∈ [[]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  exact rowChecked_0_0

end LeanSF.HKOYEPositivity.Certificate

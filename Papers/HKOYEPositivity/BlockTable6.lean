module

public import Papers.HKOYEPositivity.CertificateRows

/-! # Certified block table in degree 6 -/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- Partitions of 6, in increasing lexicographic order. -/
@[expose] def shapes6 : List Shape :=
  [[1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1], [2, 2, 1, 1], [2, 2, 2], [3, 1, 1, 1], [3, 2, 1], [3, 3], [4, 1, 1], [4, 2], [5, 1], [6]]

/-- Degree 6, row [1, 1, 1, 1, 1, 1], column [1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_6_0_0 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 5⟩, ⟨0, 2, 14⟩, ⟨0, 3, 29⟩, ⟨0, 4, 49⟩, ⟨0, 5, 71⟩, ⟨0, 6, 90⟩, ⟨0, 7, 101⟩, ⟨0, 8, 101⟩, ⟨0, 9, 90⟩, ⟨0, 10, 71⟩, ⟨0, 11, 49⟩, ⟨0, 12, 29⟩, ⟨0, 13, 14⟩, ⟨0, 14, 5⟩, ⟨0, 15, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [1, 1, 1, 1, 1, 1]. -/
@[expose] def row_6_0 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1], entry_6_0_0)]⟩

/-- Character column for cycle type [1, 1, 1, 1, 1, 1]. -/
@[expose] def chi_6_0 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1], 5), ([2, 2, 1, 1], 9), ([2, 2, 2], 5), ([3, 1, 1, 1], 10), ([3, 2, 1], 16), ([3, 3], 5), ([4, 1, 1], 10), ([4, 2], 9), ([5, 1], 5), ([6], 1)]

/-- Degree 6, row [2, 1, 1, 1, 1], column [1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_6_1_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 15⟩, ⟨0, 4, 20⟩, ⟨0, 5, 22⟩, ⟨0, 6, 20⟩, ⟨0, 7, 15⟩, ⟨0, 8, 9⟩, ⟨0, 9, 4⟩, ⟨0, 10, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [2, 1, 1, 1, 1], column [2, 1, 1, 1, 1]. -/
@[expose] def entry_6_1_1 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 6 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 1, 1, 1, 1]. -/
@[expose] def row_6_1 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1], entry_6_1_0), ([2, 1, 1, 1, 1], entry_6_1_1)]⟩

/-- Character column for cycle type [2, 1, 1, 1, 1]. -/
@[expose] def chi_6_1 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1], -3), ([2, 2, 1, 1], -3), ([2, 2, 2], -1), ([3, 1, 1, 1], -2), ([3, 3], 1), ([4, 1, 1], 2), ([4, 2], 3), ([5, 1], 3), ([6], 1)]

/-- Degree 6, row [2, 2, 1, 1], column [1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_6_2_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [2, 2, 1, 1], column [2, 1, 1, 1, 1]. -/
@[expose] def entry_6_2_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 4⟩, ⟨0, 3, 3⟩, ⟨0, 4, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [2, 2, 1, 1], column [2, 2, 1, 1]. -/
@[expose] def entry_6_2_2 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 2, 1, 1]. -/
@[expose] def row_6_2 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1], entry_6_2_0), ([2, 1, 1, 1, 1], entry_6_2_1), ([2, 2, 1, 1], entry_6_2_2)]⟩

/-- Character column for cycle type [2, 2, 1, 1]. -/
@[expose] def chi_6_2 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1], 1), ([2, 2, 1, 1], 1), ([2, 2, 2], 1), ([3, 1, 1, 1], -2), ([3, 3], 1), ([4, 1, 1], -2), ([4, 2], 1), ([5, 1], 1), ([6], 1)]

/-- Degree 6, row [2, 2, 2], column [1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_6_3_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 2 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [2, 2, 2], column [2, 1, 1, 1, 1]. -/
@[expose] def entry_6_3_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [2, 2, 2], column [2, 2, 1, 1]. -/
@[expose] def entry_6_3_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [2, 2, 2], column [2, 2, 2]. -/
@[expose] def entry_6_3_3 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 2, 2]. -/
@[expose] def row_6_3 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1], entry_6_3_0), ([2, 1, 1, 1, 1], entry_6_3_1), ([2, 2, 1, 1], entry_6_3_2), ([2, 2, 2], entry_6_3_3)]⟩

/-- Character column for cycle type [2, 2, 2]. -/
@[expose] def chi_6_3 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1], 1), ([2, 2, 1, 1], -3), ([2, 2, 2], 3), ([3, 1, 1, 1], 2), ([3, 3], -3), ([4, 1, 1], -2), ([4, 2], 3), ([5, 1], -1), ([6], 1)]

/-- Degree 6, row [3, 1, 1, 1], column [1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_6_4_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 1, 1, 1], column [2, 1, 1, 1, 1]. -/
@[expose] def entry_6_4_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 1, 1, 1], column [2, 2, 1, 1]. -/
@[expose] def entry_6_4_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 2⟩, ⟨1, 4, 2⟩, ⟨1, 5, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 1, 1, 1], column [3, 1, 1, 1]. -/
@[expose] def entry_6_4_4 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 2⟩, ⟨1, 4, 2⟩, ⟨1, 5, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 1, 1, 1]. -/
@[expose] def row_6_4 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1], entry_6_4_0), ([2, 1, 1, 1, 1], entry_6_4_1), ([2, 2, 1, 1], entry_6_4_2), ([3, 1, 1, 1], entry_6_4_4)]⟩

/-- Character column for cycle type [3, 1, 1, 1]. -/
@[expose] def chi_6_4 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1], 2), ([2, 2, 2], -1), ([3, 1, 1, 1], 1), ([3, 2, 1], -2), ([3, 3], -1), ([4, 1, 1], 1), ([5, 1], 2), ([6], 1)]

/-- Degree 6, row [3, 2, 1], column [1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_6_5_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 2, 1], column [2, 1, 1, 1, 1]. -/
@[expose] def entry_6_5_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 2, 1], column [2, 2, 1, 1]. -/
@[expose] def entry_6_5_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 3⟩, ⟨1, 3, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 2, 1], column [2, 2, 2]. -/
@[expose] def entry_6_5_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 2, 1], column [3, 1, 1, 1]. -/
@[expose] def entry_6_5_4 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 2, 1], column [3, 2, 1]. -/
@[expose] def entry_6_5_5 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 2, 1]. -/
@[expose] def row_6_5 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1], entry_6_5_0), ([2, 1, 1, 1, 1], entry_6_5_1), ([2, 2, 1, 1], entry_6_5_2), ([2, 2, 2], entry_6_5_3), ([3, 1, 1, 1], entry_6_5_4), ([3, 2, 1], entry_6_5_5)]⟩

/-- Character column for cycle type [3, 2, 1]. -/
@[expose] def chi_6_5 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1], -1), ([2, 2, 2], -1), ([3, 1, 1, 1], 1), ([3, 3], 1), ([4, 1, 1], -1), ([6], 1)]

/-- Degree 6, row [3, 3], column [1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_6_6_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 1 1 0], [⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 3], column [2, 1, 1, 1, 1]. -/
@[expose] def entry_6_6_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 3], column [2, 2, 1, 1]. -/
@[expose] def entry_6_6_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 3], column [2, 2, 2]. -/
@[expose] def entry_6_6_3 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 3], column [3, 1, 1, 1]. -/
@[expose] def entry_6_6_4 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 3], column [3, 2, 1]. -/
@[expose] def entry_6_6_5 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 1⟩, ⟨2, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [3, 3], column [3, 3]. -/
@[expose] def entry_6_6_6 : Entry :=
  ⟨[mkBlock 0 3 2, mkBlock 0 2 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 3]. -/
@[expose] def row_6_6 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1], entry_6_6_0), ([2, 1, 1, 1, 1], entry_6_6_1), ([2, 2, 1, 1], entry_6_6_2), ([2, 2, 2], entry_6_6_3), ([3, 1, 1, 1], entry_6_6_4), ([3, 2, 1], entry_6_6_5), ([3, 3], entry_6_6_6)]⟩

/-- Character column for cycle type [3, 3]. -/
@[expose] def chi_6_6 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1], -1), ([2, 2, 2], 2), ([3, 1, 1, 1], 1), ([3, 2, 1], -2), ([3, 3], 2), ([4, 1, 1], 1), ([5, 1], -1), ([6], 1)]

/-- Degree 6, row [4, 1, 1], column [1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_6_7_0 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 1, 1], column [2, 1, 1, 1, 1]. -/
@[expose] def entry_6_7_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 1, 1], column [2, 2, 1, 1]. -/
@[expose] def entry_6_7_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 1, 1], column [2, 2, 2]. -/
@[expose] def entry_6_7_3 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 1, 1], column [3, 1, 1, 1]. -/
@[expose] def entry_6_7_4 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 1, 1], column [3, 2, 1]. -/
@[expose] def entry_6_7_5 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 1⟩, ⟨2, 2, 2⟩, ⟨2, 3, 1⟩, ⟨3, 2, 1⟩, ⟨3, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 1, 1], column [4, 1, 1]. -/
@[expose] def entry_6_7_7 : Entry :=
  ⟨[mkBlock 0 3 2, mkBlock 0 2 1, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [4, 1, 1]. -/
@[expose] def row_6_7 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1], entry_6_7_0), ([2, 1, 1, 1, 1], entry_6_7_1), ([2, 2, 1, 1], entry_6_7_2), ([2, 2, 2], entry_6_7_3), ([3, 1, 1, 1], entry_6_7_4), ([3, 2, 1], entry_6_7_5), ([4, 1, 1], entry_6_7_7)]⟩

/-- Character column for cycle type [4, 1, 1]. -/
@[expose] def chi_6_7 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1], -1), ([2, 2, 1, 1], 1), ([2, 2, 2], 1), ([3, 3], -1), ([4, 2], -1), ([5, 1], 1), ([6], 1)]

/-- Degree 6, row [4, 2], column [1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_6_8_0 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 2], column [2, 1, 1, 1, 1]. -/
@[expose] def entry_6_8_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 2], column [2, 2, 1, 1]. -/
@[expose] def entry_6_8_2 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 2]⟩, ⟨1, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨1, 2, 0, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨1, 2, 1, [mkBlock 0 2 0, mkBlock 0 0 1]⟩]⟩

/-- Degree 6, row [4, 2], column [2, 2, 2]. -/
@[expose] def entry_6_8_3 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 1]⟩, ⟨1, 1, 0, [mkBlock 1 5 0, mkBlock 1 2 0]⟩, ⟨1, 1, 1, [mkBlock 0 0 1]⟩, ⟨1, 2, 1, [mkBlock 0 1 1]⟩, ⟨1, 2, 2, [mkBlock 0 0 1]⟩]⟩

/-- Degree 6, row [4, 2], column [3, 1, 1, 1]. -/
@[expose] def entry_6_8_4 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 2], column [3, 2, 1]. -/
@[expose] def entry_6_8_5 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 2⟩, ⟨2, 0, 1⟩, ⟨2, 1, 4⟩, ⟨2, 2, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 2⟩, ⟨4, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 2], column [3, 3]. -/
@[expose] def entry_6_8_6 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 2], column [4, 1, 1]. -/
@[expose] def entry_6_8_7 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [4, 2], column [4, 2]. -/
@[expose] def entry_6_8_8 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 0 2 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [4, 2]. -/
@[expose] def row_6_8 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1], entry_6_8_0), ([2, 1, 1, 1, 1], entry_6_8_1), ([2, 2, 1, 1], entry_6_8_2), ([2, 2, 2], entry_6_8_3), ([3, 1, 1, 1], entry_6_8_4), ([3, 2, 1], entry_6_8_5), ([3, 3], entry_6_8_6), ([4, 1, 1], entry_6_8_7), ([4, 2], entry_6_8_8)]⟩

/-- Character column for cycle type [4, 2]. -/
@[expose] def chi_6_8 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1], -1), ([2, 2, 1, 1], 1), ([2, 2, 2], -1), ([3, 3], -1), ([4, 2], 1), ([5, 1], -1), ([6], 1)]

/-- Degree 6, row [5, 1], column [1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_6_9_0 : Entry :=
  ⟨[mkBlock 0 1 4, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [5, 1], column [2, 1, 1, 1, 1]. -/
@[expose] def entry_6_9_1 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [5, 1], column [2, 2, 1, 1]. -/
@[expose] def entry_6_9_2 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 1], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩, ⟨5, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [5, 1], column [2, 2, 2]. -/
@[expose] def entry_6_9_3 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩, ⟨5, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [5, 1], column [3, 1, 1, 1]. -/
@[expose] def entry_6_9_4 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 2 1], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩, ⟨5, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [5, 1], column [3, 2, 1]. -/
@[expose] def entry_6_9_5 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨4, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [5, 1], column [3, 3]. -/
@[expose] def entry_6_9_6 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 0, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨5, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [5, 1], column [4, 1, 1]. -/
@[expose] def entry_6_9_7 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [5, 1], column [4, 2]. -/
@[expose] def entry_6_9_8 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 3 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩, ⟨4, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [5, 1], column [5, 1]. -/
@[expose] def entry_6_9_9 : Entry :=
  ⟨[mkBlock 0 4 3, mkBlock 0 3 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨2, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [5, 1]. -/
@[expose] def row_6_9 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1], entry_6_9_0), ([2, 1, 1, 1, 1], entry_6_9_1), ([2, 2, 1, 1], entry_6_9_2), ([2, 2, 2], entry_6_9_3), ([3, 1, 1, 1], entry_6_9_4), ([3, 2, 1], entry_6_9_5), ([3, 3], entry_6_9_6), ([4, 1, 1], entry_6_9_7), ([4, 2], entry_6_9_8), ([5, 1], entry_6_9_9)]⟩

/-- Character column for cycle type [5, 1]. -/
@[expose] def chi_6_9 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1], 1), ([2, 2, 1, 1], -1), ([3, 2, 1], 1), ([4, 2], -1), ([6], 1)]

/-- Degree 6, row [6], column [1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_6_10_0 : Entry :=
  ⟨[mkBlock 0 1 5], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [6], column [2, 1, 1, 1, 1]. -/
@[expose] def entry_6_10_1 : Entry :=
  ⟨[mkBlock 0 2 5], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [6], column [2, 2, 1, 1]. -/
@[expose] def entry_6_10_2 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 2⟩, ⟨4, 0, 1⟩, ⟨5, 0, 2⟩, ⟨6, 0, 1⟩, ⟨7, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [6], column [2, 2, 2]. -/
@[expose] def entry_6_10_3 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 1], [⟨2, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩, ⟨6, 0, 1⟩, ⟨8, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [6], column [3, 1, 1, 1]. -/
@[expose] def entry_6_10_4 : Entry :=
  ⟨[mkBlock 0 3 5], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨4, 0, 2⟩, ⟨5, 0, 1⟩, ⟨6, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [6], column [3, 2, 1]. -/
@[expose] def entry_6_10_5 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨4, 0, 3⟩, ⟨5, 0, 3⟩, ⟨6, 0, 2⟩, ⟨7, 0, 2⟩, ⟨8, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [6], column [3, 3]. -/
@[expose] def entry_6_10_6 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 2 1], [⟨2, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩, ⟨6, 0, 1⟩, ⟨8, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [6], column [4, 1, 1]. -/
@[expose] def entry_6_10_7 : Entry :=
  ⟨[mkBlock 0 4 5], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨4, 0, 2⟩, ⟨5, 0, 1⟩, ⟨6, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [6], column [4, 2]. -/
@[expose] def entry_6_10_8 : Entry :=
  ⟨[mkBlock 0 4 4, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 2⟩, ⟨4, 0, 1⟩, ⟨5, 0, 2⟩, ⟨6, 0, 1⟩, ⟨7, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [6], column [5, 1]. -/
@[expose] def entry_6_10_9 : Entry :=
  ⟨[mkBlock 0 5 5], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 6, row [6], column [6]. -/
@[expose] def entry_6_10_10 : Entry :=
  ⟨[mkBlock 0 6 5], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [6]. -/
@[expose] def row_6_10 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1], entry_6_10_0), ([2, 1, 1, 1, 1], entry_6_10_1), ([2, 2, 1, 1], entry_6_10_2), ([2, 2, 2], entry_6_10_3), ([3, 1, 1, 1], entry_6_10_4), ([3, 2, 1], entry_6_10_5), ([3, 3], entry_6_10_6), ([4, 1, 1], entry_6_10_7), ([4, 2], entry_6_10_8), ([5, 1], entry_6_10_9), ([6], entry_6_10_10)]⟩

/-- Character column for cycle type [6]. -/
@[expose] def chi_6_10 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1], 1), ([3, 1, 1, 1], -1), ([4, 1, 1], 1), ([5, 1], -1), ([6], 1)]

/-- Integer certificate data in degree 6. -/
@[expose] def table6 : Table :=
  ⟨shapes6, [([1, 1, 1, 1, 1, 1], row_6_0), ([2, 1, 1, 1, 1], row_6_1), ([2, 2, 1, 1], row_6_2), ([2, 2, 2], row_6_3), ([3, 1, 1, 1], row_6_4), ([3, 2, 1], row_6_5), ([3, 3], row_6_6), ([4, 1, 1], row_6_7), ([4, 2], row_6_8), ([5, 1], row_6_9), ([6], row_6_10)], [([1, 1, 1, 1, 1, 1], chi_6_0), ([2, 1, 1, 1, 1], chi_6_1), ([2, 2, 1, 1], chi_6_2), ([2, 2, 2], chi_6_3), ([3, 1, 1, 1], chi_6_4), ([3, 2, 1], chi_6_5), ([3, 3], chi_6_6), ([4, 1, 1], chi_6_7), ([4, 2], chi_6_8), ([5, 1], chi_6_9), ([6], chi_6_10)]⟩

/-- All finite checks in degree 6 for row [1, 1, 1, 1, 1, 1]. -/
theorem rowChecked_6_0 : table6.checkRow 6 [1, 1, 1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 6 for row [2, 1, 1, 1, 1]. -/
theorem rowChecked_6_1 : table6.checkRow 6 [2, 1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 6 for row [2, 2, 1, 1]. -/
theorem rowChecked_6_2 : table6.checkRow 6 [2, 2, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 6 for row [2, 2, 2]. -/
theorem rowChecked_6_3 : table6.checkRow 6 [2, 2, 2] = true := by
  decide +kernel

/-- All finite checks in degree 6 for row [3, 1, 1, 1]. -/
theorem rowChecked_6_4 : table6.checkRow 6 [3, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 6 for row [3, 2, 1]. -/
theorem rowChecked_6_5 : table6.checkRow 6 [3, 2, 1] = true := by
  decide +kernel

/-- All finite checks in degree 6 for row [3, 3]. -/
theorem rowChecked_6_6 : table6.checkRow 6 [3, 3] = true := by
  decide +kernel

/-- All finite checks in degree 6 for row [4, 1, 1]. -/
theorem rowChecked_6_7 : table6.checkRow 6 [4, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 6 for row [4, 2]. -/
theorem rowChecked_6_8 : table6.checkRow 6 [4, 2] = true := by
  decide +kernel

/-- All finite checks in degree 6 for row [5, 1]. -/
theorem rowChecked_6_9 : table6.checkRow 6 [5, 1] = true := by
  decide +kernel

/-- All finite checks in degree 6 for row [6]. -/
theorem rowChecked_6_10 : table6.checkRow 6 [6] = true := by
  decide +kernel

/-- The complete list of degree-6 rows satisfies the certificate checks. -/
theorem checked6 : table6.Checked 6 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1], [2, 2, 1, 1], [2, 2, 2], [3, 1, 1, 1], [3, 2, 1], [3, 3], [4, 1, 1], [4, 2], [5, 1], [6]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowChecked_6_0
  · exact rowChecked_6_1
  · exact rowChecked_6_2
  · exact rowChecked_6_3
  · exact rowChecked_6_4
  · exact rowChecked_6_5
  · exact rowChecked_6_6
  · exact rowChecked_6_7
  · exact rowChecked_6_8
  · exact rowChecked_6_9
  · exact rowChecked_6_10

end LeanSF.HKOYEPositivity.Certificate

module

public import Papers.HKOYEPositivity.CertificateRows

/-! # Certified block table in degree 7 -/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- Partitions of 7, in increasing lexicographic order. -/
@[expose] def shapes7 : List Shape :=
  [[1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1], [2, 2, 2, 1], [3, 1, 1, 1, 1], [3, 2, 1, 1], [3, 2, 2], [3, 3, 1], [4, 1, 1, 1], [4, 2, 1], [4, 3], [5, 1, 1], [5, 2], [6, 1], [7]]

/-- Degree 7, row [1, 1, 1, 1, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_0_0 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 6⟩, ⟨0, 2, 20⟩, ⟨0, 3, 49⟩, ⟨0, 4, 98⟩, ⟨0, 5, 169⟩, ⟨0, 6, 259⟩, ⟨0, 7, 359⟩, ⟨0, 8, 455⟩, ⟨0, 9, 531⟩, ⟨0, 10, 573⟩, ⟨0, 11, 573⟩, ⟨0, 12, 531⟩, ⟨0, 13, 455⟩, ⟨0, 14, 359⟩, ⟨0, 15, 259⟩, ⟨0, 16, 169⟩, ⟨0, 17, 98⟩, ⟨0, 18, 49⟩, ⟨0, 19, 20⟩, ⟨0, 20, 6⟩, ⟨0, 21, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def row_7_0 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_0_0)]⟩

/-- Character column for cycle type [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def chi_7_0 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1], 6), ([2, 2, 1, 1, 1], 14), ([2, 2, 2, 1], 14), ([3, 1, 1, 1, 1], 15), ([3, 2, 1, 1], 35), ([3, 2, 2], 21), ([3, 3, 1], 21), ([4, 1, 1, 1], 20), ([4, 2, 1], 35), ([4, 3], 14), ([5, 1, 1], 15), ([5, 2], 14), ([6, 1], 6), ([7], 1)]

/-- Degree 7, row [2, 1, 1, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_1_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 5⟩, ⟨0, 2, 14⟩, ⟨0, 3, 29⟩, ⟨0, 4, 49⟩, ⟨0, 5, 71⟩, ⟨0, 6, 90⟩, ⟨0, 7, 101⟩, ⟨0, 8, 101⟩, ⟨0, 9, 90⟩, ⟨0, 10, 71⟩, ⟨0, 11, 49⟩, ⟨0, 12, 29⟩, ⟨0, 13, 14⟩, ⟨0, 14, 5⟩, ⟨0, 15, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [2, 1, 1, 1, 1, 1], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_1_1 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 5 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 15⟩, ⟨0, 4, 20⟩, ⟨0, 5, 22⟩, ⟨0, 6, 20⟩, ⟨0, 7, 15⟩, ⟨0, 8, 9⟩, ⟨0, 9, 4⟩, ⟨0, 10, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 1, 1, 1, 1, 1]. -/
@[expose] def row_7_1 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_1_0), ([2, 1, 1, 1, 1, 1], entry_7_1_1)]⟩

/-- Character column for cycle type [2, 1, 1, 1, 1, 1]. -/
@[expose] def chi_7_1 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1], -4), ([2, 2, 1, 1, 1], -6), ([2, 2, 2, 1], -4), ([3, 1, 1, 1, 1], -5), ([3, 2, 1, 1], -5), ([3, 2, 2], -1), ([3, 3, 1], 1), ([4, 2, 1], 5), ([4, 3], 4), ([5, 1, 1], 5), ([5, 2], 6), ([6, 1], 4), ([7], 1)]

/-- Degree 7, row [2, 2, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_2_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 15⟩, ⟨0, 4, 20⟩, ⟨0, 5, 22⟩, ⟨0, 6, 20⟩, ⟨0, 7, 15⟩, ⟨0, 8, 9⟩, ⟨0, 9, 4⟩, ⟨0, 10, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [2, 2, 1, 1, 1], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_2_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 6 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 8⟩, ⟨0, 3, 11⟩, ⟨0, 4, 11⟩, ⟨0, 5, 8⟩, ⟨0, 6, 4⟩, ⟨0, 7, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [2, 2, 1, 1, 1], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_2_2 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 5 0, mkBlock 4 6 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 4⟩, ⟨0, 3, 3⟩, ⟨0, 4, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 2, 1, 1, 1]. -/
@[expose] def row_7_2 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_2_0), ([2, 1, 1, 1, 1, 1], entry_7_2_1), ([2, 2, 1, 1, 1], entry_7_2_2)]⟩

/-- Character column for cycle type [2, 2, 1, 1, 1]. -/
@[expose] def chi_7_2 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1], 2), ([2, 2, 1, 1, 1], 2), ([2, 2, 2, 1], 2), ([3, 1, 1, 1, 1], -1), ([3, 2, 1, 1], -1), ([3, 2, 2], 1), ([3, 3, 1], 1), ([4, 1, 1, 1], -4), ([4, 2, 1], -1), ([4, 3], 2), ([5, 1, 1], -1), ([5, 2], 2), ([6, 1], 2), ([7], 1)]

/-- Degree 7, row [2, 2, 2, 1], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_3_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 2 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- Degree 7, row [2, 2, 2, 1], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_3_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 5⟩, ⟨0, 4, 3⟩, ⟨0, 5, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- Degree 7, row [2, 2, 2, 1], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_3_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 4⟩, ⟨0, 3, 3⟩, ⟨0, 4, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- Degree 7, row [2, 2, 2, 1], column [2, 2, 2, 1]. -/
@[expose] def entry_7_3_3 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- The cleared row for [2, 2, 2, 1]. -/
@[expose] def row_7_3 : Row :=
  ⟨180, [([1, 1, 1, 1, 1, 1, 1], entry_7_3_0), ([2, 1, 1, 1, 1, 1], entry_7_3_1), ([2, 2, 1, 1, 1], entry_7_3_2), ([2, 2, 2, 1], entry_7_3_3)]⟩

/-- Character column for cycle type [2, 2, 2, 1]. -/
@[expose] def chi_7_3 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], -1), ([2, 2, 1, 1, 1], -2), ([3, 1, 1, 1, 1], 3), ([3, 2, 1, 1], -1), ([3, 2, 2], 3), ([3, 3, 1], -3), ([4, 2, 1], 1), ([5, 1, 1], -3), ([5, 2], 2), ([7], 1)]

/-- Degree 7, row [3, 1, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_4_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 15⟩, ⟨0, 4, 20⟩, ⟨0, 5, 22⟩, ⟨0, 6, 20⟩, ⟨0, 7, 15⟩, ⟨0, 8, 9⟩, ⟨0, 9, 4⟩, ⟨0, 10, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 1, 1, 1, 1], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_4_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 6 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 5⟩, ⟨1, 3, 6⟩, ⟨1, 4, 5⟩, ⟨1, 5, 3⟩, ⟨1, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 1, 1, 1, 1], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_4_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 1, 1, 1, 1], column [3, 1, 1, 1, 1]. -/
@[expose] def entry_7_4_4 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 1, 1, 1, 1]. -/
@[expose] def row_7_4 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_4_0), ([2, 1, 1, 1, 1, 1], entry_7_4_1), ([2, 2, 1, 1, 1], entry_7_4_2), ([3, 1, 1, 1, 1], entry_7_4_4)]⟩

/-- Character column for cycle type [3, 1, 1, 1, 1]. -/
@[expose] def chi_7_4 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1], 3), ([2, 2, 1, 1, 1], 2), ([2, 2, 2, 1], -1), ([3, 1, 1, 1, 1], 3), ([3, 2, 1, 1], -1), ([3, 2, 2], -3), ([3, 3, 1], -3), ([4, 1, 1, 1], 2), ([4, 2, 1], -1), ([4, 3], -1), ([5, 1, 1], 3), ([5, 2], 2), ([6, 1], 3), ([7], 1)]

/-- Degree 7, row [3, 2, 1, 1], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_5_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 2, 1, 1], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_5_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 4⟩, ⟨0, 3, 3⟩, ⟨0, 4, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 3⟩, ⟨1, 4, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 2, 1, 1], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_5_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, [mkBlock 3 5 0, mkBlock 3 5 0]⟩, ⟨1, 0, 1, [mkBlock 0 0 0, mkBlock 3 6 0]⟩, ⟨1, 0, 2, [mkBlock 0 0 0, mkBlock 3 6 0]⟩, ⟨1, 1, 0, [mkBlock 2 3 0, mkBlock 3 5 0]⟩, ⟨1, 1, 1, [mkBlock 2 4 0, mkBlock 3 5 0]⟩]⟩

/-- Degree 7, row [3, 2, 1, 1], column [2, 2, 2, 1]. -/
@[expose] def entry_7_5_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 2⟩, ⟨1, 4, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 2, 1, 1], column [3, 1, 1, 1, 1]. -/
@[expose] def entry_7_5_4 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 2⟩, ⟨1, 4, 2⟩, ⟨1, 5, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 2, 1, 1], column [3, 2, 1, 1]. -/
@[expose] def entry_7_5_5 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 2, 1, 1]. -/
@[expose] def row_7_5 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_5_0), ([2, 1, 1, 1, 1, 1], entry_7_5_1), ([2, 2, 1, 1, 1], entry_7_5_2), ([2, 2, 2, 1], entry_7_5_3), ([3, 1, 1, 1, 1], entry_7_5_4), ([3, 2, 1, 1], entry_7_5_5)]⟩

/-- Character column for cycle type [3, 2, 1, 1]. -/
@[expose] def chi_7_5 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1], -1), ([2, 2, 2, 1], -1), ([3, 1, 1, 1, 1], 1), ([3, 2, 1, 1], 1), ([3, 2, 2], -1), ([3, 3, 1], 1), ([4, 2, 1], -1), ([4, 3], 1), ([5, 1, 1], -1), ([6, 1], 1), ([7], 1)]

/-- Degree 7, row [3, 2, 2], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_6_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 2 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 2, 2], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_6_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 2, 2], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_6_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 2 4 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 2, 2], column [2, 2, 2, 1]. -/
@[expose] def entry_7_6_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 2, 2], column [3, 1, 1, 1, 1]. -/
@[expose] def entry_7_6_4 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 5 1], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 2, 2], column [3, 2, 1, 1]. -/
@[expose] def entry_7_6_5 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 1], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 2, 2], column [3, 2, 2]. -/
@[expose] def entry_7_6_6 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 1], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 2, 2]. -/
@[expose] def row_7_6 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_6_0), ([2, 1, 1, 1, 1, 1], entry_7_6_1), ([2, 2, 1, 1, 1], entry_7_6_2), ([2, 2, 2, 1], entry_7_6_3), ([3, 1, 1, 1, 1], entry_7_6_4), ([3, 2, 1, 1], entry_7_6_5), ([3, 2, 2], entry_7_6_6)]⟩

/-- Character column for cycle type [3, 2, 2]. -/
@[expose] def chi_7_6 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1], -1), ([2, 2, 1, 1, 1], 2), ([2, 2, 2, 1], -1), ([3, 1, 1, 1, 1], -1), ([3, 2, 1, 1], -1), ([3, 2, 2], 1), ([3, 3, 1], 1), ([4, 1, 1, 1], 2), ([4, 2, 1], -1), ([4, 3], -1), ([5, 1, 1], -1), ([5, 2], 2), ([6, 1], -1), ([7], 1)]

/-- Degree 7, row [3, 3, 1], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_7_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 2⟩, ⟨0, 4, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 3, 1], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_7_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 3, 1], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_7_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 0, mkBlock 1 1 0]⟩, ⟨1, 1, 0, [mkBlock 1 3 0, mkBlock 2 4 0]⟩, ⟨1, 1, 0, [mkBlock 1 0 0, mkBlock 2 3 0]⟩, ⟨1, 1, 1, [mkBlock 0 0 0, mkBlock 1 1 0]⟩, ⟨1, 2, 2, [mkBlock 0 0 0, mkBlock 1 1 0]⟩]⟩

/-- Degree 7, row [3, 3, 1], column [2, 2, 2, 1]. -/
@[expose] def entry_7_7_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 3, 1], column [3, 1, 1, 1, 1]. -/
@[expose] def entry_7_7_4 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 3, 1], column [3, 2, 1, 1]. -/
@[expose] def entry_7_7_5 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 3, 1], column [3, 2, 2]. -/
@[expose] def entry_7_7_6 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [3, 3, 1], column [3, 3, 1]. -/
@[expose] def entry_7_7_7 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 3, 1]. -/
@[expose] def row_7_7 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_7_0), ([2, 1, 1, 1, 1, 1], entry_7_7_1), ([2, 2, 1, 1, 1], entry_7_7_2), ([2, 2, 2, 1], entry_7_7_3), ([3, 1, 1, 1, 1], entry_7_7_4), ([3, 2, 1, 1], entry_7_7_5), ([3, 2, 2], entry_7_7_6), ([3, 3, 1], entry_7_7_7)]⟩

/-- Character column for cycle type [3, 3, 1]. -/
@[expose] def chi_7_7 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], 1), ([2, 2, 1, 1, 1], -1), ([2, 2, 2, 1], 2), ([3, 2, 1, 1], -1), ([4, 1, 1, 1], 2), ([4, 2, 1], -1), ([4, 3], 2), ([5, 2], -1), ([7], 1)]

/-- Degree 7, row [4, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_8_0 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 1, 1, 1], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_8_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 1, 1, 1], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_8_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 3⟩, ⟨1, 3, 3⟩, ⟨1, 4, 2⟩, ⟨1, 5, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 3⟩, ⟨2, 3, 3⟩, ⟨2, 4, 2⟩, ⟨2, 5, 1⟩, ⟨3, 2, 1⟩, ⟨3, 3, 2⟩, ⟨3, 4, 2⟩, ⟨3, 5, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 1, 1, 1], column [2, 2, 2, 1]. -/
@[expose] def entry_7_8_3 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 1, 1, 1], column [3, 1, 1, 1, 1]. -/
@[expose] def entry_7_8_4 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 3⟩, ⟨1, 3, 3⟩, ⟨1, 4, 2⟩, ⟨1, 5, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 3⟩, ⟨2, 3, 3⟩, ⟨2, 4, 2⟩, ⟨2, 5, 1⟩, ⟨3, 2, 1⟩, ⟨3, 3, 2⟩, ⟨3, 4, 2⟩, ⟨3, 5, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 1, 1, 1], column [3, 2, 1, 1]. -/
@[expose] def entry_7_8_5 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 1, 1, 1], column [4, 1, 1, 1]. -/
@[expose] def entry_7_8_8 : Entry :=
  ⟨[mkBlock 0 3 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [4, 1, 1, 1]. -/
@[expose] def row_7_8 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_8_0), ([2, 1, 1, 1, 1, 1], entry_7_8_1), ([2, 2, 1, 1, 1], entry_7_8_2), ([2, 2, 2, 1], entry_7_8_3), ([3, 1, 1, 1, 1], entry_7_8_4), ([3, 2, 1, 1], entry_7_8_5), ([4, 1, 1, 1], entry_7_8_8)]⟩

/-- Character column for cycle type [4, 1, 1, 1]. -/
@[expose] def chi_7_8 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1], -2), ([2, 2, 2, 1], 2), ([3, 1, 1, 1, 1], -1), ([3, 2, 1, 1], 1), ([3, 2, 2], 1), ([3, 3, 1], -1), ([4, 2, 1], -1), ([4, 3], -2), ([5, 1, 1], 1), ([6, 1], 2), ([7], 1)]

/-- Degree 7, row [4, 2, 1], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_9_0 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 2, 1], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_9_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 2, 1], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_9_2 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 1]⟩, ⟨1, 1, 0, [mkBlock 0 0 1]⟩, ⟨2, 1, 1, [mkBlock 0 0 1]⟩, ⟨1, 1, 2, [mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨1, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨2, 2, 1, [mkBlock 0 0 1]⟩, ⟨1, 2, 2, [mkBlock 0 0 1]⟩, ⟨1, 3, 0, [mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨1, 3, 2, [mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨1, 3, 2, [mkBlock 0 0 1]⟩]⟩

/-- Degree 7, row [4, 2, 1], column [2, 2, 2, 1]. -/
@[expose] def entry_7_9_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, [mkBlock 2 6 0]⟩, ⟨1, 1, 0, [mkBlock 2 6 0]⟩, ⟨1, 1, 1, [mkBlock 2 6 0]⟩, ⟨1, 2, 0, [mkBlock 2 4 0]⟩, ⟨1, 2, 1, [mkBlock 2 6 0]⟩, ⟨1, 2, 1, [mkBlock 2 4 0]⟩]⟩

/-- Degree 7, row [4, 2, 1], column [3, 1, 1, 1, 1]. -/
@[expose] def entry_7_9_4 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 2, 1], column [3, 2, 1, 1]. -/
@[expose] def entry_7_9_5 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩], [⟨1, 0, 0, [mkBlock 1 4 1, mkBlock 2 5 0]⟩, ⟨1, 0, 0, [mkBlock 0 0 0, mkBlock 2 5 0, mkBlock 2 5 0]⟩, ⟨1, 0, 1, [mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 2 6 0]⟩]⟩

/-- Degree 7, row [4, 2, 1], column [3, 2, 2]. -/
@[expose] def entry_7_9_6 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 1, 1⟩, ⟨2, 2, 1⟩, ⟨3, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 2, 1], column [3, 3, 1]. -/
@[expose] def entry_7_9_7 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 2⟩, ⟨3, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 2, 1], column [4, 1, 1, 1]. -/
@[expose] def entry_7_9_8 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 2 1], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨3, 3, 1⟩, ⟨3, 4, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 2, 1], column [4, 2, 1]. -/
@[expose] def entry_7_9_9 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 2⟩, ⟨3, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [4, 2, 1]. -/
@[expose] def row_7_9 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_9_0), ([2, 1, 1, 1, 1, 1], entry_7_9_1), ([2, 2, 1, 1, 1], entry_7_9_2), ([2, 2, 2, 1], entry_7_9_3), ([3, 1, 1, 1, 1], entry_7_9_4), ([3, 2, 1, 1], entry_7_9_5), ([3, 2, 2], entry_7_9_6), ([3, 3, 1], entry_7_9_7), ([4, 1, 1, 1], entry_7_9_8), ([4, 2, 1], entry_7_9_9)]⟩

/-- Character column for cycle type [4, 2, 1]. -/
@[expose] def chi_7_9 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], 1), ([3, 1, 1, 1, 1], -1), ([3, 2, 1, 1], 1), ([3, 2, 2], -1), ([3, 3, 1], -1), ([4, 2, 1], 1), ([5, 1, 1], -1), ([7], 1)]

/-- Degree 7, row [4, 3], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_10_0 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 1, mkBlock 1 1 0], [⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 3], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_10_1 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 1 0], [⟨0, 0, 1⟩], [⟨180, 0, 0, [mkBlock 0 0 2]⟩, ⟨180, 0, 1, [mkBlock 0 0 2]⟩, ⟨180, 1, 0, [mkBlock 0 0 2]⟩, ⟨180, 1, 1, [mkBlock 0 0 2]⟩, ⟨180, 2, 0, [mkBlock 0 0 1, mkBlock 1 2 0]⟩]⟩

/-- Degree 7, row [4, 3], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_10_2 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨180, 0, 0, [mkBlock 1 2 0]⟩, ⟨180, 0, 0, [mkBlock 0 0 0]⟩, ⟨180, 1, 0, [mkBlock 1 3 0]⟩, ⟨180, 1, 0, [mkBlock 1 1 0]⟩, ⟨180, 2, 0, [mkBlock 1 1 0]⟩, ⟨180, 3, 1, [mkBlock 0 1 0]⟩]⟩

/-- Degree 7, row [4, 3], column [2, 2, 2, 1]. -/
@[expose] def entry_7_10_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩], [⟨140, 0, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨29, 1, 1, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨35, 1, 0, [mkBlock 0 0 1, mkBlock 1 4 0]⟩, ⟨7, 1, 0, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨64, 1, 0, [mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨31, 0, 1, [mkBlock 0 0 1, mkBlock 1 4 0]⟩, ⟨31, 0, 2, [mkBlock 0 2 1, mkBlock 0 2 0]⟩, ⟨55, 1, 1, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨80, 1, 1, [mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨37, 2, 0, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨30, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨112, 2, 1, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨11, 2, 1, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨9, 2, 0, [mkBlock 0 0 0, mkBlock 1 2 1]⟩, ⟨16, 1, 1, [mkBlock 0 2 1, mkBlock 0 1 0]⟩, ⟨30, 3, 2, [mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨35, 4, 0, [mkBlock 0 2 1, mkBlock 0 2 0]⟩, ⟨9, 0, 2, [mkBlock 0 3 1, mkBlock 0 2 0]⟩, ⟨8, 4, 1, [mkBlock 0 2 1, mkBlock 0 1 0]⟩, ⟨3, 2, 0, [mkBlock 0 3 1, mkBlock 0 2 0]⟩, ⟨18, 2, 1, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 2 0]⟩, ⟨59, 5, 1, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0]⟩]⟩

/-- Degree 7, row [4, 3], column [3, 1, 1, 1, 1]. -/
@[expose] def entry_7_10_4 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 1, 1⟩, ⟨3, 2, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 3], column [3, 2, 1, 1]. -/
@[expose] def entry_7_10_5 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 1 3 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨4, 1, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 3], column [3, 2, 2]. -/
@[expose] def entry_7_10_6 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 2, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 1⟩, ⟨4, 2, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 3], column [3, 3, 1]. -/
@[expose] def entry_7_10_7 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 2 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 1⟩, ⟨4, 2, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 3], column [4, 1, 1, 1]. -/
@[expose] def entry_7_10_8 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 1 5 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 3], column [4, 2, 1]. -/
@[expose] def entry_7_10_9 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 1 5 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 1, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- Degree 7, row [4, 3], column [4, 3]. -/
@[expose] def entry_7_10_10 : Entry :=
  ⟨[mkBlock 0 3 2, mkBlock 0 2 1, mkBlock 1 5 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨180, 0, 0, []⟩]⟩

/-- The cleared row for [4, 3]. -/
@[expose] def row_7_10 : Row :=
  ⟨180, [([1, 1, 1, 1, 1, 1, 1], entry_7_10_0), ([2, 1, 1, 1, 1, 1], entry_7_10_1), ([2, 2, 1, 1, 1], entry_7_10_2), ([2, 2, 2, 1], entry_7_10_3), ([3, 1, 1, 1, 1], entry_7_10_4), ([3, 2, 1, 1], entry_7_10_5), ([3, 2, 2], entry_7_10_6), ([3, 3, 1], entry_7_10_7), ([4, 1, 1, 1], entry_7_10_8), ([4, 2, 1], entry_7_10_9), ([4, 3], entry_7_10_10)]⟩

/-- Character column for cycle type [4, 3]. -/
@[expose] def chi_7_10 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1], 1), ([2, 2, 2, 1], -1), ([3, 1, 1, 1, 1], -1), ([3, 2, 1, 1], 1), ([3, 2, 2], 1), ([3, 3, 1], -1), ([4, 2, 1], -1), ([4, 3], 1), ([5, 1, 1], 1), ([6, 1], -1), ([7], 1)]

/-- Degree 7, row [5, 1, 1], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_11_0 : Entry :=
  ⟨[mkBlock 0 1 4, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 1, 1], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_11_1 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 1, 1], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_11_2 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 1, 1], column [2, 2, 2, 1]. -/
@[expose] def entry_7_11_3 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 1, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 2⟩, ⟨3, 3, 1⟩, ⟨4, 1, 1⟩, ⟨4, 2, 2⟩, ⟨4, 3, 1⟩, ⟨5, 2, 1⟩, ⟨5, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 1, 1], column [3, 1, 1, 1, 1]. -/
@[expose] def entry_7_11_4 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 1, 1], column [3, 2, 1, 1]. -/
@[expose] def entry_7_11_5 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 2, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 3⟩, ⟨1, 2, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 4⟩, ⟨2, 2, 3⟩, ⟨2, 3, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 4⟩, ⟨3, 2, 4⟩, ⟨3, 3, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 3⟩, ⟨4, 2, 4⟩, ⟨4, 3, 2⟩, ⟨5, 1, 1⟩, ⟨5, 2, 3⟩, ⟨5, 3, 2⟩, ⟨6, 2, 1⟩, ⟨6, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 1, 1], column [3, 2, 2]. -/
@[expose] def entry_7_11_6 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 1, 1], column [3, 3, 1]. -/
@[expose] def entry_7_11_7 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 7 0], [⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 1, 1], column [4, 1, 1, 1]. -/
@[expose] def entry_7_11_8 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 2 1, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 2⟩, ⟨3, 3, 1⟩, ⟨4, 1, 1⟩, ⟨4, 2, 2⟩, ⟨4, 3, 1⟩, ⟨5, 2, 1⟩, ⟨5, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 1, 1], column [4, 2, 1]. -/
@[expose] def entry_7_11_9 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 1, 1], column [5, 1, 1]. -/
@[expose] def entry_7_11_11 : Entry :=
  ⟨[mkBlock 0 4 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [5, 1, 1]. -/
@[expose] def row_7_11 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_11_0), ([2, 1, 1, 1, 1, 1], entry_7_11_1), ([2, 2, 1, 1, 1], entry_7_11_2), ([2, 2, 2, 1], entry_7_11_3), ([3, 1, 1, 1, 1], entry_7_11_4), ([3, 2, 1, 1], entry_7_11_5), ([3, 2, 2], entry_7_11_6), ([3, 3, 1], entry_7_11_7), ([4, 1, 1, 1], entry_7_11_8), ([4, 2, 1], entry_7_11_9), ([5, 1, 1], entry_7_11_11)]⟩

/-- Character column for cycle type [5, 1, 1]. -/
@[expose] def chi_7_11 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1], 1), ([2, 2, 1, 1, 1], -1), ([2, 2, 2, 1], -1), ([3, 2, 2], 1), ([3, 3, 1], 1), ([4, 3], -1), ([5, 2], -1), ([6, 1], 1), ([7], 1)]

/-- Degree 7, row [5, 2], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_12_0 : Entry :=
  ⟨[mkBlock 0 1 4, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 2], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_12_1 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 2], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_12_2 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 2 0, mkBlock 0 0 2]⟩, ⟨1, 1, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨1, 1, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨1, 2, 0, [mkBlock 0 0 2, mkBlock 1 4 0]⟩, ⟨1, 2, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨1, 3, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨1, 3, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨1, 4, 1, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0]⟩]⟩

/-- Degree 7, row [5, 2], column [2, 2, 2, 1]. -/
@[expose] def entry_7_12_3 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨1, 1, 0, [mkBlock 1 3 1]⟩, ⟨1, 1, 1, [mkBlock 0 0 1]⟩, ⟨1, 2, 1, [mkBlock 0 0 1]⟩, ⟨1, 4, 0, [mkBlock 1 3 1]⟩, ⟨1, 4, 2, [mkBlock 0 0 0, mkBlock 0 0 0]⟩]⟩

/-- Degree 7, row [5, 2], column [3, 1, 1, 1, 1]. -/
@[expose] def entry_7_12_4 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩, ⟨5, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 2], column [3, 2, 1, 1]. -/
@[expose] def entry_7_12_5 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 1]⟩, ⟨3, 1, 0, [mkBlock 0 0 1]⟩, ⟨1, 1, 0, [mkBlock 0 0 0, mkBlock 1 1 0]⟩, ⟨3, 2, 0, [mkBlock 0 0 1]⟩, ⟨2, 2, 1, [mkBlock 0 0 1]⟩, ⟨1, 3, 0, [mkBlock 0 0 1]⟩, ⟨3, 3, 1, [mkBlock 0 0 1]⟩, ⟨1, 4, 0, [mkBlock 0 0 1]⟩, ⟨2, 4, 1, [mkBlock 0 0 1]⟩, ⟨1, 4, 0, [mkBlock 0 0 0, mkBlock 1 1 0]⟩, ⟨1, 5, 1, [mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨1, 5, 1, [mkBlock 0 0 1]⟩]⟩

/-- Degree 7, row [5, 2], column [3, 2, 2]. -/
@[expose] def entry_7_12_6 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 1, mkBlock 1 6 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 0, mkBlock 1 6 0, mkBlock 1 3 0]⟩, ⟨1, 3, 1, [mkBlock 0 1 1, mkBlock 0 1 0]⟩, ⟨1, 4, 2, [mkBlock 0 1 2]⟩]⟩

/-- Degree 7, row [5, 2], column [3, 3, 1]. -/
@[expose] def entry_7_12_7 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 1 5 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, [mkBlock 1 5 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 0]⟩, ⟨1, 1, 0, [mkBlock 1 6 0]⟩, ⟨1, 2, 0, [mkBlock 1 2 0]⟩, ⟨1, 3, 0, [mkBlock 1 3 0]⟩, ⟨1, 4, 1, [mkBlock 0 1 0]⟩]⟩

/-- Degree 7, row [5, 2], column [4, 1, 1, 1]. -/
@[expose] def entry_7_12_8 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 2, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 2], column [4, 2, 1]. -/
@[expose] def entry_7_12_9 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 5 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨2, 0, 2⟩, ⟨3, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 2], column [4, 3]. -/
@[expose] def entry_7_12_10 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 2 1, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 2], column [5, 1, 1]. -/
@[expose] def entry_7_12_11 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 3 0, mkBlock 0 1 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨2, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [5, 2], column [5, 2]. -/
@[expose] def entry_7_12_12 : Entry :=
  ⟨[mkBlock 0 3 2, mkBlock 0 3 2, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨2, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [5, 2]. -/
@[expose] def row_7_12 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_12_0), ([2, 1, 1, 1, 1, 1], entry_7_12_1), ([2, 2, 1, 1, 1], entry_7_12_2), ([2, 2, 2, 1], entry_7_12_3), ([3, 1, 1, 1, 1], entry_7_12_4), ([3, 2, 1, 1], entry_7_12_5), ([3, 2, 2], entry_7_12_6), ([3, 3, 1], entry_7_12_7), ([4, 1, 1, 1], entry_7_12_8), ([4, 2, 1], entry_7_12_9), ([4, 3], entry_7_12_10), ([5, 1, 1], entry_7_12_11), ([5, 2], entry_7_12_12)]⟩

/-- Character column for cycle type [5, 2]. -/
@[expose] def chi_7_12 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1], 1), ([2, 2, 1, 1, 1], -1), ([2, 2, 2, 1], 1), ([3, 2, 2], -1), ([3, 3, 1], 1), ([4, 3], -1), ([5, 2], 1), ([6, 1], -1), ([7], 1)]

/-- Degree 7, row [6, 1], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_13_0 : Entry :=
  ⟨[mkBlock 0 1 5, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [6, 1], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_13_1 : Entry :=
  ⟨[mkBlock 0 1 4, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [6, 1], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_13_2 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 1], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 2⟩, ⟨4, 0, 2⟩, ⟨4, 1, 2⟩, ⟨5, 0, 1⟩, ⟨5, 1, 2⟩, ⟨6, 0, 1⟩, ⟨6, 1, 1⟩, ⟨7, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [6, 1], column [2, 2, 2, 1]. -/
@[expose] def entry_7_13_3 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0], [⟨1, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 2]⟩, ⟨1, 1, 0, [mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨1, 1, 1, [mkBlock 0 0 2]⟩, ⟨1, 1, 0, [mkBlock 0 0 2]⟩, ⟨1, 2, 0, [mkBlock 0 0 2]⟩, ⟨1, 2, 1, [mkBlock 0 0 2]⟩, ⟨1, 3, 0, [mkBlock 0 0 2]⟩, ⟨1, 3, 1, [mkBlock 0 0 2]⟩, ⟨1, 4, 0, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨1, 4, 0, [mkBlock 0 0 2]⟩, ⟨1, 4, 1, [mkBlock 0 0 2]⟩, ⟨1, 4, 0, [mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨2, 5, 1, [mkBlock 0 0 2]⟩, ⟨1, 6, 1, [mkBlock 0 0 2]⟩, ⟨1, 7, 1, [mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨1, 8, 0, [mkBlock 0 1 2]⟩]⟩

/-- Degree 7, row [6, 1], column [3, 1, 1, 1, 1]. -/
@[expose] def entry_7_13_4 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 2 1], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 2⟩, ⟨4, 0, 2⟩, ⟨4, 1, 2⟩, ⟨5, 0, 1⟩, ⟨5, 1, 2⟩, ⟨6, 0, 1⟩, ⟨6, 1, 1⟩, ⟨7, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [6, 1], column [3, 2, 1, 1]. -/
@[expose] def entry_7_13_5 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 1, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨2, 0, 3⟩, ⟨3, 0, 4⟩, ⟨4, 0, 4⟩, ⟨5, 0, 3⟩, ⟨6, 0, 2⟩, ⟨7, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [6, 1], column [3, 2, 2]. -/
@[expose] def entry_7_13_6 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 0 1 0], [⟨1, 0, 1⟩], [⟨1, 0, 0, [mkBlock 1 7 0]⟩, ⟨1, 1, 0, [mkBlock 1 5 0]⟩, ⟨1, 2, 0, [mkBlock 0 2 0]⟩, ⟨2, 3, 0, [mkBlock 1 7 0]⟩, ⟨1, 2, 0, [mkBlock 1 5 0]⟩, ⟨1, 1, 0, [mkBlock 1 4 0]⟩, ⟨2, 4, 0, [mkBlock 1 4 0]⟩, ⟨1, 5, 0, [mkBlock 1 4 0]⟩, ⟨1, 6, 0, [mkBlock 1 5 0]⟩, ⟨1, 6, 1, [mkBlock 0 2 0]⟩]⟩

/-- Degree 7, row [6, 1], column [3, 3, 1]. -/
@[expose] def entry_7_13_7 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 1, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 1⟩, ⟨4, 0, 2⟩, ⟨4, 1, 1⟩, ⟨5, 0, 2⟩, ⟨5, 1, 2⟩, ⟨6, 0, 1⟩, ⟨6, 1, 2⟩, ⟨7, 0, 1⟩, ⟨7, 1, 2⟩, ⟨8, 1, 1⟩, ⟨9, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [6, 1], column [4, 1, 1, 1]. -/
@[expose] def entry_7_13_8 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 1 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨4, 0, 2⟩, ⟨5, 0, 1⟩, ⟨6, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [6, 1], column [4, 2, 1]. -/
@[expose] def entry_7_13_9 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 3 0, mkBlock 0 1 1], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨2, 0, 3⟩, ⟨2, 1, 1⟩, ⟨3, 0, 3⟩, ⟨3, 1, 2⟩, ⟨4, 0, 3⟩, ⟨4, 1, 3⟩, ⟨5, 0, 2⟩, ⟨5, 1, 3⟩, ⟨6, 0, 1⟩, ⟨6, 1, 3⟩, ⟨7, 1, 2⟩, ⟨8, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [6, 1], column [4, 3]. -/
@[expose] def entry_7_13_10 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 7 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [6, 1], column [5, 1, 1]. -/
@[expose] def entry_7_13_11 : Entry :=
  ⟨[mkBlock 0 4 4, mkBlock 0 3 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩, ⟨5, 1, 1⟩, ⟨6, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [6, 1], column [5, 2]. -/
@[expose] def entry_7_13_12 : Entry :=
  ⟨[mkBlock 0 4 4, mkBlock 0 1 0, mkBlock 1 7 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [6, 1], column [6, 1]. -/
@[expose] def entry_7_13_13 : Entry :=
  ⟨[mkBlock 0 5 4, mkBlock 0 1 0, mkBlock 1 7 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [6, 1]. -/
@[expose] def row_7_13 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_13_0), ([2, 1, 1, 1, 1, 1], entry_7_13_1), ([2, 2, 1, 1, 1], entry_7_13_2), ([2, 2, 2, 1], entry_7_13_3), ([3, 1, 1, 1, 1], entry_7_13_4), ([3, 2, 1, 1], entry_7_13_5), ([3, 2, 2], entry_7_13_6), ([3, 3, 1], entry_7_13_7), ([4, 1, 1, 1], entry_7_13_8), ([4, 2, 1], entry_7_13_9), ([4, 3], entry_7_13_10), ([5, 1, 1], entry_7_13_11), ([5, 2], entry_7_13_12), ([6, 1], entry_7_13_13)]⟩

/-- Character column for cycle type [6, 1]. -/
@[expose] def chi_7_13 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], -1), ([2, 2, 1, 1, 1], 1), ([3, 2, 1, 1], -1), ([4, 2, 1], 1), ([5, 2], -1), ([7], 1)]

/-- Degree 7, row [7], column [1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_14_0 : Entry :=
  ⟨[mkBlock 0 1 6], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [2, 1, 1, 1, 1, 1]. -/
@[expose] def entry_7_14_1 : Entry :=
  ⟨[mkBlock 0 2 6], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [2, 2, 1, 1, 1]. -/
@[expose] def entry_7_14_2 : Entry :=
  ⟨[mkBlock 0 2 5, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 2⟩, ⟨4, 0, 2⟩, ⟨5, 0, 2⟩, ⟨6, 0, 2⟩, ⟨7, 0, 2⟩, ⟨8, 0, 1⟩, ⟨9, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [2, 2, 2, 1]. -/
@[expose] def entry_7_14_3 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 1], [⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 2⟩, ⟨6, 0, 2⟩, ⟨7, 0, 2⟩, ⟨8, 0, 2⟩, ⟨9, 0, 1⟩, ⟨10, 0, 1⟩, ⟨11, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [3, 1, 1, 1, 1]. -/
@[expose] def entry_7_14_4 : Entry :=
  ⟨[mkBlock 0 3 6], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨4, 0, 3⟩, ⟨5, 0, 2⟩, ⟨6, 0, 2⟩, ⟨7, 0, 1⟩, ⟨8, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [3, 2, 1, 1]. -/
@[expose] def entry_7_14_5 : Entry :=
  ⟨[mkBlock 0 3 5, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 3⟩, ⟨4, 0, 4⟩, ⟨5, 0, 5⟩, ⟨6, 0, 5⟩, ⟨7, 0, 5⟩, ⟨8, 0, 4⟩, ⟨9, 0, 3⟩, ⟨10, 0, 2⟩, ⟨11, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [3, 2, 2]. -/
@[expose] def entry_7_14_6 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 1 1], [⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 2⟩, ⟨5, 0, 2⟩, ⟨6, 0, 3⟩, ⟨7, 0, 3⟩, ⟨8, 0, 3⟩, ⟨9, 0, 2⟩, ⟨10, 0, 2⟩, ⟨11, 0, 1⟩, ⟨12, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [3, 3, 1]. -/
@[expose] def entry_7_14_7 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 2 1], [⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 2⟩, ⟨5, 0, 2⟩, ⟨6, 0, 3⟩, ⟨7, 0, 3⟩, ⟨8, 0, 3⟩, ⟨9, 0, 2⟩, ⟨10, 0, 2⟩, ⟨11, 0, 1⟩, ⟨12, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [4, 1, 1, 1]. -/
@[expose] def entry_7_14_8 : Entry :=
  ⟨[mkBlock 0 4 6], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 3⟩, ⟨4, 0, 3⟩, ⟨5, 0, 3⟩, ⟨6, 0, 3⟩, ⟨7, 0, 2⟩, ⟨8, 0, 1⟩, ⟨9, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [4, 2, 1]. -/
@[expose] def entry_7_14_9 : Entry :=
  ⟨[mkBlock 0 4 5, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 3⟩, ⟨4, 0, 4⟩, ⟨5, 0, 5⟩, ⟨6, 0, 5⟩, ⟨7, 0, 5⟩, ⟨8, 0, 4⟩, ⟨9, 0, 3⟩, ⟨10, 0, 2⟩, ⟨11, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [4, 3]. -/
@[expose] def entry_7_14_10 : Entry :=
  ⟨[mkBlock 0 4 4, mkBlock 0 2 1], [⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 2⟩, ⟨6, 0, 2⟩, ⟨7, 0, 2⟩, ⟨8, 0, 2⟩, ⟨9, 0, 1⟩, ⟨10, 0, 1⟩, ⟨11, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [5, 1, 1]. -/
@[expose] def entry_7_14_11 : Entry :=
  ⟨[mkBlock 0 5 6], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨4, 0, 3⟩, ⟨5, 0, 2⟩, ⟨6, 0, 2⟩, ⟨7, 0, 1⟩, ⟨8, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [5, 2]. -/
@[expose] def entry_7_14_12 : Entry :=
  ⟨[mkBlock 0 5 5, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 2⟩, ⟨4, 0, 2⟩, ⟨5, 0, 2⟩, ⟨6, 0, 2⟩, ⟨7, 0, 2⟩, ⟨8, 0, 1⟩, ⟨9, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [6, 1]. -/
@[expose] def entry_7_14_13 : Entry :=
  ⟨[mkBlock 0 6 6], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 7, row [7], column [7]. -/
@[expose] def entry_7_14_14 : Entry :=
  ⟨[mkBlock 0 7 6], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [7]. -/
@[expose] def row_7_14 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1], entry_7_14_0), ([2, 1, 1, 1, 1, 1], entry_7_14_1), ([2, 2, 1, 1, 1], entry_7_14_2), ([2, 2, 2, 1], entry_7_14_3), ([3, 1, 1, 1, 1], entry_7_14_4), ([3, 2, 1, 1], entry_7_14_5), ([3, 2, 2], entry_7_14_6), ([3, 3, 1], entry_7_14_7), ([4, 1, 1, 1], entry_7_14_8), ([4, 2, 1], entry_7_14_9), ([4, 3], entry_7_14_10), ([5, 1, 1], entry_7_14_11), ([5, 2], entry_7_14_12), ([6, 1], entry_7_14_13), ([7], entry_7_14_14)]⟩

/-- Character column for cycle type [7]. -/
@[expose] def chi_7_14 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1], -1), ([3, 1, 1, 1, 1], 1), ([4, 1, 1, 1], -1), ([5, 1, 1], 1), ([6, 1], -1), ([7], 1)]

/-- Integer certificate data in degree 7. -/
@[expose] def table7 : Table :=
  ⟨shapes7, [([1, 1, 1, 1, 1, 1, 1], row_7_0), ([2, 1, 1, 1, 1, 1], row_7_1), ([2, 2, 1, 1, 1], row_7_2), ([2, 2, 2, 1], row_7_3), ([3, 1, 1, 1, 1], row_7_4), ([3, 2, 1, 1], row_7_5), ([3, 2, 2], row_7_6), ([3, 3, 1], row_7_7), ([4, 1, 1, 1], row_7_8), ([4, 2, 1], row_7_9), ([4, 3], row_7_10), ([5, 1, 1], row_7_11), ([5, 2], row_7_12), ([6, 1], row_7_13), ([7], row_7_14)], [([1, 1, 1, 1, 1, 1, 1], chi_7_0), ([2, 1, 1, 1, 1, 1], chi_7_1), ([2, 2, 1, 1, 1], chi_7_2), ([2, 2, 2, 1], chi_7_3), ([3, 1, 1, 1, 1], chi_7_4), ([3, 2, 1, 1], chi_7_5), ([3, 2, 2], chi_7_6), ([3, 3, 1], chi_7_7), ([4, 1, 1, 1], chi_7_8), ([4, 2, 1], chi_7_9), ([4, 3], chi_7_10), ([5, 1, 1], chi_7_11), ([5, 2], chi_7_12), ([6, 1], chi_7_13), ([7], chi_7_14)]⟩

/-- All finite checks in degree 7 for row [1, 1, 1, 1, 1, 1, 1]. -/
theorem rowChecked_7_0 : table7.checkRow 7 [1, 1, 1, 1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [2, 1, 1, 1, 1, 1]. -/
theorem rowChecked_7_1 : table7.checkRow 7 [2, 1, 1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [2, 2, 1, 1, 1]. -/
theorem rowChecked_7_2 : table7.checkRow 7 [2, 2, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [2, 2, 2, 1]. -/
theorem rowChecked_7_3 : table7.checkRow 7 [2, 2, 2, 1] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [3, 1, 1, 1, 1]. -/
theorem rowChecked_7_4 : table7.checkRow 7 [3, 1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [3, 2, 1, 1]. -/
theorem rowChecked_7_5 : table7.checkRow 7 [3, 2, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [3, 2, 2]. -/
theorem rowChecked_7_6 : table7.checkRow 7 [3, 2, 2] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [3, 3, 1]. -/
theorem rowChecked_7_7 : table7.checkRow 7 [3, 3, 1] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [4, 1, 1, 1]. -/
theorem rowChecked_7_8 : table7.checkRow 7 [4, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [4, 2, 1]. -/
theorem rowChecked_7_9 : table7.checkRow 7 [4, 2, 1] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [4, 3]. -/
theorem rowChecked_7_10 : table7.checkRow 7 [4, 3] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [5, 1, 1]. -/
theorem rowChecked_7_11 : table7.checkRow 7 [5, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [5, 2]. -/
theorem rowChecked_7_12 : table7.checkRow 7 [5, 2] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [6, 1]. -/
theorem rowChecked_7_13 : table7.checkRow 7 [6, 1] = true := by
  decide +kernel

/-- All finite checks in degree 7 for row [7]. -/
theorem rowChecked_7_14 : table7.checkRow 7 [7] = true := by
  decide +kernel

/-- The complete list of degree-7 rows satisfies the certificate checks. -/
theorem checked7 : table7.Checked 7 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1], [2, 2, 2, 1], [3, 1, 1, 1, 1], [3, 2, 1, 1], [3, 2, 2], [3, 3, 1], [4, 1, 1, 1], [4, 2, 1], [4, 3], [5, 1, 1], [5, 2], [6, 1], [7]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowChecked_7_0
  · exact rowChecked_7_1
  · exact rowChecked_7_2
  · exact rowChecked_7_3
  · exact rowChecked_7_4
  · exact rowChecked_7_5
  · exact rowChecked_7_6
  · exact rowChecked_7_7
  · exact rowChecked_7_8
  · exact rowChecked_7_9
  · exact rowChecked_7_10
  · exact rowChecked_7_11
  · exact rowChecked_7_12
  · exact rowChecked_7_13
  · exact rowChecked_7_14

end LeanSF.HKOYEPositivity.Certificate

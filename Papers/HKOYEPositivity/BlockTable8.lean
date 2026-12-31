module

public import Papers.HKOYEPositivity.CertificateRows

/-! # Certified block table in degree 8 -/

public section

namespace LeanSF.HKOYEPositivity.Certificate

/-- Partitions of 8, in increasing lexicographic order. -/
@[expose] def shapes8 : List Shape :=
  [[1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1], [2, 2, 2, 2], [3, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1], [3, 2, 2, 1], [3, 3, 1, 1], [3, 3, 2], [4, 1, 1, 1, 1], [4, 2, 1, 1], [4, 2, 2], [4, 3, 1], [4, 4], [5, 1, 1, 1], [5, 2, 1], [5, 3], [6, 1, 1], [6, 2], [7, 1], [8]]

/-- Degree 8, row [1, 1, 1, 1, 1, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_0_0 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 7⟩, ⟨0, 2, 27⟩, ⟨0, 3, 76⟩, ⟨0, 4, 174⟩, ⟨0, 5, 343⟩, ⟨0, 6, 602⟩, ⟨0, 7, 961⟩, ⟨0, 8, 1415⟩, ⟨0, 9, 1940⟩, ⟨0, 10, 2493⟩, ⟨0, 11, 3017⟩, ⟨0, 12, 3450⟩, ⟨0, 13, 3736⟩, ⟨0, 14, 3836⟩, ⟨0, 15, 3736⟩, ⟨0, 16, 3450⟩, ⟨0, 17, 3017⟩, ⟨0, 18, 2493⟩, ⟨0, 19, 1940⟩, ⟨0, 20, 1415⟩, ⟨0, 21, 961⟩, ⟨0, 22, 602⟩, ⟨0, 23, 343⟩, ⟨0, 24, 174⟩, ⟨0, 25, 76⟩, ⟨0, 26, 27⟩, ⟨0, 27, 7⟩, ⟨0, 28, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def row_8_0 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_0_0)]⟩

/-- Character column for cycle type [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def chi_8_0 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], 7), ([2, 2, 1, 1, 1, 1], 20), ([2, 2, 2, 1, 1], 28), ([2, 2, 2, 2], 14), ([3, 1, 1, 1, 1, 1], 21), ([3, 2, 1, 1, 1], 64), ([3, 2, 2, 1], 70), ([3, 3, 1, 1], 56), ([3, 3, 2], 42), ([4, 1, 1, 1, 1], 35), ([4, 2, 1, 1], 90), ([4, 2, 2], 56), ([4, 3, 1], 70), ([4, 4], 14), ([5, 1, 1, 1], 35), ([5, 2, 1], 64), ([5, 3], 28), ([6, 1, 1], 21), ([6, 2], 20), ([7, 1], 7), ([8], 1)]

/-- Degree 8, row [2, 1, 1, 1, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_1_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 6⟩, ⟨0, 2, 20⟩, ⟨0, 3, 49⟩, ⟨0, 4, 98⟩, ⟨0, 5, 169⟩, ⟨0, 6, 259⟩, ⟨0, 7, 359⟩, ⟨0, 8, 455⟩, ⟨0, 9, 531⟩, ⟨0, 10, 573⟩, ⟨0, 11, 573⟩, ⟨0, 12, 531⟩, ⟨0, 13, 455⟩, ⟨0, 14, 359⟩, ⟨0, 15, 259⟩, ⟨0, 16, 169⟩, ⟨0, 17, 98⟩, ⟨0, 18, 49⟩, ⟨0, 19, 20⟩, ⟨0, 20, 6⟩, ⟨0, 21, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [2, 1, 1, 1, 1, 1, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_1_1 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 6 8 0], [⟨0, 0, 1⟩, ⟨0, 1, 5⟩, ⟨0, 2, 14⟩, ⟨0, 3, 29⟩, ⟨0, 4, 49⟩, ⟨0, 5, 71⟩, ⟨0, 6, 90⟩, ⟨0, 7, 101⟩, ⟨0, 8, 101⟩, ⟨0, 9, 90⟩, ⟨0, 10, 71⟩, ⟨0, 11, 49⟩, ⟨0, 12, 29⟩, ⟨0, 13, 14⟩, ⟨0, 14, 5⟩, ⟨0, 15, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def row_8_1 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_1_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_1_1)]⟩

/-- Character column for cycle type [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def chi_8_1 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1, 1], -5), ([2, 2, 1, 1, 1, 1], -10), ([2, 2, 2, 1, 1], -10), ([2, 2, 2, 2], -4), ([3, 1, 1, 1, 1, 1], -9), ([3, 2, 1, 1, 1], -16), ([3, 2, 2, 1], -10), ([3, 3, 1, 1], -4), ([4, 1, 1, 1, 1], -5), ([4, 2, 2], 4), ([4, 3, 1], 10), ([4, 4], 4), ([5, 1, 1, 1], 5), ([5, 2, 1], 16), ([5, 3], 10), ([6, 1, 1], 9), ([6, 2], 10), ([7, 1], 5), ([8], 1)]

/-- Degree 8, row [2, 2, 1, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_2_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 5⟩, ⟨0, 2, 14⟩, ⟨0, 3, 29⟩, ⟨0, 4, 49⟩, ⟨0, 5, 71⟩, ⟨0, 6, 90⟩, ⟨0, 7, 101⟩, ⟨0, 8, 101⟩, ⟨0, 9, 90⟩, ⟨0, 10, 71⟩, ⟨0, 11, 49⟩, ⟨0, 12, 29⟩, ⟨0, 13, 14⟩, ⟨0, 14, 5⟩, ⟨0, 15, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [2, 2, 1, 1, 1, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_2_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 5 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 5⟩, ⟨0, 2, 13⟩, ⟨0, 3, 24⟩, ⟨0, 4, 35⟩, ⟨0, 5, 42⟩, ⟨0, 6, 42⟩, ⟨0, 7, 35⟩, ⟨0, 8, 24⟩, ⟨0, 9, 13⟩, ⟨0, 10, 5⟩, ⟨0, 11, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [2, 2, 1, 1, 1, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_2_2 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 6 0, mkBlock 5 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 8⟩, ⟨0, 3, 11⟩, ⟨0, 4, 11⟩, ⟨0, 5, 8⟩, ⟨0, 6, 4⟩, ⟨0, 7, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- The cleared row for [2, 2, 1, 1, 1, 1]. -/
@[expose] def row_8_2 : Row :=
  ⟨6204, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_2_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_2_1), ([2, 2, 1, 1, 1, 1], entry_8_2_2)]⟩

/-- Character column for cycle type [2, 2, 1, 1, 1, 1]. -/
@[expose] def chi_8_2 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], 3), ([2, 2, 1, 1, 1, 1], 4), ([2, 2, 2, 1, 1], 4), ([2, 2, 2, 2], 2), ([3, 1, 1, 1, 1, 1], 1), ([3, 2, 2, 1], 2), ([3, 3, 2], 2), ([4, 1, 1, 1, 1], -5), ([4, 2, 1, 1], -6), ([4, 3, 1], 2), ([4, 4], 2), ([5, 1, 1, 1], -5), ([5, 3], 4), ([6, 1, 1], 1), ([6, 2], 4), ([7, 1], 3), ([8], 1)]

/-- Degree 8, row [2, 2, 2, 1, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_3_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 2 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 15⟩, ⟨0, 4, 20⟩, ⟨0, 5, 22⟩, ⟨0, 6, 20⟩, ⟨0, 7, 15⟩, ⟨0, 8, 9⟩, ⟨0, 9, 4⟩, ⟨0, 10, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [2, 2, 2, 1, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_3_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 4 6 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 14⟩, ⟨0, 4, 16⟩, ⟨0, 5, 14⟩, ⟨0, 6, 9⟩, ⟨0, 7, 4⟩, ⟨0, 8, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [2, 2, 2, 1, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_3_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 5 0, mkBlock 4 6 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 8⟩, ⟨0, 3, 10⟩, ⟨0, 4, 8⟩, ⟨0, 5, 4⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [2, 2, 2, 1, 1], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_3_3 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0, mkBlock 3 5 0, mkBlock 4 6 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 4⟩, ⟨0, 3, 3⟩, ⟨0, 4, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [2, 2, 2, 1, 1]. -/
@[expose] def row_8_3 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_3_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_3_1), ([2, 2, 1, 1, 1, 1], entry_8_3_2), ([2, 2, 2, 1, 1], entry_8_3_3)]⟩

/-- Character column for cycle type [2, 2, 2, 1, 1]. -/
@[expose] def chi_8_3 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1, 1], -1), ([2, 2, 1, 1, 1, 1], -2), ([2, 2, 2, 1, 1], -2), ([3, 1, 1, 1, 1, 1], 3), ([3, 2, 2, 1], 2), ([3, 3, 1, 1], -4), ([4, 1, 1, 1, 1], 3), ([4, 2, 2], 4), ([4, 3, 1], -2), ([5, 1, 1, 1], -3), ([5, 3], 2), ([6, 1, 1], -3), ([6, 2], 2), ([7, 1], 1), ([8], 1)]

/-- Degree 8, row [2, 2, 2, 2], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_4_0 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 2 0, mkBlock 3 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [2, 2, 2, 2], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_4_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 2 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [2, 2, 2, 2], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_4_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 4 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [2, 2, 2, 2], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_4_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [2, 2, 2, 2], column [2, 2, 2, 2]. -/
@[expose] def entry_8_4_4 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- The cleared row for [2, 2, 2, 2]. -/
@[expose] def row_8_4 : Row :=
  ⟨2, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_4_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_4_1), ([2, 2, 1, 1, 1, 1], entry_8_4_2), ([2, 2, 2, 1, 1], entry_8_4_3), ([2, 2, 2, 2], entry_8_4_4)]⟩

/-- Character column for cycle type [2, 2, 2, 2]. -/
@[expose] def chi_8_4 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], -1), ([2, 2, 1, 1, 1, 1], 4), ([2, 2, 2, 1, 1], -4), ([2, 2, 2, 2], 6), ([3, 1, 1, 1, 1, 1], -3), ([3, 2, 2, 1], -2), ([3, 3, 1, 1], 8), ([3, 3, 2], -6), ([4, 1, 1, 1, 1], 3), ([4, 2, 1, 1], -6), ([4, 2, 2], 8), ([4, 3, 1], -2), ([4, 4], 6), ([5, 1, 1, 1], 3), ([5, 3], -4), ([6, 1, 1], -3), ([6, 2], 4), ([7, 1], -1), ([8], 1)]

/-- Degree 8, row [3, 1, 1, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_5_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 5⟩, ⟨0, 2, 14⟩, ⟨0, 3, 29⟩, ⟨0, 4, 49⟩, ⟨0, 5, 71⟩, ⟨0, 6, 90⟩, ⟨0, 7, 101⟩, ⟨0, 8, 101⟩, ⟨0, 9, 90⟩, ⟨0, 10, 71⟩, ⟨0, 11, 49⟩, ⟨0, 12, 29⟩, ⟨0, 13, 14⟩, ⟨0, 14, 5⟩, ⟨0, 15, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 1, 1, 1, 1, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_5_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 5 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 15⟩, ⟨0, 4, 20⟩, ⟨0, 5, 22⟩, ⟨0, 6, 20⟩, ⟨0, 7, 15⟩, ⟨0, 8, 9⟩, ⟨0, 9, 4⟩, ⟨0, 10, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 4⟩, ⟨1, 2, 9⟩, ⟨1, 3, 15⟩, ⟨1, 4, 20⟩, ⟨1, 5, 22⟩, ⟨1, 6, 20⟩, ⟨1, 7, 15⟩, ⟨1, 8, 9⟩, ⟨1, 9, 4⟩, ⟨1, 10, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 1, 1, 1, 1, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_5_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 15⟩, ⟨0, 4, 20⟩, ⟨0, 5, 22⟩, ⟨0, 6, 20⟩, ⟨0, 7, 15⟩, ⟨0, 8, 9⟩, ⟨0, 9, 4⟩, ⟨0, 10, 1⟩, ⟨1, 3, 1⟩, ⟨1, 4, 4⟩, ⟨1, 5, 9⟩, ⟨1, 6, 15⟩, ⟨1, 7, 20⟩, ⟨1, 8, 22⟩, ⟨1, 9, 20⟩, ⟨1, 10, 15⟩, ⟨1, 11, 9⟩, ⟨1, 12, 4⟩, ⟨1, 13, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 1, 1, 1, 1, 1], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_5_5 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 15⟩, ⟨0, 4, 20⟩, ⟨0, 5, 22⟩, ⟨0, 6, 20⟩, ⟨0, 7, 15⟩, ⟨0, 8, 9⟩, ⟨0, 9, 4⟩, ⟨0, 10, 1⟩, ⟨1, 3, 1⟩, ⟨1, 4, 4⟩, ⟨1, 5, 9⟩, ⟨1, 6, 15⟩, ⟨1, 7, 20⟩, ⟨1, 8, 22⟩, ⟨1, 9, 20⟩, ⟨1, 10, 15⟩, ⟨1, 11, 9⟩, ⟨1, 12, 4⟩, ⟨1, 13, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 1, 1, 1, 1, 1]. -/
@[expose] def row_8_5 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_5_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_5_1), ([2, 2, 1, 1, 1, 1], entry_8_5_2), ([3, 1, 1, 1, 1, 1], entry_8_5_5)]⟩

/-- Character column for cycle type [3, 1, 1, 1, 1, 1]. -/
@[expose] def chi_8_5 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], 4), ([2, 2, 1, 1, 1, 1], 5), ([2, 2, 2, 1, 1], 1), ([2, 2, 2, 2], -1), ([3, 1, 1, 1, 1, 1], 6), ([3, 2, 1, 1, 1], 4), ([3, 2, 2, 1], -5), ([3, 3, 1, 1], -4), ([3, 3, 2], -6), ([4, 1, 1, 1, 1], 5), ([4, 2, 2], -4), ([4, 3, 1], -5), ([4, 4], -1), ([5, 1, 1, 1], 5), ([5, 2, 1], 4), ([5, 3], 1), ([6, 1, 1], 6), ([6, 2], 5), ([7, 1], 4), ([8], 1)]

/-- Degree 8, row [3, 2, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_6_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 15⟩, ⟨0, 4, 20⟩, ⟨0, 5, 22⟩, ⟨0, 6, 20⟩, ⟨0, 7, 15⟩, ⟨0, 8, 9⟩, ⟨0, 9, 4⟩, ⟨0, 10, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 2, 1, 1, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_6_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 6 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 8⟩, ⟨0, 3, 11⟩, ⟨0, 4, 11⟩, ⟨0, 5, 8⟩, ⟨0, 6, 4⟩, ⟨0, 7, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 4⟩, ⟨1, 2, 8⟩, ⟨1, 3, 11⟩, ⟨1, 4, 11⟩, ⟨1, 5, 8⟩, ⟨1, 6, 4⟩, ⟨1, 7, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 2, 1, 1, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_6_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 4⟩, ⟨0, 3, 3⟩, ⟨0, 4, 1⟩], [⟨28, 0, 0, [mkBlock 0 1 0, mkBlock 4 7 0]⟩, ⟨28, 0, 1, [mkBlock 1 1 0, mkBlock 4 7 0]⟩, ⟨28, 1, 0, [mkBlock 3 4 0, mkBlock 4 6 0]⟩, ⟨28, 1, 3, [mkBlock 0 1 0, mkBlock 4 7 0]⟩]⟩

/-- Degree 8, row [3, 2, 1, 1, 1], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_6_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 5 0, mkBlock 4 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 4⟩, ⟨0, 3, 3⟩, ⟨0, 4, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 2, 1, 1, 1], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_6_5 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 4 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 2, 1, 1, 1], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_6_6 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 3 5 0, mkBlock 4 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- The cleared row for [3, 2, 1, 1, 1]. -/
@[expose] def row_8_6 : Row :=
  ⟨28, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_6_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_6_1), ([2, 2, 1, 1, 1, 1], entry_8_6_2), ([2, 2, 2, 1, 1], entry_8_6_3), ([3, 1, 1, 1, 1, 1], entry_8_6_5), ([3, 2, 1, 1, 1], entry_8_6_6)]⟩

/-- Character column for cycle type [3, 2, 1, 1, 1]. -/
@[expose] def chi_8_6 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1, 1], -2), ([2, 2, 1, 1, 1, 1], -1), ([2, 2, 2, 1, 1], -1), ([2, 2, 2, 2], -1), ([3, 2, 1, 1, 1], 2), ([3, 2, 2, 1], -1), ([3, 3, 1, 1], 2), ([4, 1, 1, 1, 1], 1), ([4, 2, 2], -2), ([4, 3, 1], 1), ([4, 4], 1), ([5, 1, 1, 1], -1), ([5, 2, 1], -2), ([5, 3], 1), ([6, 2], 1), ([7, 1], 2), ([8], 1)]

/-- Degree 8, row [3, 2, 2, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_7_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 2 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 2, 2, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_7_1 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 5⟩, ⟨0, 4, 3⟩, ⟨0, 5, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 5⟩, ⟨1, 3, 5⟩, ⟨1, 4, 3⟩, ⟨1, 5, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 2, 2, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_7_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨6, 0, 0, [mkBlock 3 6 0]⟩, ⟨6, 0, 1, [mkBlock 0 1 0]⟩, ⟨6, 1, 0, [mkBlock 3 4 0]⟩, ⟨6, 1, 1, [mkBlock 3 5 0]⟩, ⟨6, 1, 2, [mkBlock 0 1 0]⟩, ⟨6, 1, 3, [mkBlock 1 1 0]⟩]⟩

/-- Degree 8, row [3, 2, 2, 1], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_7_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨6, 0, 0, [mkBlock 1 2 0, mkBlock 3 6 0]⟩, ⟨6, 0, 2, [mkBlock 0 0 0, mkBlock 3 6 0]⟩, ⟨6, 1, 0, [mkBlock 2 3 0, mkBlock 3 5 0]⟩, ⟨6, 1, 1, [mkBlock 2 3 0, mkBlock 3 6 0]⟩, ⟨6, 1, 1, [mkBlock 2 3 0, mkBlock 3 5 0]⟩]⟩

/-- Degree 8, row [3, 2, 2, 1], column [2, 2, 2, 2]. -/
@[expose] def entry_8_7_4 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 2⟩, ⟨1, 4, 2⟩, ⟨1, 5, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 2, 2, 1], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_7_5 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 2⟩, ⟨1, 4, 2⟩, ⟨1, 5, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 2, 2, 1], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_7_6 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 2⟩, ⟨1, 4, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 2, 2, 1], column [3, 2, 2, 1]. -/
@[expose] def entry_8_7_7 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 2 4 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- The cleared row for [3, 2, 2, 1]. -/
@[expose] def row_8_7 : Row :=
  ⟨6, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_7_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_7_1), ([2, 2, 1, 1, 1, 1], entry_8_7_2), ([2, 2, 2, 1, 1], entry_8_7_3), ([2, 2, 2, 2], entry_8_7_4), ([3, 1, 1, 1, 1, 1], entry_8_7_5), ([3, 2, 1, 1, 1], entry_8_7_6), ([3, 2, 2, 1], entry_8_7_7)]⟩

/-- Character column for cycle type [3, 2, 2, 1]. -/
@[expose] def chi_8_7 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 2, 1, 1, 1, 1], 1), ([2, 2, 2, 1, 1], 1), ([2, 2, 2, 2], -1), ([3, 1, 1, 1, 1, 1], -2), ([3, 2, 2, 1], -1), ([3, 3, 2], 2), ([4, 1, 1, 1, 1], 1), ([4, 3, 1], -1), ([4, 4], -1), ([5, 1, 1, 1], 1), ([5, 3], 1), ([6, 1, 1], -2), ([6, 2], 1), ([8], 1)]

/-- Degree 8, row [3, 3, 1, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_8_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 1, 1⟩, ⟨0, 2, 3⟩, ⟨0, 3, 5⟩, ⟨0, 4, 6⟩, ⟨0, 5, 5⟩, ⟨0, 6, 3⟩, ⟨0, 7, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 5⟩, ⟨1, 3, 6⟩, ⟨1, 4, 5⟩, ⟨1, 5, 3⟩, ⟨1, 6, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 1, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_8_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 4⟩, ⟨0, 3, 3⟩, ⟨0, 4, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 3⟩, ⟨1, 4, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 1, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_8_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 3⟩, ⟨0, 3, 1⟩], [⟨149270, 0, 0, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0]⟩, ⟨149270, 0, 2, [mkBlock 0 0 1, mkBlock 3 6 0]⟩, ⟨149270, 1, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 3 6 0]⟩, ⟨298540, 1, 0, [mkBlock 0 0 0, mkBlock 2 3 0, mkBlock 3 6 0]⟩, ⟨149270, 1, 0, [mkBlock 1 2 1, mkBlock 3 6 0]⟩, ⟨149270, 0, 0, [mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 5 0]⟩, ⟨149270, 0, 2, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 3 6 0]⟩, ⟨149270, 0, 0, [mkBlock 0 0 1, mkBlock 3 6 0]⟩, ⟨298540, 2, 0, [mkBlock 1 1 0, mkBlock 2 3 0, mkBlock 2 3 0]⟩, ⟨149270, 2, 2, [mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 5 0]⟩, ⟨149270, 4, 4, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0]⟩]⟩

/-- Degree 8, row [3, 3, 1, 1], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_8_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 3⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 4⟩, ⟨1, 4, 3⟩, ⟨1, 5, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 3⟩, ⟨2, 4, 3⟩, ⟨2, 5, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 1, 1], column [2, 2, 2, 2]. -/
@[expose] def entry_8_8_4 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 1 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 2⟩, ⟨1, 4, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 1, 1], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_8_5 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 4⟩, ⟨0, 3, 3⟩, ⟨0, 4, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 3⟩, ⟨1, 4, 4⟩, ⟨1, 5, 3⟩, ⟨1, 6, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 1, 1], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_8_6 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 2⟩, ⟨1, 4, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 2⟩, ⟨2, 4, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 1, 1], column [3, 2, 2, 1]. -/
@[expose] def entry_8_8_7 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 2⟩, ⟨1, 4, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 1, 1], column [3, 3, 1, 1]. -/
@[expose] def entry_8_8_8 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 2⟩, ⟨1, 4, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- The cleared row for [3, 3, 1, 1]. -/
@[expose] def row_8_8 : Row :=
  ⟨447810, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_8_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_8_1), ([2, 2, 1, 1, 1, 1], entry_8_8_2), ([2, 2, 2, 1, 1], entry_8_8_3), ([2, 2, 2, 2], entry_8_8_4), ([3, 1, 1, 1, 1, 1], entry_8_8_5), ([3, 2, 1, 1, 1], entry_8_8_6), ([3, 2, 2, 1], entry_8_8_7), ([3, 3, 1, 1], entry_8_8_8)]⟩

/-- Character column for cycle type [3, 3, 1, 1]. -/
@[expose] def chi_8_8 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], 1), ([2, 2, 1, 1, 1, 1], -1), ([2, 2, 2, 1, 1], 1), ([2, 2, 2, 2], 2), ([3, 2, 1, 1, 1], -2), ([3, 2, 2, 1], 1), ([3, 3, 1, 1], -1), ([4, 1, 1, 1, 1], 2), ([4, 2, 2], -1), ([4, 3, 1], 1), ([4, 4], 2), ([5, 1, 1, 1], 2), ([5, 2, 1], -2), ([5, 3], 1), ([6, 2], -1), ([7, 1], 1), ([8], 1)]

/-- Degree 8, row [3, 3, 2], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_9_0 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 2 0], [⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 2⟩, ⟨0, 4, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 2], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_9_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 1 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 2], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_9_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, [mkBlock 2 5 0]⟩, ⟨1, 1, 0, [mkBlock 2 3 0]⟩, ⟨1, 1, 1, [mkBlock 2 5 0]⟩, ⟨1, 1, 1, [mkBlock 2 3 0]⟩, ⟨1, 2, 0, [mkBlock 2 3 0]⟩, ⟨1, 2, 1, [mkBlock 2 3 0]⟩]⟩

/-- Degree 8, row [3, 3, 2], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_9_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 0, mkBlock 1 1 0]⟩, ⟨1, 1, 0, [mkBlock 1 2 0, mkBlock 2 5 0]⟩, ⟨1, 1, 2, [mkBlock 0 0 1]⟩, ⟨1, 1, 0, [mkBlock 1 1 0, mkBlock 2 2 0]⟩, ⟨1, 2, 1, [mkBlock 0 0 0, mkBlock 2 3 0]⟩]⟩

/-- Degree 8, row [3, 3, 2], column [2, 2, 2, 2]. -/
@[expose] def entry_8_9_4 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 1], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 2], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_9_5 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 5 1], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 2], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_9_6 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 1], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 2], column [3, 2, 2, 1]. -/
@[expose] def entry_8_9_7 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 2 5 1], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 2], column [3, 3, 1, 1]. -/
@[expose] def entry_8_9_8 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 1], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [3, 3, 2], column [3, 3, 2]. -/
@[expose] def entry_8_9_9 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 1], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [3, 3, 2]. -/
@[expose] def row_8_9 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_9_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_9_1), ([2, 2, 1, 1, 1, 1], entry_8_9_2), ([2, 2, 2, 1, 1], entry_8_9_3), ([2, 2, 2, 2], entry_8_9_4), ([3, 1, 1, 1, 1, 1], entry_8_9_5), ([3, 2, 1, 1, 1], entry_8_9_6), ([3, 2, 2, 1], entry_8_9_7), ([3, 3, 1, 1], entry_8_9_8), ([3, 3, 2], entry_8_9_9)]⟩

/-- Character column for cycle type [3, 3, 2]. -/
@[expose] def chi_8_9 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1, 1], 1), ([2, 2, 1, 1, 1, 1], -1), ([2, 2, 2, 1, 1], -1), ([2, 2, 2, 2], 2), ([3, 2, 1, 1, 1], 2), ([3, 2, 2, 1], -1), ([3, 3, 1, 1], -1), ([4, 1, 1, 1, 1], -2), ([4, 2, 2], 1), ([4, 3, 1], 1), ([4, 4], -2), ([5, 1, 1, 1], 2), ([5, 2, 1], -2), ([5, 3], 1), ([6, 2], 1), ([7, 1], -1), ([8], 1)]

/-- Degree 8, row [4, 1, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_10_0 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 4⟩, ⟨0, 2, 9⟩, ⟨0, 3, 15⟩, ⟨0, 4, 20⟩, ⟨0, 5, 22⟩, ⟨0, 6, 20⟩, ⟨0, 7, 15⟩, ⟨0, 8, 9⟩, ⟨0, 9, 4⟩, ⟨0, 10, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 1, 1, 1, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_10_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 6 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 5⟩, ⟨1, 3, 6⟩, ⟨1, 4, 5⟩, ⟨1, 5, 3⟩, ⟨1, 6, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 3⟩, ⟨2, 2, 5⟩, ⟨2, 3, 6⟩, ⟨2, 4, 5⟩, ⟨2, 5, 3⟩, ⟨2, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 1, 1, 1, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_10_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 5⟩, ⟨1, 3, 6⟩, ⟨1, 4, 5⟩, ⟨1, 5, 3⟩, ⟨1, 6, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 3⟩, ⟨2, 2, 5⟩, ⟨2, 3, 6⟩, ⟨2, 4, 5⟩, ⟨2, 5, 3⟩, ⟨2, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 1, 1, 1, 1], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_10_3 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 8 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 1, 1, 1, 1], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_10_5 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 5⟩, ⟨1, 3, 6⟩, ⟨1, 4, 5⟩, ⟨1, 5, 3⟩, ⟨1, 6, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 3⟩, ⟨2, 2, 5⟩, ⟨2, 3, 6⟩, ⟨2, 4, 5⟩, ⟨2, 5, 3⟩, ⟨2, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 1, 1, 1, 1], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_10_6 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 8 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 5⟩, ⟨1, 3, 6⟩, ⟨1, 4, 5⟩, ⟨1, 5, 3⟩, ⟨1, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 1, 1, 1, 1], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_10_10 : Entry :=
  ⟨[mkBlock 0 3 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 4 8 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [4, 1, 1, 1, 1]. -/
@[expose] def row_8_10 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_10_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_10_1), ([2, 2, 1, 1, 1, 1], entry_8_10_2), ([2, 2, 2, 1, 1], entry_8_10_3), ([3, 1, 1, 1, 1, 1], entry_8_10_5), ([3, 2, 1, 1, 1], entry_8_10_6), ([4, 1, 1, 1, 1], entry_8_10_10)]⟩

/-- Character column for cycle type [4, 1, 1, 1, 1]. -/
@[expose] def chi_8_10 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1, 1], -3), ([2, 2, 1, 1, 1, 1], -2), ([2, 2, 2, 1, 1], 2), ([2, 2, 2, 2], 2), ([3, 1, 1, 1, 1, 1], -3), ([3, 2, 2, 1], 4), ([4, 1, 1, 1, 1], -1), ([4, 3, 1], -4), ([4, 4], -2), ([5, 1, 1, 1], 1), ([5, 3], -2), ([6, 1, 1], 3), ([6, 2], 2), ([7, 1], 3), ([8], 1)]

/-- Degree 8, row [4, 2, 1, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_11_0 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨3, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 1, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_11_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 4⟩, ⟨0, 3, 3⟩, ⟨0, 4, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 3⟩, ⟨1, 4, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 3⟩, ⟨2, 2, 4⟩, ⟨2, 3, 3⟩, ⟨2, 4, 1⟩], [⟨3, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 1, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_11_2 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨3, 0, 0, [mkBlock 0 0 1, mkBlock 3 5 0, mkBlock 3 5 0]⟩, ⟨3, 0, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 1 0, mkBlock 3 6 0]⟩, ⟨3, 0, 1, [mkBlock 0 0 1, mkBlock 1 1 0, mkBlock 3 6 0]⟩, ⟨3, 1, 0, [mkBlock 0 0 1, mkBlock 2 3 0, mkBlock 3 5 0]⟩, ⟨3, 1, 1, [mkBlock 0 1 1, mkBlock 1 1 0, mkBlock 3 6 0]⟩, ⟨3, 2, 0, [mkBlock 0 0 1, mkBlock 3 5 0, mkBlock 3 5 0]⟩, ⟨3, 2, 1, [mkBlock 0 0 1, mkBlock 2 3 0, mkBlock 3 5 0]⟩, ⟨3, 2, 1, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 1 0, mkBlock 3 6 0]⟩, ⟨3, 2, 2, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 1 0, mkBlock 3 6 0]⟩]⟩

/-- Degree 8, row [4, 2, 1, 1], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_11_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨3, 0, 0, [mkBlock 3 6 1]⟩, ⟨3, 0, 0, [mkBlock 1 1 0, mkBlock 3 7 0]⟩, ⟨3, 0, 1, [mkBlock 1 1 0, mkBlock 3 7 0]⟩, ⟨3, 1, 2, [mkBlock 0 0 0, mkBlock 3 7 0]⟩, ⟨3, 2, 0, [mkBlock 2 3 0, mkBlock 3 5 0]⟩, ⟨3, 2, 1, [mkBlock 2 3 0, mkBlock 3 7 0]⟩, ⟨3, 2, 1, [mkBlock 2 4 0, mkBlock 3 5 0]⟩]⟩

/-- Degree 8, row [4, 2, 1, 1], column [2, 2, 2, 2]. -/
@[expose] def entry_8_11_4 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0, mkBlock 3 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩], [⟨3, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 1, 1], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_11_5 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 3⟩, ⟨1, 3, 3⟩, ⟨1, 4, 2⟩, ⟨1, 5, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 3⟩, ⟨2, 3, 3⟩, ⟨2, 4, 2⟩, ⟨2, 5, 1⟩, ⟨3, 2, 1⟩, ⟨3, 3, 2⟩, ⟨3, 4, 2⟩, ⟨3, 5, 1⟩], [⟨3, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 1, 1], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_11_6 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 1, 2, [mkBlock 0 1 0, mkBlock 1 4 0, mkBlock 3 6 0]⟩, ⟨1, 0, 0, [mkBlock 0 0 0, mkBlock 1 3 0, mkBlock 3 7 0]⟩, ⟨1, 0, 1, [mkBlock 0 2 0, mkBlock 1 1 0, mkBlock 3 7 0]⟩, ⟨1, 0, 0, [mkBlock 1 2 0, mkBlock 2 5 0, mkBlock 3 7 0]⟩, ⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 1 4 0, mkBlock 3 6 0]⟩, ⟨1, 1, 0, [mkBlock 1 3 0, mkBlock 2 4 0, mkBlock 3 5 0]⟩, ⟨1, 0, 2, [mkBlock 0 0 0, mkBlock 1 3 0, mkBlock 3 7 0]⟩, ⟨1, 0, 0, [mkBlock 1 4 0, mkBlock 1 4 0, mkBlock 2 3 0]⟩, ⟨1, 1, 2, [mkBlock 1 4 0, mkBlock 1 4 0, mkBlock 2 3 0]⟩, ⟨1, 0, 0, [mkBlock 0 0 0, mkBlock 3 6 0, mkBlock 3 6 0]⟩, ⟨2, 0, 1, [mkBlock 0 0 0, mkBlock 1 3 0, mkBlock 3 7 0]⟩]⟩

/-- Degree 8, row [4, 2, 1, 1], column [3, 2, 2, 1]. -/
@[expose] def entry_8_11_7 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 4 0, mkBlock 3 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨3, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 1, 1], column [3, 3, 1, 1]. -/
@[expose] def entry_8_11_8 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0, mkBlock 3 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨3, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 1, 1], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_11_10 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 2⟩, ⟨1, 3, 2⟩, ⟨1, 4, 1⟩], [⟨3, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 1, 1], column [4, 2, 1, 1]. -/
@[expose] def entry_8_11_11 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0, mkBlock 3 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨3, 0, 0, []⟩]⟩

/-- The cleared row for [4, 2, 1, 1]. -/
@[expose] def row_8_11 : Row :=
  ⟨3, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_11_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_11_1), ([2, 2, 1, 1, 1, 1], entry_8_11_2), ([2, 2, 2, 1, 1], entry_8_11_3), ([2, 2, 2, 2], entry_8_11_4), ([3, 1, 1, 1, 1, 1], entry_8_11_5), ([3, 2, 1, 1, 1], entry_8_11_6), ([3, 2, 2, 1], entry_8_11_7), ([3, 3, 1, 1], entry_8_11_8), ([4, 1, 1, 1, 1], entry_8_11_10), ([4, 2, 1, 1], entry_8_11_11)]⟩

/-- Character column for cycle type [4, 2, 1, 1]. -/
@[expose] def chi_8_11 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], 1), ([3, 1, 1, 1, 1, 1], -1), ([3, 3, 2], -2), ([4, 1, 1, 1, 1], -1), ([4, 2, 1, 1], 2), ([5, 1, 1, 1], -1), ([6, 1, 1], -1), ([7, 1], 1), ([8], 1)]

/-- Degree 8, row [4, 2, 2], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_12_0 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 2 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 2], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_12_1 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 2], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_12_2 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨447810, 0, 0, [mkBlock 0 0 1, mkBlock 2 5 0]⟩, ⟨447810, 0, 1, [mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨447810, 1, 0, [mkBlock 0 0 1, mkBlock 2 5 0]⟩, ⟨447810, 1, 0, [mkBlock 0 0 0, mkBlock 1 1 0, mkBlock 2 5 0]⟩, ⟨447810, 1, 0, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨447810, 1, 2, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨447810, 1, 1, [mkBlock 0 0 1, mkBlock 2 4 0]⟩, ⟨447810, 2, 1, [mkBlock 0 0 1, mkBlock 2 4 0]⟩]⟩

/-- Degree 8, row [4, 2, 2], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_12_3 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨429180, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 3 0, mkBlock 2 5 1]⟩, ⟨197010, 1, 0, [mkBlock 0 0 1, mkBlock 1 2 0, mkBlock 2 4 0, mkBlock 2 4 0]⟩, ⟨164925, 0, 0, [mkBlock 0 0 1, mkBlock 1 3 0, mkBlock 2 5 0, mkBlock 2 5 0]⟩, ⟨82155, 0, 1, [mkBlock 0 0 1, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 1 3 0]⟩, ⟨321525, 1, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 2 4 0, mkBlock 2 4 0]⟩, ⟨217590, 2, 1, [mkBlock 0 1 2, mkBlock 2 4 0, mkBlock 2 4 0]⟩, ⟨56940, 0, 1, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 2 6 0]⟩, ⟨82155, 2, 1, [mkBlock 0 0 1, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 1 3 0]⟩, ⟨124515, 1, 1, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 2 4 0, mkBlock 2 4 0]⟩, ⟨11220, 0, 1, [mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 1 3 0, mkBlock 2 6 0]⟩, ⟨87930, 0, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 1 0, mkBlock 2 6 0]⟩, ⟨5490, 0, 1, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨14460, 1, 0, [mkBlock 0 0 1, mkBlock 1 2 0, mkBlock 2 5 0, mkBlock 2 2 0]⟩, ⟨20580, 1, 0, [mkBlock 0 1 2, mkBlock 2 4 0, mkBlock 2 4 0]⟩, ⟨45735, 2, 3, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨125775, 1, 0, [mkBlock 0 0 1, mkBlock 1 2 0, mkBlock 2 5 1]⟩, ⟨5490, 2, 3, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨2325, 2, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0]⟩, ⟨101655, 0, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 1 2 0]⟩, ⟨87930, 0, 2, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 1 0, mkBlock 2 6 0]⟩, ⟨288480, 0, 0, [mkBlock 0 0 1, mkBlock 1 3 0, mkBlock 2 6 0, mkBlock 2 4 0]⟩, ⟨5595, 0, 1, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨45735, 0, 2, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨56940, 0, 2, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 2 6 0]⟩, ⟨2790, 0, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 2 4 0]⟩, ⟨12465, 2, 1, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 2 4 0]⟩, ⟨4530, 2, 2, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨5085, 2, 2, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 1 0, mkBlock 2 4 0]⟩, ⟨10575, 3, 2, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0]⟩, ⟨2790, 3, 3, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 2 4 0]⟩, ⟨17115, 4, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 6 0]⟩, ⟨4020, 0, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 3 1]⟩, ⟨4530, 0, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨101655, 4, 3, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 1 2 0]⟩, ⟨2325, 1, 5, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0]⟩, ⟨17115, 0, 3, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 6 0]⟩, ⟨4020, 4, 3, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 3 1]⟩, ⟨2160, 0, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 2 4 0]⟩, ⟨2160, 4, 3, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 2 4 0]⟩, ⟨1695, 1, 5, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨5085, 0, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 1 0, mkBlock 2 4 0]⟩, ⟨3390, 0, 2, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 1 2 0]⟩, ⟨1695, 2, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨3390, 5, 1, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 1 2 0]⟩, ⟨5595, 7, 4, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0]⟩]⟩

/-- Degree 8, row [4, 2, 2], column [2, 2, 2, 2]. -/
@[expose] def entry_8_12_4 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨447810, 0, 1, [mkBlock 0 0 1, mkBlock 2 6 0]⟩, ⟨89562, 1, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 2 6 0]⟩, ⟨179124, 1, 0, [mkBlock 0 1 0, mkBlock 2 6 0, mkBlock 2 4 0]⟩, ⟨89562, 2, 0, [mkBlock 0 2 0, mkBlock 2 3 1]⟩, ⟨179124, 2, 2, [mkBlock 0 0 1, mkBlock 2 4 0]⟩, ⟨89562, 0, 2, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 1 2 0]⟩, ⟨179124, 0, 0, [mkBlock 0 0 1, mkBlock 2 4 0]⟩, ⟨89562, 0, 2, [mkBlock 0 0 1, mkBlock 2 6 0]⟩, ⟨89562, 1, 0, [mkBlock 0 2 0, mkBlock 2 5 1]⟩, ⟨89562, 2, 0, [mkBlock 0 0 0, mkBlock 2 4 1]⟩, ⟨89562, 0, 2, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 2 6 0]⟩, ⟨89562, 0, 0, [mkBlock 0 0 1, mkBlock 2 6 0]⟩, ⟨89562, 1, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0]⟩, ⟨89562, 2, 4, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0]⟩, ⟨89562, 4, 1, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 1 2 0]⟩]⟩

/-- Degree 8, row [4, 2, 2], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_12_5 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 5 1], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 2], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_12_6 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 5 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 4⟩, ⟨1, 2, 2⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 2], column [3, 2, 2, 1]. -/
@[expose] def entry_8_12_7 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 2⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 2], column [3, 3, 1, 1]. -/
@[expose] def entry_8_12_8 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 2], column [3, 3, 2]. -/
@[expose] def entry_8_12_9 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 2], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_12_10 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 2], column [4, 2, 1, 1]. -/
@[expose] def entry_8_12_11 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 2, 2], column [4, 2, 2]. -/
@[expose] def entry_8_12_12 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 1⟩], [⟨447810, 0, 0, []⟩]⟩

/-- The cleared row for [4, 2, 2]. -/
@[expose] def row_8_12 : Row :=
  ⟨447810, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_12_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_12_1), ([2, 2, 1, 1, 1, 1], entry_8_12_2), ([2, 2, 2, 1, 1], entry_8_12_3), ([2, 2, 2, 2], entry_8_12_4), ([3, 1, 1, 1, 1, 1], entry_8_12_5), ([3, 2, 1, 1, 1], entry_8_12_6), ([3, 2, 2, 1], entry_8_12_7), ([3, 3, 1, 1], entry_8_12_8), ([3, 3, 2], entry_8_12_9), ([4, 1, 1, 1, 1], entry_8_12_10), ([4, 2, 1, 1], entry_8_12_11), ([4, 2, 2], entry_8_12_12)]⟩

/-- Character column for cycle type [4, 2, 2]. -/
@[expose] def chi_8_12 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1, 1], 1), ([2, 2, 1, 1, 1, 1], -2), ([2, 2, 2, 1, 1], 2), ([2, 2, 2, 2], -2), ([3, 1, 1, 1, 1, 1], 1), ([4, 1, 1, 1, 1], -1), ([4, 4], 2), ([5, 1, 1, 1], 1), ([5, 3], -2), ([6, 1, 1], -1), ([6, 2], 2), ([7, 1], -1), ([8], 1)]

/-- Degree 8, row [4, 3, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_13_0 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 2⟩, ⟨0, 4, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 3, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_13_1 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩], [⟨6, 0, 0, [mkBlock 0 0 2]⟩, ⟨12, 0, 1, [mkBlock 0 0 2]⟩, ⟨6, 0, 2, [mkBlock 0 0 2]⟩, ⟨6, 1, 0, [mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨6, 1, 1, [mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨6, 1, 2, [mkBlock 0 0 2]⟩, ⟨6, 1, 1, [mkBlock 0 0 2]⟩, ⟨6, 2, 0, [mkBlock 0 0 1, mkBlock 1 0 0]⟩, ⟨6, 2, 1, [mkBlock 0 0 1, mkBlock 1 0 0]⟩]⟩

/-- Degree 8, row [4, 3, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_13_2 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨6, 0, 1, [mkBlock 0 0 1]⟩, ⟨6, 1, 0, [mkBlock 1 3 0, mkBlock 2 5 0]⟩, ⟨6, 1, 0, [mkBlock 0 0 0, mkBlock 2 3 0]⟩, ⟨6, 1, 0, [mkBlock 1 0 0, mkBlock 2 3 0]⟩, ⟨6, 1, 0, [mkBlock 0 0 0, mkBlock 1 2 0]⟩, ⟨6, 2, 1, [mkBlock 1 2 0, mkBlock 1 0 0]⟩, ⟨6, 2, 0, [mkBlock 1 1 0, mkBlock 1 1 0]⟩, ⟨6, 3, 2, [mkBlock 0 0 0, mkBlock 1 2 0]⟩, ⟨6, 3, 2, [mkBlock 0 0 0, mkBlock 1 1 0]⟩]⟩

/-- Degree 8, row [4, 3, 1], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_13_3 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨6, 0, 0, [mkBlock 0 0 0, mkBlock 2 5 0]⟩, ⟨6, 1, 0, [mkBlock 0 0 0, mkBlock 2 5 0]⟩, ⟨6, 1, 0, [mkBlock 1 0 0, mkBlock 2 5 0]⟩, ⟨6, 1, 0, [mkBlock 0 1 0, mkBlock 1 1 0]⟩, ⟨6, 2, 0, [mkBlock 1 0 0, mkBlock 2 3 0]⟩, ⟨6, 2, 1, [mkBlock 0 0 0, mkBlock 2 6 0]⟩, ⟨6, 3, 1, [mkBlock 0 1 0, mkBlock 1 2 0]⟩, ⟨6, 3, 1, [mkBlock 0 0 0, mkBlock 2 4 0]⟩, ⟨6, 4, 2, [mkBlock 0 1 0, mkBlock 1 1 0]⟩]⟩

/-- Degree 8, row [4, 3, 1], column [2, 2, 2, 2]. -/
@[expose] def entry_8_13_4 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨2, 0, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨2, 1, 0, [mkBlock 0 0 1, mkBlock 2 6 0]⟩, ⟨2, 1, 1, [mkBlock 0 2 1, mkBlock 0 1 0]⟩, ⟨2, 2, 1, [mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨2, 0, 1, [mkBlock 0 0 1, mkBlock 1 4 0]⟩, ⟨2, 0, 0, [mkBlock 0 1 1, mkBlock 0 0 0]⟩, ⟨2, 0, 2, [mkBlock 0 2 1, mkBlock 1 4 0]⟩, ⟨2, 0, 1, [mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨4, 1, 1, [mkBlock 0 0 1, mkBlock 2 5 0]⟩, ⟨2, 2, 0, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨2, 3, 2, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨2, 3, 2, [mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨2, 1, 1, [mkBlock 0 0 1, mkBlock 1 4 0]⟩, ⟨2, 1, 0, [mkBlock 0 0 1, mkBlock 2 5 0]⟩, ⟨2, 4, 0, [mkBlock 0 2 1, mkBlock 1 4 0]⟩, ⟨2, 4, 1, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨2, 3, 2, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨2, 5, 2, [mkBlock 0 2 1, mkBlock 0 1 0]⟩, ⟨2, 5, 3, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨2, 5, 3, [mkBlock 0 1 1, mkBlock 0 0 0]⟩]⟩

/-- Degree 8, row [4, 3, 1], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_13_5 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 3, 1], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_13_6 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨6, 0, 0, [mkBlock 2 6 0]⟩, ⟨6, 1, 0, [mkBlock 2 6 0]⟩, ⟨6, 1, 1, [mkBlock 2 6 0]⟩, ⟨6, 2, 0, [mkBlock 2 4 0]⟩, ⟨6, 2, 1, [mkBlock 2 4 0]⟩, ⟨6, 2, 1, [mkBlock 2 6 0]⟩]⟩

/-- Degree 8, row [4, 3, 1], column [3, 2, 2, 1]. -/
@[expose] def entry_8_13_7 : Entry :=
  ⟨[mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩], [⟨6, 0, 0, [mkBlock 1 4 0, mkBlock 2 5 0]⟩, ⟨6, 0, 1, [mkBlock 1 4 0, mkBlock 2 6 0]⟩, ⟨12, 1, 0, [mkBlock 1 3 0, mkBlock 2 6 0]⟩, ⟨6, 1, 1, [mkBlock 1 4 0, mkBlock 2 6 0]⟩, ⟨6, 1, 1, [mkBlock 0 1 0, mkBlock 2 6 0]⟩, ⟨3, 2, 0, [mkBlock 2 5 0, mkBlock 2 5 0]⟩, ⟨6, 2, 1, [mkBlock 0 2 0, mkBlock 2 6 0]⟩, ⟨3, 0, 0, [mkBlock 2 6 1]⟩, ⟨3, 2, 1, [mkBlock 1 3 0, mkBlock 2 5 0]⟩, ⟨3, 2, 0, [mkBlock 2 4 0, mkBlock 2 4 0]⟩, ⟨3, 0, 0, [mkBlock 2 6 0, mkBlock 2 6 0]⟩, ⟨3, 2, 1, [mkBlock 1 2 0, mkBlock 2 5 0]⟩]⟩

/-- Degree 8, row [4, 3, 1], column [3, 3, 1, 1]. -/
@[expose] def entry_8_13_8 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨3, 0, 0, [mkBlock 1 4 1]⟩, ⟨3, 1, 0, [mkBlock 0 0 0, mkBlock 1 2 0]⟩, ⟨3, 2, 1, [mkBlock 1 3 0, mkBlock 1 3 0]⟩, ⟨3, 1, 0, [mkBlock 1 4 0, mkBlock 2 5 0]⟩, ⟨3, 0, 0, [mkBlock 0 2 0, mkBlock 2 5 0]⟩, ⟨3, 1, 1, [mkBlock 0 1 1]⟩, ⟨3, 2, 0, [mkBlock 1 3 0, mkBlock 2 3 0]⟩, ⟨3, 1, 0, [mkBlock 1 3 0, mkBlock 2 6 0]⟩, ⟨3, 3, 2, [mkBlock 0 0 0, mkBlock 1 2 0]⟩, ⟨3, 4, 2, [mkBlock 0 1 0, mkBlock 1 2 0]⟩]⟩

/-- Degree 8, row [4, 3, 1], column [3, 3, 2]. -/
@[expose] def entry_8_13_9 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 1, 2⟩, ⟨2, 2, 2⟩, ⟨3, 2, 2⟩, ⟨3, 3, 1⟩, ⟨4, 3, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 3, 1], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_13_10 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨3, 3, 1⟩, ⟨3, 4, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 3, 1], column [4, 2, 1, 1]. -/
@[expose] def entry_8_13_11 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 1, 2⟩, ⟨2, 2, 2⟩, ⟨3, 2, 2⟩, ⟨3, 3, 1⟩, ⟨4, 3, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 3, 1], column [4, 2, 2]. -/
@[expose] def entry_8_13_12 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 1, 3⟩, ⟨2, 2, 4⟩, ⟨3, 3, 3⟩, ⟨4, 4, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 3, 1], column [4, 3, 1]. -/
@[expose] def entry_8_13_13 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 0 2 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 1, 3⟩, ⟨2, 2, 4⟩, ⟨3, 3, 3⟩, ⟨4, 4, 1⟩], [⟨6, 0, 0, []⟩]⟩

/-- The cleared row for [4, 3, 1]. -/
@[expose] def row_8_13 : Row :=
  ⟨6, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_13_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_13_1), ([2, 2, 1, 1, 1, 1], entry_8_13_2), ([2, 2, 2, 1, 1], entry_8_13_3), ([2, 2, 2, 2], entry_8_13_4), ([3, 1, 1, 1, 1, 1], entry_8_13_5), ([3, 2, 1, 1, 1], entry_8_13_6), ([3, 2, 2, 1], entry_8_13_7), ([3, 3, 1, 1], entry_8_13_8), ([3, 3, 2], entry_8_13_9), ([4, 1, 1, 1, 1], entry_8_13_10), ([4, 2, 1, 1], entry_8_13_11), ([4, 2, 2], entry_8_13_12), ([4, 3, 1], entry_8_13_13)]⟩

/-- Character column for cycle type [4, 3, 1]. -/
@[expose] def chi_8_13 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], -1), ([2, 2, 1, 1, 1, 1], 1), ([2, 2, 2, 1, 1], -1), ([2, 2, 2, 2], -1), ([3, 2, 2, 1], 1), ([4, 1, 1, 1, 1], -1), ([4, 3, 1], -1), ([4, 4], 1), ([5, 1, 1, 1], 1), ([5, 3], 1), ([6, 2], -1), ([8], 1)]

/-- Degree 8, row [4, 4], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_14_0 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨2, 0, 1, [mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨2, 1, 0, [mkBlock 0 0 1]⟩]⟩

/-- Degree 8, row [4, 4], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_14_1 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 1, mkBlock 1 3 0, mkBlock 1 1 0], [⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 4], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_14_2 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 1 0], [⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 4⟩, ⟨3, 2, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 2⟩, ⟨4, 2, 1⟩, ⟨5, 0, 1⟩, ⟨5, 1, 2⟩, ⟨5, 2, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 4], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_14_3 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0], [⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 4⟩, ⟨3, 2, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 2⟩, ⟨4, 2, 1⟩, ⟨5, 0, 1⟩, ⟨5, 1, 2⟩, ⟨5, 2, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 4], column [2, 2, 2, 2]. -/
@[expose] def entry_8_14_4 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 1 3 0], [⟨0, 0, 1⟩], [⟨2, 0, 2, [mkBlock 0 4 0, mkBlock 0 4 0]⟩, ⟨2, 0, 1, [mkBlock 0 0 1]⟩, ⟨2, 1, 1, [mkBlock 0 4 0, mkBlock 0 4 0]⟩, ⟨2, 1, 1, [mkBlock 0 0 1]⟩, ⟨2, 1, 0, [mkBlock 1 0 1]⟩, ⟨2, 2, 0, [mkBlock 0 3 0, mkBlock 0 3 0]⟩, ⟨2, 1, 2, [mkBlock 0 4 0, mkBlock 0 4 0]⟩, ⟨2, 2, 2, [mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨2, 2, 1, [mkBlock 0 0 1]⟩, ⟨2, 2, 1, [mkBlock 1 0 1]⟩, ⟨2, 2, 1, [mkBlock 0 4 0, mkBlock 0 4 0]⟩, ⟨2, 1, 0, [mkBlock 0 0 1]⟩, ⟨2, 2, 3, [mkBlock 0 3 0, mkBlock 0 3 0]⟩, ⟨2, 3, 2, [mkBlock 0 0 1]⟩, ⟨2, 4, 2, [mkBlock 0 0 1]⟩, ⟨2, 4, 3, [mkBlock 0 0 1]⟩, ⟨2, 5, 2, [mkBlock 0 0 1]⟩, ⟨2, 6, 1, [mkBlock 0 1 0, mkBlock 0 1 0]⟩]⟩

/-- Degree 8, row [4, 4], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_14_5 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 1, 1⟩, ⟨3, 2, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 4], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_14_6 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 5⟩, ⟨2, 2, 4⟩, ⟨2, 3, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 6⟩, ⟨3, 2, 6⟩, ⟨3, 3, 2⟩, ⟨4, 0, 2⟩, ⟨4, 1, 6⟩, ⟨4, 2, 6⟩, ⟨4, 3, 2⟩, ⟨5, 0, 1⟩, ⟨5, 1, 4⟩, ⟨5, 2, 5⟩, ⟨5, 3, 2⟩, ⟨6, 1, 1⟩, ⟨6, 2, 2⟩, ⟨6, 3, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 4], column [3, 2, 2, 1]. -/
@[expose] def entry_8_14_7 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨2, 0, 0, [mkBlock 0 0 1]⟩, ⟨2, 1, 0, [mkBlock 0 0 1]⟩, ⟨2, 1, 0, [mkBlock 0 0 0, mkBlock 1 0 0]⟩, ⟨1, 2, 0, [mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨1, 2, 0, [mkBlock 0 2 0, mkBlock 1 4 0]⟩, ⟨1, 2, 0, [mkBlock 0 0 1]⟩, ⟨3, 2, 0, [mkBlock 0 0 0, mkBlock 1 0 0]⟩, ⟨2, 3, 0, [mkBlock 0 0 0, mkBlock 1 0 0]⟩, ⟨1, 2, 1, [mkBlock 0 0 1]⟩, ⟨2, 4, 1, [mkBlock 0 0 1]⟩, ⟨2, 3, 1, [mkBlock 0 0 1]⟩, ⟨1, 5, 1, [mkBlock 0 1 0, mkBlock 0 1 0]⟩]⟩

/-- Degree 8, row [4, 4], column [3, 3, 1, 1]. -/
@[expose] def entry_8_14_8 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0], [⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 3⟩, ⟨3, 2, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 3⟩, ⟨4, 2, 2⟩, ⟨5, 0, 1⟩, ⟨5, 1, 2⟩, ⟨5, 2, 1⟩, ⟨6, 1, 1⟩, ⟨6, 2, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 4], column [3, 3, 2]. -/
@[expose] def entry_8_14_9 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 2 1, mkBlock 1 5 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 1, 1⟩, ⟨3, 2, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 4], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_14_10 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 0, mkBlock 1 5 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 4], column [4, 2, 1, 1]. -/
@[expose] def entry_8_14_11 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 2 1, mkBlock 1 5 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 1, 1⟩, ⟨3, 2, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 4], column [4, 2, 2]. -/
@[expose] def entry_8_14_12 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 5 0, mkBlock 1 3 0], [⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 1, 1⟩, ⟨2, 2, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 1, 1⟩, ⟨4, 2, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 4], column [4, 3, 1]. -/
@[expose] def entry_8_14_13 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 2 1, mkBlock 1 5 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 1, 1⟩, ⟨3, 2, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- Degree 8, row [4, 4], column [4, 4]. -/
@[expose] def entry_8_14_14 : Entry :=
  ⟨[mkBlock 0 4 3, mkBlock 0 2 1, mkBlock 1 5 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩], [⟨2, 0, 0, []⟩]⟩

/-- The cleared row for [4, 4]. -/
@[expose] def row_8_14 : Row :=
  ⟨2, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_14_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_14_1), ([2, 2, 1, 1, 1, 1], entry_8_14_2), ([2, 2, 2, 1, 1], entry_8_14_3), ([2, 2, 2, 2], entry_8_14_4), ([3, 1, 1, 1, 1, 1], entry_8_14_5), ([3, 2, 1, 1, 1], entry_8_14_6), ([3, 2, 2, 1], entry_8_14_7), ([3, 3, 1, 1], entry_8_14_8), ([3, 3, 2], entry_8_14_9), ([4, 1, 1, 1, 1], entry_8_14_10), ([4, 2, 1, 1], entry_8_14_11), ([4, 2, 2], entry_8_14_12), ([4, 3, 1], entry_8_14_13), ([4, 4], entry_8_14_14)]⟩

/-- Character column for cycle type [4, 4]. -/
@[expose] def chi_8_14 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], -1), ([2, 2, 2, 2], 2), ([3, 1, 1, 1, 1, 1], 1), ([3, 2, 2, 1], -2), ([3, 3, 2], 2), ([4, 1, 1, 1, 1], -1), ([4, 2, 1, 1], 2), ([4, 3, 1], -2), ([4, 4], 2), ([5, 1, 1, 1], -1), ([6, 1, 1], 1), ([7, 1], -1), ([8], 1)]

/-- Degree 8, row [5, 1, 1, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_15_0 : Entry :=
  ⟨[mkBlock 0 1 4, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 3⟩, ⟨0, 2, 5⟩, ⟨0, 3, 6⟩, ⟨0, 4, 5⟩, ⟨0, 5, 3⟩, ⟨0, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 1, 1, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_15_1 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 2⟩, ⟨3, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 1, 1, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_15_2 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 3⟩, ⟨1, 3, 3⟩, ⟨1, 4, 2⟩, ⟨1, 5, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 4⟩, ⟨2, 2, 5⟩, ⟨2, 3, 4⟩, ⟨2, 4, 2⟩, ⟨2, 5, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 4⟩, ⟨3, 3, 5⟩, ⟨3, 4, 4⟩, ⟨3, 5, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 2⟩, ⟨4, 2, 3⟩, ⟨4, 3, 3⟩, ⟨4, 4, 2⟩, ⟨4, 5, 1⟩, ⟨5, 2, 1⟩, ⟨5, 3, 2⟩, ⟨5, 4, 2⟩, ⟨5, 5, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 1, 1, 1], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_15_3 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 2⟩, ⟨3, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 1, 1, 1], column [2, 2, 2, 2]. -/
@[expose] def entry_8_15_4 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 2⟩, ⟨1, 3, 2⟩, ⟨1, 4, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 2⟩, ⟨2, 4, 2⟩, ⟨2, 5, 1⟩, ⟨3, 3, 1⟩, ⟨3, 4, 2⟩, ⟨3, 5, 2⟩, ⟨3, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 1, 1, 1], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_15_5 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 3⟩, ⟨1, 3, 3⟩, ⟨1, 4, 2⟩, ⟨1, 5, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 4⟩, ⟨2, 2, 5⟩, ⟨2, 3, 4⟩, ⟨2, 4, 2⟩, ⟨2, 5, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 4⟩, ⟨3, 3, 5⟩, ⟨3, 4, 4⟩, ⟨3, 5, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 2⟩, ⟨4, 2, 3⟩, ⟨4, 3, 3⟩, ⟨4, 4, 2⟩, ⟨4, 5, 1⟩, ⟨5, 2, 1⟩, ⟨5, 3, 2⟩, ⟨5, 4, 2⟩, ⟨5, 5, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 1, 1, 1], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_15_6 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 4⟩, ⟨1, 2, 4⟩, ⟨1, 3, 2⟩, ⟨2, 0, 2⟩, ⟨2, 1, 4⟩, ⟨2, 2, 4⟩, ⟨2, 3, 2⟩, ⟨3, 0, 2⟩, ⟨3, 1, 4⟩, ⟨3, 2, 4⟩, ⟨3, 3, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 2⟩, ⟨4, 2, 2⟩, ⟨4, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 1, 1, 1], column [3, 2, 2, 1]. -/
@[expose] def entry_8_15_7 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 3⟩, ⟨1, 4, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 3⟩, ⟨2, 2, 5⟩, ⟨2, 3, 5⟩, ⟨2, 4, 3⟩, ⟨2, 5, 1⟩, ⟨3, 1, 1⟩, ⟨3, 2, 3⟩, ⟨3, 3, 5⟩, ⟨3, 4, 5⟩, ⟨3, 5, 3⟩, ⟨3, 6, 1⟩, ⟨4, 2, 1⟩, ⟨4, 3, 3⟩, ⟨4, 4, 4⟩, ⟨4, 5, 3⟩, ⟨4, 6, 1⟩, ⟨5, 3, 1⟩, ⟨5, 4, 2⟩, ⟨5, 5, 2⟩, ⟨5, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 1, 1, 1], column [3, 3, 1, 1]. -/
@[expose] def entry_8_15_8 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩, ⟨2, 1, 1⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨2, 4, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 3⟩, ⟨3, 3, 3⟩, ⟨3, 4, 2⟩, ⟨3, 5, 1⟩, ⟨4, 1, 1⟩, ⟨4, 2, 2⟩, ⟨4, 3, 3⟩, ⟨4, 4, 3⟩, ⟨4, 5, 2⟩, ⟨4, 6, 1⟩, ⟨5, 2, 1⟩, ⟨5, 3, 2⟩, ⟨5, 4, 2⟩, ⟨5, 5, 1⟩, ⟨6, 3, 1⟩, ⟨6, 4, 2⟩, ⟨6, 5, 2⟩, ⟨6, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 1, 1, 1], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_15_10 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 3 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 2⟩, ⟨3, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 1, 1, 1], column [4, 2, 1, 1]. -/
@[expose] def entry_8_15_11 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 4⟩, ⟨1, 3, 3⟩, ⟨1, 4, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 3⟩, ⟨2, 2, 5⟩, ⟨2, 3, 5⟩, ⟨2, 4, 3⟩, ⟨2, 5, 1⟩, ⟨3, 1, 1⟩, ⟨3, 2, 3⟩, ⟨3, 3, 5⟩, ⟨3, 4, 5⟩, ⟨3, 5, 3⟩, ⟨3, 6, 1⟩, ⟨4, 2, 1⟩, ⟨4, 3, 3⟩, ⟨4, 4, 4⟩, ⟨4, 5, 3⟩, ⟨4, 6, 1⟩, ⟨5, 3, 1⟩, ⟨5, 4, 2⟩, ⟨5, 5, 2⟩, ⟨5, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 1, 1, 1], column [5, 1, 1, 1]. -/
@[expose] def entry_8_15_15 : Entry :=
  ⟨[mkBlock 0 4 3, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 2⟩, ⟨1, 3, 2⟩, ⟨1, 4, 1⟩, ⟨2, 2, 1⟩, ⟨2, 3, 2⟩, ⟨2, 4, 2⟩, ⟨2, 5, 1⟩, ⟨3, 3, 1⟩, ⟨3, 4, 2⟩, ⟨3, 5, 2⟩, ⟨3, 6, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [5, 1, 1, 1]. -/
@[expose] def row_8_15 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_15_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_15_1), ([2, 2, 1, 1, 1, 1], entry_8_15_2), ([2, 2, 2, 1, 1], entry_8_15_3), ([2, 2, 2, 2], entry_8_15_4), ([3, 1, 1, 1, 1, 1], entry_8_15_5), ([3, 2, 1, 1, 1], entry_8_15_6), ([3, 2, 2, 1], entry_8_15_7), ([3, 3, 1, 1], entry_8_15_8), ([4, 1, 1, 1, 1], entry_8_15_10), ([4, 2, 1, 1], entry_8_15_11), ([5, 1, 1, 1], entry_8_15_15)]⟩

/-- Character column for cycle type [5, 1, 1, 1]. -/
@[expose] def chi_8_15 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], 2), ([2, 2, 2, 1, 1], -2), ([2, 2, 2, 2], -1), ([3, 1, 1, 1, 1, 1], 1), ([3, 2, 1, 1, 1], -1), ([3, 3, 1, 1], 1), ([3, 3, 2], 2), ([4, 2, 2], 1), ([4, 4], -1), ([5, 2, 1], -1), ([5, 3], -2), ([6, 1, 1], 1), ([7, 1], 2), ([8], 1)]

/-- Degree 8, row [5, 2, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_16_0 : Entry :=
  ⟨[mkBlock 0 1 4, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 2, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_16_1 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 2, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_16_2 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨28, 0, 0, [mkBlock 0 0 2]⟩, ⟨56, 1, 0, [mkBlock 0 0 2]⟩, ⟨28, 1, 1, [mkBlock 0 0 2]⟩, ⟨28, 1, 2, [mkBlock 0 0 2]⟩, ⟨28, 1, 0, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨28, 2, 0, [mkBlock 0 0 2]⟩, ⟨28, 2, 0, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨28, 2, 2, [mkBlock 0 0 2]⟩, ⟨28, 3, 0, [mkBlock 0 0 2]⟩, ⟨56, 3, 1, [mkBlock 0 0 2]⟩, ⟨56, 3, 2, [mkBlock 0 0 2]⟩, ⟨28, 4, 1, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨28, 4, 2, [mkBlock 0 0 2]⟩, ⟨28, 5, 1, [mkBlock 0 0 1, mkBlock 1 2 0]⟩]⟩

/-- Degree 8, row [5, 2, 1], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_16_3 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨28, 0, 0, [mkBlock 1 5 0]⟩, ⟨56, 1, 0, [mkBlock 2 6 0]⟩, ⟨28, 1, 1, [mkBlock 2 5 0]⟩, ⟨56, 2, 0, [mkBlock 2 4 0]⟩, ⟨56, 2, 1, [mkBlock 2 7 0]⟩, ⟨28, 3, 0, [mkBlock 2 5 0]⟩, ⟨28, 3, 1, [mkBlock 1 5 0]⟩, ⟨28, 4, 0, [mkBlock 2 4 0]⟩, ⟨28, 4, 1, [mkBlock 2 3 0]⟩, ⟨28, 4, 2, [mkBlock 1 3 0]⟩, ⟨28, 4, 1, [mkBlock 2 6 0]⟩, ⟨28, 3, 1, [mkBlock 2 5 0]⟩]⟩

/-- Degree 8, row [5, 2, 1], column [2, 2, 2, 2]. -/
@[expose] def entry_8_16_4 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨28, 0, 0, [mkBlock 0 1 1]⟩, ⟨28, 0, 1, [mkBlock 0 3 0, mkBlock 0 3 0]⟩, ⟨28, 1, 0, [mkBlock 0 0 0, mkBlock 1 2 0]⟩, ⟨28, 2, 1, [mkBlock 0 0 1]⟩, ⟨28, 2, 2, [mkBlock 0 0 1]⟩, ⟨28, 3, 0, [mkBlock 1 1 0, mkBlock 2 3 0]⟩, ⟨28, 3, 2, [mkBlock 0 0 1]⟩, ⟨28, 4, 1, [mkBlock 1 3 0, mkBlock 1 3 0]⟩, ⟨28, 5, 3, [mkBlock 0 0 0, mkBlock 0 0 0]⟩]⟩

/-- Degree 8, row [5, 2, 1], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_16_5 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 2, 1], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_16_6 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩], [⟨20, 0, 0, [mkBlock 0 0 1, mkBlock 1 4 1, mkBlock 2 7 0]⟩, ⟨15, 0, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 2 6 1]⟩, ⟨28, 0, 1, [mkBlock 0 3 0, mkBlock 0 0 2, mkBlock 2 6 0]⟩, ⟨26, 1, 0, [mkBlock 0 0 1, mkBlock 1 4 1, mkBlock 2 7 0]⟩, ⟨32, 2, 0, [mkBlock 0 0 1, mkBlock 1 3 0, mkBlock 1 1 0, mkBlock 2 6 0]⟩, ⟨6, 2, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0, mkBlock 1 1 0, mkBlock 2 4 0]⟩, ⟨28, 3, 1, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 3 0, mkBlock 2 6 0]⟩, ⟨10, 1, 0, [mkBlock 0 1 1, mkBlock 1 5 0, mkBlock 1 1 0, mkBlock 2 7 0]⟩, ⟨11, 1, 0, [mkBlock 0 0 1, mkBlock 1 4 1, mkBlock 2 6 0]⟩, ⟨14, 2, 0, [mkBlock 0 0 1, mkBlock 1 4 1, mkBlock 2 5 0]⟩, ⟨6, 0, 0, [mkBlock 0 1 2, mkBlock 1 3 0, mkBlock 2 6 0]⟩, ⟨4, 4, 0, [mkBlock 0 0 1, mkBlock 1 2 0, mkBlock 1 2 0, mkBlock 2 5 0]⟩, ⟨10, 1, 0, [mkBlock 0 0 1, mkBlock 1 3 1, mkBlock 2 7 0]⟩, ⟨6, 3, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 2 0, mkBlock 2 3 0]⟩, ⟨3, 0, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 2 6 0, mkBlock 2 6 0]⟩, ⟨6, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 2 6 0, mkBlock 2 6 0]⟩, ⟨14, 3, 0, [mkBlock 0 0 1, mkBlock 1 2 0, mkBlock 1 2 0, mkBlock 2 4 0]⟩, ⟨7, 2, 0, [mkBlock 0 0 1, mkBlock 1 2 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨3, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 1 0, mkBlock 2 6 0]⟩, ⟨4, 3, 0, [mkBlock 0 0 1, mkBlock 1 3 0, mkBlock 1 1 0, mkBlock 2 4 0]⟩, ⟨3, 3, 0, [mkBlock 0 0 1, mkBlock 1 2 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨2, 0, 0, [mkBlock 0 0 1, mkBlock 1 4 0, mkBlock 1 4 0, mkBlock 2 7 0]⟩, ⟨4, 2, 0, [mkBlock 0 0 1, mkBlock 1 3 1, mkBlock 2 4 0]⟩, ⟨8, 2, 0, [mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 1 3 1, mkBlock 2 7 0]⟩, ⟨1, 3, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 1 0, mkBlock 2 5 0]⟩, ⟨9, 2, 0, [mkBlock 0 0 1, mkBlock 1 1 0, mkBlock 1 1 0, mkBlock 2 5 0]⟩, ⟨8, 1, 0, [mkBlock 0 0 1, mkBlock 1 3 0, mkBlock 1 1 0, mkBlock 2 7 0]⟩, ⟨18, 1, 0, [mkBlock 0 1 2, mkBlock 1 1 0, mkBlock 2 6 0]⟩, ⟨1, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 1 0, mkBlock 2 5 0]⟩, ⟨11, 3, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨1, 1, 0, [mkBlock 0 0 1, mkBlock 1 5 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨1, 3, 0, [mkBlock 0 0 1, mkBlock 1 3 0, mkBlock 1 1 0, mkBlock 2 3 0]⟩, ⟨4, 1, 0, [mkBlock 0 1 2, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨10, 2, 0, [mkBlock 0 0 1, mkBlock 1 4 0, mkBlock 1 2 0, mkBlock 2 4 0]⟩, ⟨10, 4, 0, [mkBlock 0 0 1, mkBlock 1 3 1, mkBlock 2 3 0]⟩, ⟨6, 4, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 2 0, mkBlock 2 5 0]⟩, ⟨4, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 4 0, mkBlock 2 6 0]⟩, ⟨4, 0, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 2 7 0, mkBlock 2 5 0]⟩, ⟨3, 2, 0, [mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 1 5 0, mkBlock 1 1 0, mkBlock 2 4 0]⟩, ⟨3, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 3 1, mkBlock 2 6 0]⟩]⟩

/-- Degree 8, row [5, 2, 1], column [3, 2, 2, 1]. -/
@[expose] def entry_8_16_7 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩], [⟨28, 0, 0, [mkBlock 1 5 0, mkBlock 1 2 0]⟩, ⟨28, 0, 0, [mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨28, 1, 0, [mkBlock 1 1 0, mkBlock 2 5 0]⟩, ⟨28, 2, 1, [mkBlock 1 5 0, mkBlock 1 2 0]⟩, ⟨28, 3, 2, [mkBlock 0 0 0, mkBlock 1 3 0]⟩]⟩

/-- Degree 8, row [5, 2, 1], column [3, 3, 1, 1]. -/
@[expose] def entry_8_16_8 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 0 1 0], [⟨0, 0, 1⟩], [⟨28, 0, 0, [mkBlock 2 7 0, mkBlock 2 7 0]⟩, ⟨28, 1, 0, [mkBlock 1 4 0, mkBlock 2 7 0]⟩, ⟨28, 1, 1, [mkBlock 0 2 0, mkBlock 2 7 0]⟩, ⟨28, 1, 1, [mkBlock 0 0 0, mkBlock 2 7 0]⟩, ⟨14, 1, 0, [mkBlock 1 1 0, mkBlock 2 7 0]⟩, ⟨14, 1, 0, [mkBlock 2 6 0, mkBlock 2 4 0]⟩, ⟨14, 3, 0, [mkBlock 2 5 0, mkBlock 2 5 0]⟩, ⟨42, 3, 1, [mkBlock 1 2 0, mkBlock 2 7 0]⟩, ⟨14, 3, 1, [mkBlock 0 0 0, mkBlock 2 4 0]⟩, ⟨14, 3, 0, [mkBlock 2 4 0, mkBlock 2 4 0]⟩, ⟨14, 3, 1, [mkBlock 0 1 0, mkBlock 2 5 0]⟩, ⟨14, 3, 1, [mkBlock 1 1 0, mkBlock 2 6 0]⟩, ⟨14, 1, 0, [mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨14, 2, 0, [mkBlock 2 7 0, mkBlock 2 3 0]⟩]⟩

/-- Degree 8, row [5, 2, 1], column [3, 3, 2]. -/
@[expose] def entry_8_16_9 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 7 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 2, 1], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_16_10 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 2, mkBlock 0 2 1], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 2⟩, ⟨2, 0, 1⟩, ⟨2, 1, 3⟩, ⟨2, 2, 4⟩, ⟨2, 3, 2⟩, ⟨3, 0, 1⟩, ⟨3, 1, 3⟩, ⟨3, 2, 4⟩, ⟨3, 3, 3⟩, ⟨3, 4, 1⟩, ⟨4, 1, 2⟩, ⟨4, 2, 4⟩, ⟨4, 3, 3⟩, ⟨4, 4, 1⟩, ⟨5, 2, 2⟩, ⟨5, 3, 3⟩, ⟨5, 4, 1⟩, ⟨6, 3, 1⟩, ⟨6, 4, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 2, 1], column [4, 2, 1, 1]. -/
@[expose] def entry_8_16_11 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩], [⟨28, 0, 0, [mkBlock 1 5 0, mkBlock 1 3 0, mkBlock 2 6 0]⟩, ⟨28, 0, 0, [mkBlock 0 0 0, mkBlock 2 6 0, mkBlock 2 6 0]⟩, ⟨28, 0, 1, [mkBlock 0 3 0, mkBlock 0 0 0, mkBlock 2 7 0]⟩]⟩

/-- Degree 8, row [5, 2, 1], column [4, 2, 2]. -/
@[expose] def entry_8_16_12 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 2 7 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 2, 1], column [4, 3, 1]. -/
@[expose] def entry_8_16_13 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 5 0, mkBlock 1 3 0, mkBlock 2 7 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 2, 1], column [5, 1, 1, 1]. -/
@[expose] def entry_8_16_15 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 5 0, mkBlock 2 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 2, 1], column [5, 2, 1]. -/
@[expose] def entry_8_16_16 : Entry :=
  ⟨[mkBlock 0 3 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 5 0, mkBlock 1 3 0, mkBlock 2 7 0], [⟨0, 0, 1⟩], [⟨28, 0, 0, []⟩]⟩

/-- The cleared row for [5, 2, 1]. -/
@[expose] def row_8_16 : Row :=
  ⟨28, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_16_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_16_1), ([2, 2, 1, 1, 1, 1], entry_8_16_2), ([2, 2, 2, 1, 1], entry_8_16_3), ([2, 2, 2, 2], entry_8_16_4), ([3, 1, 1, 1, 1, 1], entry_8_16_5), ([3, 2, 1, 1, 1], entry_8_16_6), ([3, 2, 2, 1], entry_8_16_7), ([3, 3, 1, 1], entry_8_16_8), ([3, 3, 2], entry_8_16_9), ([4, 1, 1, 1, 1], entry_8_16_10), ([4, 2, 1, 1], entry_8_16_11), ([4, 2, 2], entry_8_16_12), ([4, 3, 1], entry_8_16_13), ([5, 1, 1, 1], entry_8_16_15), ([5, 2, 1], entry_8_16_16)]⟩

/-- Character column for cycle type [5, 2, 1]. -/
@[expose] def chi_8_16 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], -1), ([2, 2, 2, 2], 1), ([3, 1, 1, 1, 1, 1], 1), ([3, 2, 1, 1, 1], -1), ([3, 3, 1, 1], 1), ([4, 2, 2], -1), ([4, 4], -1), ([5, 2, 1], 1), ([6, 1, 1], -1), ([8], 1)]

/-- Degree 8, row [5, 3], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_17_0 : Entry :=
  ⟨[mkBlock 0 1 4, mkBlock 0 1 1, mkBlock 1 1 0], [⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 3], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_17_1 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 1 0], [⟨0, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 3]⟩, ⟨1, 0, 1, [mkBlock 0 0 3]⟩, ⟨1, 1, 0, [mkBlock 0 0 3]⟩, ⟨1, 1, 1, [mkBlock 0 0 3]⟩, ⟨1, 2, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨1, 3, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩]⟩

/-- Degree 8, row [5, 3], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_17_2 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨1, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 2, mkBlock 1 3 0]⟩, ⟨1, 0, 0, [mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨1, 0, 1, [mkBlock 0 0 3]⟩, ⟨1, 1, 0, [mkBlock 0 0 2, mkBlock 1 3 0]⟩, ⟨1, 1, 0, [mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨1, 2, 0, [mkBlock 0 0 2, mkBlock 1 3 0]⟩, ⟨1, 2, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 2 0]⟩, ⟨1, 3, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨1, 4, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨1, 4, 1, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0]⟩]⟩

/-- Degree 8, row [5, 3], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_17_3 : Entry :=
  ⟨[mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 1, mkBlock 1 4 0]⟩, ⟨1, 2, 0, [mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 1 2 0]⟩, ⟨1, 2, 0, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨1, 2, 1, [mkBlock 0 0 1, mkBlock 1 4 0]⟩, ⟨1, 4, 1, [mkBlock 0 2 1, mkBlock 1 2 0]⟩]⟩

/-- Degree 8, row [5, 3], column [2, 2, 2, 2]. -/
@[expose] def entry_8_17_4 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 1], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 1]⟩, ⟨1, 1, 0, [mkBlock 1 5 1]⟩, ⟨1, 1, 1, [mkBlock 0 2 1]⟩, ⟨1, 2, 0, [mkBlock 0 2 0, mkBlock 1 2 0]⟩, ⟨1, 2, 0, [mkBlock 1 1 1]⟩, ⟨1, 4, 1, [mkBlock 0 2 0, mkBlock 1 2 0]⟩, ⟨1, 4, 2, [mkBlock 0 0 1]⟩, ⟨1, 5, 1, [mkBlock 0 2 1]⟩]⟩

/-- Degree 8, row [5, 3], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_17_5 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 2, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 3⟩, ⟨2, 2, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 3⟩, ⟨3, 2, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 2⟩, ⟨4, 2, 1⟩, ⟨5, 1, 1⟩, ⟨5, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 3], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_17_6 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 1, 1⟩], [⟨1, 0, 0, [mkBlock 1 5 0]⟩, ⟨1, 1, 0, [mkBlock 1 2 0]⟩, ⟨1, 1, 0, [mkBlock 0 0 0]⟩, ⟨1, 1, 0, [mkBlock 1 5 0]⟩, ⟨1, 2, 0, [mkBlock 1 3 0]⟩, ⟨1, 2, 0, [mkBlock 1 1 0]⟩, ⟨1, 4, 0, [mkBlock 1 2 0]⟩, ⟨1, 4, 1, [mkBlock 0 2 0]⟩]⟩

/-- Degree 8, row [5, 3], column [3, 2, 2, 1]. -/
@[expose] def entry_8_17_7 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 2, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 0]⟩, ⟨1, 1, 0, [mkBlock 0 0 0]⟩, ⟨1, 1, 0, [mkBlock 1 1 0]⟩, ⟨1, 2, 0, [mkBlock 1 2 0]⟩, ⟨1, 2, 0, [mkBlock 0 0 0]⟩, ⟨3, 2, 0, [mkBlock 1 0 0]⟩, ⟨1, 2, 1, [mkBlock 1 1 0]⟩, ⟨2, 3, 0, [mkBlock 1 3 0]⟩, ⟨4, 3, 1, [mkBlock 0 0 0]⟩, ⟨2, 3, 1, [mkBlock 1 0 0]⟩, ⟨2, 3, 0, [mkBlock 1 0 0]⟩, ⟨1, 4, 1, [mkBlock 0 0 0]⟩, ⟨3, 4, 1, [mkBlock 1 0 0]⟩, ⟨2, 5, 1, [mkBlock 1 2 0]⟩, ⟨1, 5, 1, [mkBlock 0 1 0]⟩, ⟨1, 5, 2, [mkBlock 0 0 0]⟩, ⟨1, 4, 0, [mkBlock 1 0 0]⟩, ⟨1, 6, 1, [mkBlock 1 2 0]⟩, ⟨1, 6, 2, [mkBlock 0 0 0]⟩, ⟨1, 6, 1, [mkBlock 1 1 0]⟩, ⟨1, 7, 2, [mkBlock 0 0 0]⟩]⟩

/-- Degree 8, row [5, 3], column [3, 3, 1, 1]. -/
@[expose] def entry_8_17_8 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 1⟩, ⟨4, 2, 1⟩], [⟨1, 0, 0, [mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 1 5 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨1, 1, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 3 0]⟩]⟩

/-- Degree 8, row [5, 3], column [3, 3, 2]. -/
@[expose] def entry_8_17_9 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 1, mkBlock 1 6 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 0, mkBlock 1 6 0, mkBlock 1 3 0]⟩, ⟨1, 3, 1, [mkBlock 0 1 1, mkBlock 0 1 0]⟩, ⟨1, 4, 2, [mkBlock 0 1 2]⟩]⟩

/-- Degree 8, row [5, 3], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_17_10 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 1, mkBlock 1 5 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 3], column [4, 2, 1, 1]. -/
@[expose] def entry_8_17_11 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 2⟩, ⟨2, 0, 3⟩, ⟨2, 1, 4⟩, ⟨2, 2, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 6⟩, ⟨3, 2, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 4⟩, ⟨4, 2, 3⟩, ⟨5, 1, 2⟩, ⟨5, 2, 2⟩, ⟨6, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 3], column [4, 2, 2]. -/
@[expose] def entry_8_17_12 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 2, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩], [⟨1, 0, 0, [mkBlock 1 5 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 0]⟩, ⟨1, 1, 0, [mkBlock 1 6 0]⟩, ⟨1, 2, 0, [mkBlock 1 2 0]⟩, ⟨1, 3, 0, [mkBlock 1 3 0]⟩, ⟨1, 4, 1, [mkBlock 0 1 0]⟩]⟩

/-- Degree 8, row [5, 3], column [4, 3, 1]. -/
@[expose] def entry_8_17_13 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 5 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨4, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 3], column [4, 4]. -/
@[expose] def entry_8_17_14 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 3 2, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 1, 1⟩, ⟨3, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 3], column [5, 1, 1, 1]. -/
@[expose] def entry_8_17_15 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 2 1, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 1, 1⟩, ⟨3, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 3], column [5, 2, 1]. -/
@[expose] def entry_8_17_16 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 2 1, mkBlock 0 2 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 1, 2⟩, ⟨3, 1, 1⟩, ⟨3, 2, 1⟩, ⟨4, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [5, 3], column [5, 3]. -/
@[expose] def entry_8_17_17 : Entry :=
  ⟨[mkBlock 0 3 2, mkBlock 0 3 2, mkBlock 0 2 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 1, 1⟩, ⟨3, 2, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [5, 3]. -/
@[expose] def row_8_17 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_17_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_17_1), ([2, 2, 1, 1, 1, 1], entry_8_17_2), ([2, 2, 2, 1, 1], entry_8_17_3), ([2, 2, 2, 2], entry_8_17_4), ([3, 1, 1, 1, 1, 1], entry_8_17_5), ([3, 2, 1, 1, 1], entry_8_17_6), ([3, 2, 2, 1], entry_8_17_7), ([3, 3, 1, 1], entry_8_17_8), ([3, 3, 2], entry_8_17_9), ([4, 1, 1, 1, 1], entry_8_17_10), ([4, 2, 1, 1], entry_8_17_11), ([4, 2, 2], entry_8_17_12), ([4, 3, 1], entry_8_17_13), ([4, 4], entry_8_17_14), ([5, 1, 1, 1], entry_8_17_15), ([5, 2, 1], entry_8_17_16), ([5, 3], entry_8_17_17)]⟩

/-- Character column for cycle type [5, 3]. -/
@[expose] def chi_8_17 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], -1), ([2, 2, 2, 1, 1], 1), ([2, 2, 2, 2], -1), ([3, 1, 1, 1, 1, 1], 1), ([3, 2, 1, 1, 1], -1), ([3, 3, 1, 1], 1), ([3, 3, 2], -1), ([4, 2, 2], 1), ([4, 4], -1), ([5, 2, 1], -1), ([5, 3], 1), ([6, 1, 1], 1), ([7, 1], -1), ([8], 1)]

/-- Degree 8, row [6, 1, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_18_0 : Entry :=
  ⟨[mkBlock 0 1 5, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_18_1 : Entry :=
  ⟨[mkBlock 0 1 4, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 4 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_18_2 : Entry :=
  ⟨[mkBlock 0 1 3, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩, ⟨3, 0, 2⟩, ⟨3, 1, 2⟩, ⟨4, 0, 2⟩, ⟨4, 1, 2⟩, ⟨5, 0, 1⟩, ⟨5, 1, 1⟩, ⟨6, 0, 1⟩, ⟨6, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_18_3 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 2, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 3⟩, ⟨2, 2, 2⟩, ⟨2, 3, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 4⟩, ⟨3, 2, 3⟩, ⟨3, 3, 1⟩, ⟨4, 0, 2⟩, ⟨4, 1, 4⟩, ⟨4, 2, 4⟩, ⟨4, 3, 2⟩, ⟨5, 0, 1⟩, ⟨5, 1, 3⟩, ⟨5, 2, 4⟩, ⟨5, 3, 2⟩, ⟨6, 0, 1⟩, ⟨6, 1, 2⟩, ⟨6, 2, 3⟩, ⟨6, 3, 2⟩, ⟨7, 1, 1⟩, ⟨7, 2, 2⟩, ⟨7, 3, 1⟩, ⟨8, 2, 1⟩, ⟨8, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [2, 2, 2, 2]. -/
@[expose] def entry_8_18_4 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 2⟩, ⟨3, 3, 1⟩, ⟨5, 0, 1⟩, ⟨5, 1, 2⟩, ⟨5, 2, 2⟩, ⟨5, 3, 1⟩, ⟨6, 1, 1⟩, ⟨6, 2, 2⟩, ⟨6, 3, 1⟩, ⟨7, 2, 1⟩, ⟨7, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_18_5 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 5 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩, ⟨3, 0, 2⟩, ⟨3, 1, 2⟩, ⟨4, 0, 2⟩, ⟨4, 1, 2⟩, ⟨5, 0, 1⟩, ⟨5, 1, 1⟩, ⟨6, 0, 1⟩, ⟨6, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_18_6 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 2 2, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 3⟩, ⟨1, 2, 1⟩, ⟨2, 0, 3⟩, ⟨2, 1, 5⟩, ⟨2, 2, 3⟩, ⟨2, 3, 1⟩, ⟨3, 0, 4⟩, ⟨3, 1, 7⟩, ⟨3, 2, 5⟩, ⟨3, 3, 2⟩, ⟨4, 0, 4⟩, ⟨4, 1, 8⟩, ⟨4, 2, 7⟩, ⟨4, 3, 3⟩, ⟨5, 0, 3⟩, ⟨5, 1, 7⟩, ⟨5, 2, 8⟩, ⟨5, 3, 4⟩, ⟨6, 0, 2⟩, ⟨6, 1, 5⟩, ⟨6, 2, 7⟩, ⟨6, 3, 4⟩, ⟨7, 0, 1⟩, ⟨7, 1, 3⟩, ⟨7, 2, 5⟩, ⟨7, 3, 3⟩, ⟨8, 1, 1⟩, ⟨8, 2, 3⟩, ⟨8, 3, 2⟩, ⟨9, 2, 1⟩, ⟨9, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [3, 2, 2, 1]. -/
@[expose] def entry_8_18_7 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 2 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 2⟩, ⟨2, 0, 3⟩, ⟨2, 1, 3⟩, ⟨3, 0, 3⟩, ⟨3, 1, 3⟩, ⟨4, 0, 3⟩, ⟨4, 1, 3⟩, ⟨5, 0, 2⟩, ⟨5, 1, 2⟩, ⟨6, 0, 1⟩, ⟨6, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [3, 3, 1, 1]. -/
@[expose] def entry_8_18_8 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 7 0], [⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 2⟩, ⟨4, 0, 2⟩, ⟨4, 1, 2⟩, ⟨5, 0, 2⟩, ⟨5, 1, 2⟩, ⟨6, 0, 1⟩, ⟨6, 1, 1⟩, ⟨7, 0, 1⟩, ⟨7, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [3, 3, 2]. -/
@[expose] def entry_8_18_9 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 8 0], [⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩, ⟨5, 0, 1⟩, ⟨5, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_18_10 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 2 1, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 3⟩, ⟨2, 2, 2⟩, ⟨2, 3, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 4⟩, ⟨3, 2, 3⟩, ⟨3, 3, 1⟩, ⟨4, 0, 2⟩, ⟨4, 1, 4⟩, ⟨4, 2, 4⟩, ⟨4, 3, 2⟩, ⟨5, 0, 1⟩, ⟨5, 1, 3⟩, ⟨5, 2, 4⟩, ⟨5, 3, 2⟩, ⟨6, 0, 1⟩, ⟨6, 1, 2⟩, ⟨6, 2, 3⟩, ⟨6, 3, 2⟩, ⟨7, 1, 1⟩, ⟨7, 2, 2⟩, ⟨7, 3, 1⟩, ⟨8, 2, 1⟩, ⟨8, 3, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [4, 2, 1, 1]. -/
@[expose] def entry_8_18_11 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 2 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 2⟩, ⟨2, 0, 3⟩, ⟨2, 1, 3⟩, ⟨3, 0, 3⟩, ⟨3, 1, 3⟩, ⟨4, 0, 3⟩, ⟨4, 1, 3⟩, ⟨5, 0, 2⟩, ⟨5, 1, 2⟩, ⟨6, 0, 1⟩, ⟨6, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [4, 2, 2]. -/
@[expose] def entry_8_18_12 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 8 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [4, 3, 1]. -/
@[expose] def entry_8_18_13 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 8 0], [⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩, ⟨5, 0, 1⟩, ⟨5, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [5, 1, 1, 1]. -/
@[expose] def entry_8_18_15 : Entry :=
  ⟨[mkBlock 0 4 4, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 7 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [5, 2, 1]. -/
@[expose] def entry_8_18_16 : Entry :=
  ⟨[mkBlock 0 4 4, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 8 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 1, 1], column [6, 1, 1]. -/
@[expose] def entry_8_18_18 : Entry :=
  ⟨[mkBlock 0 5 4, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 2 8 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [6, 1, 1]. -/
@[expose] def row_8_18 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_18_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_18_1), ([2, 2, 1, 1, 1, 1], entry_8_18_2), ([2, 2, 2, 1, 1], entry_8_18_3), ([2, 2, 2, 2], entry_8_18_4), ([3, 1, 1, 1, 1, 1], entry_8_18_5), ([3, 2, 1, 1, 1], entry_8_18_6), ([3, 2, 2, 1], entry_8_18_7), ([3, 3, 1, 1], entry_8_18_8), ([3, 3, 2], entry_8_18_9), ([4, 1, 1, 1, 1], entry_8_18_10), ([4, 2, 1, 1], entry_8_18_11), ([4, 2, 2], entry_8_18_12), ([4, 3, 1], entry_8_18_13), ([5, 1, 1, 1], entry_8_18_15), ([5, 2, 1], entry_8_18_16), ([6, 1, 1], entry_8_18_18)]⟩

/-- Character column for cycle type [6, 1, 1]. -/
@[expose] def chi_8_18 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1, 1], -1), ([2, 2, 1, 1, 1, 1], 1), ([2, 2, 2, 1, 1], 1), ([3, 2, 2, 1], -1), ([3, 3, 1, 1], -1), ([4, 2, 2], 1), ([4, 3, 1], 1), ([5, 3], -1), ([6, 2], -1), ([7, 1], 1), ([8], 1)]

/-- Degree 8, row [6, 2], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_19_0 : Entry :=
  ⟨[mkBlock 0 1 5, mkBlock 0 1 0, mkBlock 1 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 2], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_19_1 : Entry :=
  ⟨[mkBlock 0 1 4, mkBlock 0 1 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 2], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_19_2 : Entry :=
  ⟨[mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩], [⟨6204, 0, 0, [mkBlock 0 0 3, mkBlock 1 6 0]⟩, ⟨6204, 1, 0, [mkBlock 0 1 4]⟩, ⟨6204, 1, 0, [mkBlock 0 0 2, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨6204, 1, 0, [mkBlock 0 0 3, mkBlock 1 1 0]⟩, ⟨6204, 2, 0, [mkBlock 0 0 3, mkBlock 1 2 0]⟩, ⟨6204, 3, 0, [mkBlock 0 1 3, mkBlock 1 4 0]⟩, ⟨6204, 3, 0, [mkBlock 0 0 3, mkBlock 1 4 0]⟩, ⟨6204, 3, 0, [mkBlock 0 0 2, mkBlock 0 0 0, mkBlock 1 2 0]⟩, ⟨6204, 4, 0, [mkBlock 0 1 3, mkBlock 1 4 0]⟩, ⟨6204, 4, 0, [mkBlock 0 0 3, mkBlock 1 2 0]⟩, ⟨6204, 5, 0, [mkBlock 0 1 3, mkBlock 1 4 0]⟩, ⟨6204, 5, 1, [mkBlock 0 0 2, mkBlock 0 0 1]⟩]⟩

/-- Degree 8, row [6, 2], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_19_3 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0], [⟨0, 0, 1⟩], [⟨6204, 0, 0, [mkBlock 0 0 2, mkBlock 0 0 1]⟩, ⟨6204, 1, 0, [mkBlock 0 2 0, mkBlock 0 0 2, mkBlock 1 4 0]⟩, ⟨6204, 1, 0, [mkBlock 0 0 3, mkBlock 1 2 0]⟩, ⟨12408, 2, 0, [mkBlock 0 0 2, mkBlock 1 4 0, mkBlock 1 2 0]⟩, ⟨6204, 2, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨6204, 2, 1, [mkBlock 0 0 3, mkBlock 0 0 0]⟩, ⟨6204, 2, 1, [mkBlock 0 0 3, mkBlock 1 1 0]⟩, ⟨6204, 3, 0, [mkBlock 0 1 3, mkBlock 1 2 0]⟩, ⟨6204, 3, 0, [mkBlock 0 0 2, mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨6204, 3, 1, [mkBlock 0 0 3, mkBlock 1 1 0]⟩, ⟨6204, 4, 0, [mkBlock 0 0 2, mkBlock 1 4 1]⟩, ⟨6204, 2, 1, [mkBlock 0 0 2, mkBlock 0 0 1]⟩, ⟨6204, 5, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 1 2 0]⟩, ⟨6204, 5, 0, [mkBlock 0 0 2, mkBlock 1 2 1]⟩, ⟨6204, 5, 1, [mkBlock 0 0 1, mkBlock 0 0 1, mkBlock 1 4 0]⟩, ⟨6204, 5, 0, [mkBlock 0 0 2, mkBlock 1 4 1]⟩, ⟨12408, 6, 1, [mkBlock 0 0 1, mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨6204, 6, 0, [mkBlock 0 0 2, mkBlock 1 2 1]⟩, ⟨6204, 8, 2, [mkBlock 0 0 1, mkBlock 0 0 1, mkBlock 0 0 0]⟩]⟩

/-- Degree 8, row [6, 2], column [2, 2, 2, 2]. -/
@[expose] def entry_8_19_4 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 1, mkBlock 0 1 1], [⟨1, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 2⟩, ⟨3, 2, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 2⟩, ⟨5, 0, 1⟩, ⟨5, 1, 2⟩, ⟨5, 2, 1⟩, ⟨6, 1, 2⟩, ⟨6, 2, 1⟩, ⟨7, 0, 1⟩, ⟨7, 1, 2⟩, ⟨7, 2, 2⟩, ⟨8, 1, 1⟩, ⟨9, 2, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 2], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_19_5 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 1, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 2⟩, ⟨4, 0, 2⟩, ⟨4, 1, 2⟩, ⟨5, 0, 1⟩, ⟨5, 1, 2⟩, ⟨6, 0, 1⟩, ⟨6, 1, 1⟩, ⟨7, 1, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 2], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_19_6 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 0 1 0], [⟨0, 0, 1⟩], [⟨6204, 0, 0, [mkBlock 0 0 2]⟩, ⟨18612, 1, 0, [mkBlock 0 0 2]⟩, ⟨6204, 1, 1, [mkBlock 0 0 2]⟩, ⟨6204, 1, 0, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨24816, 2, 0, [mkBlock 0 0 2]⟩, ⟨18612, 2, 1, [mkBlock 0 0 2]⟩, ⟨6204, 2, 1, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨12408, 2, 0, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨31020, 3, 0, [mkBlock 0 0 2]⟩, ⟨37224, 3, 1, [mkBlock 0 0 2]⟩, ⟨6204, 3, 1, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨6204, 3, 0, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨12408, 4, 0, [mkBlock 0 0 2]⟩, ⟨49632, 4, 1, [mkBlock 0 0 2]⟩, ⟨18612, 4, 2, [mkBlock 0 0 2]⟩, ⟨6204, 4, 0, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨6204, 5, 1, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨49632, 5, 1, [mkBlock 0 0 2]⟩, ⟨18612, 5, 2, [mkBlock 0 0 2]⟩, ⟨6204, 3, 1, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨6204, 6, 1, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨18612, 6, 1, [mkBlock 0 0 2]⟩, ⟨24816, 6, 2, [mkBlock 0 0 2]⟩, ⟨6204, 6, 0, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨6204, 7, 1, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨12408, 7, 0, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨18612, 7, 2, [mkBlock 0 0 2]⟩, ⟨6204, 7, 1, [mkBlock 0 0 2]⟩, ⟨6204, 8, 0, [mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨6204, 5, 1, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨12408, 8, 1, [mkBlock 0 0 1, mkBlock 1 1 0]⟩, ⟨6204, 8, 2, [mkBlock 0 0 2]⟩, ⟨6204, 9, 1, [mkBlock 0 0 1, mkBlock 1 1 0]⟩]⟩

/-- Degree 8, row [6, 2], column [3, 2, 2, 1]. -/
@[expose] def entry_8_19_7 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 1 0], [⟨0, 0, 1⟩], [⟨6204, 0, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨3192, 1, 0, [mkBlock 0 3 0, mkBlock 1 6 1]⟩, ⟨3495, 1, 0, [mkBlock 0 3 0, mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨4983, 2, 0, [mkBlock 0 2 0, mkBlock 1 5 0, mkBlock 1 5 0]⟩, ⟨7041, 2, 0, [mkBlock 0 1 1, mkBlock 1 3 0]⟩, ⟨8643, 3, 0, [mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 2 0]⟩, ⟨6915, 2, 0, [mkBlock 0 0 0, mkBlock 1 6 0, mkBlock 1 4 0]⟩, ⟨3651, 2, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨7701, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 7 0]⟩, ⟨4347, 4, 0, [mkBlock 0 0 0, mkBlock 1 5 0, mkBlock 1 3 0]⟩, ⟨4551, 4, 0, [mkBlock 0 1 0, mkBlock 1 2 1]⟩, ⟨9030, 4, 1, [mkBlock 0 0 1, mkBlock 1 6 0]⟩, ⟨2313, 2, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 1 3 0]⟩, ⟨11664, 3, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨5544, 1, 0, [mkBlock 0 0 1, mkBlock 1 5 0]⟩, ⟨1767, 3, 0, [mkBlock 0 1 0, mkBlock 1 6 0, mkBlock 1 1 0]⟩, ⟨1716, 1, 0, [mkBlock 0 2 1, mkBlock 1 4 0]⟩, ⟨2709, 2, 0, [mkBlock 0 0 0, mkBlock 1 5 0, mkBlock 1 1 0]⟩, ⟨2481, 3, 0, [mkBlock 0 1 0, mkBlock 1 7 0, mkBlock 1 2 0]⟩, ⟨5619, 4, 0, [mkBlock 0 1 0, mkBlock 1 5 0, mkBlock 1 5 0]⟩, ⟨16443, 5, 0, [mkBlock 0 0 0, mkBlock 1 3 1]⟩, ⟨8247, 4, 1, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨8247, 5, 0, [mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 1 0]⟩, ⟨1653, 3, 0, [mkBlock 0 0 0, mkBlock 1 3 1]⟩, ⟨993, 1, 0, [mkBlock 0 1 0, mkBlock 1 7 0, mkBlock 1 5 0]⟩, ⟨1434, 4, 0, [mkBlock 0 2 0, mkBlock 1 6 0, mkBlock 1 4 0]⟩, ⟨8232, 5, 1, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨4161, 6, 1, [mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨3975, 6, 1, [mkBlock 0 0 1, mkBlock 1 5 0]⟩, ⟨2763, 7, 0, [mkBlock 0 1 0, mkBlock 1 4 0, mkBlock 1 2 0]⟩, ⟨4071, 7, 0, [mkBlock 0 0 0, mkBlock 1 3 0, mkBlock 1 3 0]⟩, ⟨3759, 7, 1, [mkBlock 0 1 1, mkBlock 1 2 0]⟩, ⟨4035, 4, 0, [mkBlock 0 0 0, mkBlock 1 7 0, mkBlock 1 2 0]⟩, ⟨2229, 6, 1, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨2133, 6, 0, [mkBlock 0 0 0, mkBlock 1 3 0, mkBlock 1 1 0]⟩, ⟨981, 7, 1, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 1 4 0]⟩, ⟨3411, 8, 1, [mkBlock 0 2 1, mkBlock 1 3 0]⟩, ⟨2169, 6, 1, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨2169, 5, 0, [mkBlock 0 0 0, mkBlock 1 6 0, mkBlock 1 2 0]⟩, ⟨1398, 7, 0, [mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0]⟩, ⟨780, 2, 0, [mkBlock 0 2 0, mkBlock 1 6 0, mkBlock 1 6 0]⟩, ⟨303, 1, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 1 4 0]⟩, ⟨3009, 8, 1, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨369, 5, 1, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨219, 4, 0, [mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 1 0]⟩, ⟨837, 1, 0, [mkBlock 0 3 0, mkBlock 1 4 0, mkBlock 1 1 0]⟩, ⟨678, 3, 0, [mkBlock 0 1 0, mkBlock 1 6 0, mkBlock 1 2 0]⟩, ⟨60, 9, 1, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 2 0]⟩]⟩

/-- Degree 8, row [6, 2], column [3, 3, 1, 1]. -/
@[expose] def entry_8_19_8 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨2, 0, 1⟩], [⟨6204, 1, 0, [mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨4653, 2, 0, [mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨3102, 2, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨3102, 0, 0, [mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨3102, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨6204, 4, 0, [mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨4653, 2, 0, [mkBlock 0 0 1, mkBlock 1 6 0]⟩, ⟨1551, 4, 1, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨4653, 2, 0, [mkBlock 0 0 1, mkBlock 1 4 0]⟩, ⟨1551, 6, 1, [mkBlock 0 1 1, mkBlock 0 1 0]⟩, ⟨6204, 4, 1, [mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨1551, 3, 0, [mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨3102, 0, 0, [mkBlock 0 0 1, mkBlock 1 7 0]⟩, ⟨3102, 1, 0, [mkBlock 0 1 1, mkBlock 0 0 0]⟩, ⟨1551, 4, 0, [mkBlock 0 1 1, mkBlock 1 4 0]⟩, ⟨1551, 4, 1, [mkBlock 0 3 0, mkBlock 0 0 1]⟩, ⟨1551, 2, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨1551, 3, 1, [mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨3102, 2, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩]⟩

/-- Degree 8, row [6, 2], column [3, 3, 2]. -/
@[expose] def entry_8_19_9 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 0 1 0], [⟨1, 0, 1⟩], [⟨6204, 0, 0, [mkBlock 0 1 0, mkBlock 1 7 0]⟩, ⟨4136, 1, 0, [mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨6204, 2, 0, [mkBlock 0 1 0, mkBlock 1 6 0]⟩, ⟨4136, 2, 0, [mkBlock 1 7 0, mkBlock 1 2 0]⟩, ⟨4136, 2, 0, [mkBlock 0 2 0, mkBlock 1 4 0]⟩, ⟨4136, 3, 0, [mkBlock 1 4 0, mkBlock 1 2 0]⟩, ⟨6204, 4, 0, [mkBlock 1 5 0, mkBlock 1 2 0]⟩, ⟨6204, 5, 0, [mkBlock 1 5 0, mkBlock 1 3 0]⟩, ⟨2068, 1, 0, [mkBlock 0 1 0, mkBlock 1 6 0]⟩, ⟨6204, 4, 1, [mkBlock 0 0 0, mkBlock 1 7 0]⟩, ⟨2068, 3, 0, [mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨4136, 2, 0, [mkBlock 1 7 0, mkBlock 1 3 0]⟩, ⟨4136, 3, 0, [mkBlock 1 4 1]⟩, ⟨2068, 3, 0, [mkBlock 1 5 0, mkBlock 1 1 0]⟩, ⟨6204, 6, 0, [mkBlock 1 4 1]⟩, ⟨6204, 6, 1, [mkBlock 0 1 0, mkBlock 1 4 0]⟩, ⟨2068, 6, 1, [mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨2068, 3, 0, [mkBlock 1 6 0, mkBlock 1 2 0]⟩, ⟨4136, 5, 1, [mkBlock 0 0 0, mkBlock 1 7 0]⟩, ⟨4136, 7, 1, [mkBlock 0 3 0, mkBlock 1 4 0]⟩, ⟨2068, 4, 0, [mkBlock 1 7 0, mkBlock 1 4 0]⟩, ⟨2068, 2, 0, [mkBlock 1 5 0, mkBlock 1 1 0]⟩, ⟨2068, 5, 1, [mkBlock 0 0 0, mkBlock 1 5 0]⟩]⟩

/-- Degree 8, row [6, 2], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_19_10 : Entry :=
  ⟨[mkBlock 0 2 3, mkBlock 0 2 2, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 2⟩, ⟨4, 0, 2⟩, ⟨4, 1, 2⟩, ⟨5, 0, 1⟩, ⟨5, 1, 2⟩, ⟨6, 0, 1⟩, ⟨6, 1, 1⟩, ⟨7, 1, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 2], column [4, 2, 1, 1]. -/
@[expose] def entry_8_19_11 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩], [⟨6204, 0, 0, [mkBlock 0 0 1, mkBlock 1 7 0]⟩, ⟨6204, 1, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨6204, 1, 0, [mkBlock 0 3 0, mkBlock 0 0 1]⟩, ⟨6204, 2, 0, [mkBlock 0 0 1, mkBlock 1 7 0]⟩, ⟨6204, 3, 0, [mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨6204, 3, 0, [mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 2 0]⟩, ⟨6204, 4, 0, [mkBlock 0 0 1, mkBlock 1 4 0]⟩, ⟨6204, 5, 1, [mkBlock 0 3 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩]⟩

/-- Degree 8, row [6, 2], column [4, 2, 2]. -/
@[expose] def entry_8_19_12 : Entry :=
  ⟨[mkBlock 0 2 2, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩], [⟨3102, 0, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 1]⟩, ⟨6204, 1, 0, [mkBlock 0 2 1, mkBlock 1 7 0, mkBlock 1 4 0]⟩, ⟨3102, 0, 0, [mkBlock 0 0 1, mkBlock 1 6 1]⟩, ⟨3102, 3, 2, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 1]⟩, ⟨6204, 4, 1, [mkBlock 0 2 2, mkBlock 0 1 0]⟩]⟩

/-- Degree 8, row [6, 2], column [4, 3, 1]. -/
@[expose] def entry_8_19_13 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 1], [⟨0, 0, 1⟩, ⟨2, 1, 1⟩], [⟨6204, 0, 0, [mkBlock 0 2 0, mkBlock 1 7 0]⟩, ⟨6204, 1, 0, [mkBlock 0 4 0, mkBlock 1 7 0]⟩, ⟨6204, 1, 0, [mkBlock 0 0 0, mkBlock 1 7 0]⟩, ⟨6204, 2, 0, [mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨6204, 1, 0, [mkBlock 0 2 0, mkBlock 1 7 0]⟩, ⟨12408, 3, 0, [mkBlock 0 1 0, mkBlock 1 7 0]⟩, ⟨6204, 3, 0, [mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨6204, 4, 0, [mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨6204, 3, 0, [mkBlock 0 1 0, mkBlock 1 3 0]⟩, ⟨6204, 5, 0, [mkBlock 0 1 0, mkBlock 1 4 0]⟩, ⟨6204, 2, 0, [mkBlock 0 3 0, mkBlock 1 6 0]⟩, ⟨6204, 1, 0, [mkBlock 0 2 0, mkBlock 1 6 0]⟩]⟩

/-- Degree 8, row [6, 2], column [4, 4]. -/
@[expose] def entry_8_19_14 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 7 0], [⟨1, 0, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨5, 1, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 2], column [5, 1, 1, 1]. -/
@[expose] def entry_8_19_15 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩, ⟨5, 1, 1⟩, ⟨6, 1, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 2], column [5, 2, 1]. -/
@[expose] def entry_8_19_16 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩, ⟨3, 0, 2⟩, ⟨3, 1, 4⟩, ⟨4, 0, 1⟩, ⟨4, 1, 4⟩, ⟨4, 2, 1⟩, ⟨5, 1, 4⟩, ⟨5, 2, 2⟩, ⟨6, 1, 2⟩, ⟨6, 2, 2⟩, ⟨7, 2, 2⟩, ⟨8, 2, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 2], column [5, 3]. -/
@[expose] def entry_8_19_17 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 3 2, mkBlock 1 7 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩, ⟨4, 1, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 2], column [6, 1, 1]. -/
@[expose] def entry_8_19_18 : Entry :=
  ⟨[mkBlock 0 4 4, mkBlock 0 3 0, mkBlock 0 1 0, mkBlock 1 7 0], [⟨0, 0, 1⟩, ⟨2, 1, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- Degree 8, row [6, 2], column [6, 2]. -/
@[expose] def entry_8_19_19 : Entry :=
  ⟨[mkBlock 0 4 3, mkBlock 0 3 2, mkBlock 1 7 0], [⟨0, 0, 1⟩, ⟨2, 1, 1⟩], [⟨6204, 0, 0, []⟩]⟩

/-- The cleared row for [6, 2]. -/
@[expose] def row_8_19 : Row :=
  ⟨6204, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_19_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_19_1), ([2, 2, 1, 1, 1, 1], entry_8_19_2), ([2, 2, 2, 1, 1], entry_8_19_3), ([2, 2, 2, 2], entry_8_19_4), ([3, 1, 1, 1, 1, 1], entry_8_19_5), ([3, 2, 1, 1, 1], entry_8_19_6), ([3, 2, 2, 1], entry_8_19_7), ([3, 3, 1, 1], entry_8_19_8), ([3, 3, 2], entry_8_19_9), ([4, 1, 1, 1, 1], entry_8_19_10), ([4, 2, 1, 1], entry_8_19_11), ([4, 2, 2], entry_8_19_12), ([4, 3, 1], entry_8_19_13), ([4, 4], entry_8_19_14), ([5, 1, 1, 1], entry_8_19_15), ([5, 2, 1], entry_8_19_16), ([5, 3], entry_8_19_17), ([6, 1, 1], entry_8_19_18), ([6, 2], entry_8_19_19)]⟩

/-- Character column for cycle type [6, 2]. -/
@[expose] def chi_8_19 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], -1), ([2, 2, 1, 1, 1, 1], 1), ([2, 2, 2, 1, 1], -1), ([3, 2, 2, 1], 1), ([3, 3, 1, 1], -1), ([4, 2, 2], -1), ([4, 3, 1], 1), ([5, 3], -1), ([6, 2], 1), ([7, 1], -1), ([8], 1)]

/-- Degree 8, row [7, 1], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_20_0 : Entry :=
  ⟨[mkBlock 0 1 6, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_20_1 : Entry :=
  ⟨[mkBlock 0 1 5, mkBlock 0 1 0, mkBlock 1 3 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_20_2 : Entry :=
  ⟨[mkBlock 0 2 5, mkBlock 0 1 1], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 2⟩, ⟨4, 0, 3⟩, ⟨4, 1, 2⟩, ⟨5, 0, 2⟩, ⟨5, 1, 3⟩, ⟨6, 0, 2⟩, ⟨6, 1, 2⟩, ⟨7, 0, 1⟩, ⟨7, 1, 2⟩, ⟨8, 0, 1⟩, ⟨8, 1, 1⟩, ⟨9, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_20_3 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0], [⟨1, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 3]⟩, ⟨2, 1, 0, [mkBlock 0 0 3]⟩, ⟨1, 1, 1, [mkBlock 0 0 3]⟩, ⟨1, 2, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨2, 2, 0, [mkBlock 0 0 3]⟩, ⟨1, 3, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨1, 3, 0, [mkBlock 0 0 3]⟩, ⟨1, 3, 1, [mkBlock 0 0 3]⟩, ⟨1, 3, 0, [mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨2, 4, 0, [mkBlock 0 0 3]⟩, ⟨2, 4, 1, [mkBlock 0 0 3]⟩, ⟨1, 5, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨2, 5, 0, [mkBlock 0 0 3]⟩, ⟨2, 5, 1, [mkBlock 0 0 3]⟩, ⟨1, 6, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨2, 6, 1, [mkBlock 0 0 3]⟩, ⟨1, 7, 0, [mkBlock 0 0 2, mkBlock 1 4 0]⟩, ⟨2, 7, 1, [mkBlock 0 0 3]⟩, ⟨2, 8, 1, [mkBlock 0 0 3]⟩, ⟨1, 7, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨1, 10, 0, [mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨1, 11, 0, [mkBlock 0 2 0, mkBlock 0 0 2]⟩]⟩

/-- Degree 8, row [7, 1], column [2, 2, 2, 2]. -/
@[expose] def entry_8_20_4 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 1, mkBlock 0 1 0], [⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩, ⟨5, 1, 1⟩, ⟨6, 0, 2⟩, ⟨6, 1, 1⟩, ⟨7, 0, 1⟩, ⟨7, 1, 2⟩, ⟨8, 0, 1⟩, ⟨8, 1, 1⟩, ⟨9, 1, 1⟩, ⟨10, 0, 1⟩, ⟨10, 1, 1⟩, ⟨11, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_20_5 : Entry :=
  ⟨[mkBlock 0 2 5, mkBlock 0 2 1], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 2⟩, ⟨4, 0, 3⟩, ⟨4, 1, 2⟩, ⟨5, 0, 2⟩, ⟨5, 1, 3⟩, ⟨6, 0, 2⟩, ⟨6, 1, 2⟩, ⟨7, 0, 1⟩, ⟨7, 1, 2⟩, ⟨8, 0, 1⟩, ⟨8, 1, 1⟩, ⟨9, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_20_6 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 1, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨2, 0, 3⟩, ⟨3, 0, 5⟩, ⟨4, 0, 6⟩, ⟨5, 0, 6⟩, ⟨6, 0, 6⟩, ⟨7, 0, 5⟩, ⟨8, 0, 3⟩, ⟨9, 0, 2⟩, ⟨10, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [3, 2, 2, 1]. -/
@[expose] def entry_8_20_7 : Entry :=
  ⟨[mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 0 2, mkBlock 1 5 0]⟩, ⟨1, 1, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨1, 1, 0, [mkBlock 0 3 0, mkBlock 0 0 2]⟩, ⟨1, 2, 0, [mkBlock 0 0 2, mkBlock 1 7 0]⟩, ⟨1, 3, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨1, 4, 0, [mkBlock 0 0 2, mkBlock 1 6 0]⟩, ⟨1, 5, 0, [mkBlock 0 0 2, mkBlock 1 3 0]⟩, ⟨1, 5, 1, [mkBlock 0 0 1, mkBlock 0 0 1]⟩, ⟨1, 5, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 6 0]⟩]⟩

/-- Degree 8, row [7, 1], column [3, 3, 1, 1]. -/
@[expose] def entry_8_20_8 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 1 1, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 3⟩, ⟨3, 1, 1⟩, ⟨4, 0, 3⟩, ⟨4, 1, 1⟩, ⟨5, 0, 5⟩, ⟨5, 1, 3⟩, ⟨6, 0, 4⟩, ⟨6, 1, 3⟩, ⟨7, 0, 5⟩, ⟨7, 1, 5⟩, ⟨8, 0, 3⟩, ⟨8, 1, 4⟩, ⟨9, 0, 3⟩, ⟨9, 1, 5⟩, ⟨10, 0, 1⟩, ⟨10, 1, 3⟩, ⟨11, 0, 1⟩, ⟨11, 1, 3⟩, ⟨12, 1, 1⟩, ⟨13, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [3, 3, 2]. -/
@[expose] def entry_8_20_9 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 1 0, mkBlock 0 1 0], [⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩], [⟨1, 0, 0, [mkBlock 1 4 0]⟩, ⟨1, 0, 0, [mkBlock 0 0 0]⟩, ⟨1, 2, 0, [mkBlock 0 0 0]⟩, ⟨1, 3, 0, [mkBlock 0 2 0]⟩, ⟨1, 4, 0, [mkBlock 1 2 0]⟩, ⟨1, 5, 0, [mkBlock 1 2 0]⟩, ⟨1, 5, 1, [mkBlock 0 2 0]⟩, ⟨1, 6, 1, [mkBlock 0 0 0]⟩, ⟨1, 7, 0, [mkBlock 1 4 0]⟩, ⟨1, 8, 1, [mkBlock 0 0 0]⟩]⟩

/-- Degree 8, row [7, 1], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_20_10 : Entry :=
  ⟨[mkBlock 0 3 5, mkBlock 0 1 0, mkBlock 1 5 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 3⟩, ⟨4, 0, 3⟩, ⟨5, 0, 3⟩, ⟨6, 0, 3⟩, ⟨7, 0, 2⟩, ⟨8, 0, 1⟩, ⟨9, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [4, 2, 1, 1]. -/
@[expose] def entry_8_20_11 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 3 0, mkBlock 0 1 1], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨2, 0, 4⟩, ⟨2, 1, 1⟩, ⟨3, 0, 5⟩, ⟨3, 1, 2⟩, ⟨4, 0, 7⟩, ⟨4, 1, 4⟩, ⟨5, 0, 7⟩, ⟨5, 1, 5⟩, ⟨6, 0, 7⟩, ⟨6, 1, 7⟩, ⟨7, 0, 5⟩, ⟨7, 1, 7⟩, ⟨8, 0, 4⟩, ⟨8, 1, 7⟩, ⟨9, 0, 2⟩, ⟨9, 1, 5⟩, ⟨10, 0, 1⟩, ⟨10, 1, 4⟩, ⟨11, 1, 2⟩, ⟨12, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [4, 2, 2]. -/
@[expose] def entry_8_20_12 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 1 0, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨3, 0, 1⟩], [⟨1, 0, 0, [mkBlock 0 5 0]⟩, ⟨1, 1, 0, [mkBlock 1 5 0]⟩, ⟨2, 2, 0, [mkBlock 1 6 0]⟩, ⟨2, 3, 0, [mkBlock 1 7 0]⟩, ⟨1, 4, 0, [mkBlock 1 7 0]⟩, ⟨1, 1, 0, [mkBlock 1 6 0]⟩, ⟨2, 5, 0, [mkBlock 1 7 0]⟩, ⟨1, 6, 0, [mkBlock 1 7 0]⟩, ⟨1, 7, 0, [mkBlock 1 2 0]⟩, ⟨1, 7, 1, [mkBlock 0 3 0]⟩, ⟨1, 4, 0, [mkBlock 1 5 0]⟩]⟩

/-- Degree 8, row [7, 1], column [4, 3, 1]. -/
@[expose] def entry_8_20_13 : Entry :=
  ⟨[mkBlock 0 3 3, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 7 0], [⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 3⟩, ⟨4, 0, 4⟩, ⟨5, 0, 5⟩, ⟨6, 0, 5⟩, ⟨7, 0, 4⟩, ⟨8, 0, 3⟩, ⟨9, 0, 2⟩, ⟨10, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [4, 4]. -/
@[expose] def entry_8_20_14 : Entry :=
  ⟨[mkBlock 0 4 4, mkBlock 0 2 1, mkBlock 0 1 0], [⟨2, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩, ⟨5, 1, 1⟩, ⟨6, 0, 1⟩, ⟨7, 1, 1⟩, ⟨8, 0, 1⟩, ⟨8, 1, 1⟩, ⟨9, 1, 1⟩, ⟨11, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [5, 1, 1, 1]. -/
@[expose] def entry_8_20_15 : Entry :=
  ⟨[mkBlock 0 4 5, mkBlock 0 3 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨3, 0, 2⟩, ⟨3, 1, 1⟩, ⟨4, 0, 3⟩, ⟨4, 1, 2⟩, ⟨5, 0, 2⟩, ⟨5, 1, 2⟩, ⟨6, 0, 2⟩, ⟨6, 1, 3⟩, ⟨7, 0, 1⟩, ⟨7, 1, 2⟩, ⟨8, 0, 1⟩, ⟨8, 1, 2⟩, ⟨9, 1, 1⟩, ⟨10, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [5, 2, 1]. -/
@[expose] def entry_8_20_16 : Entry :=
  ⟨[mkBlock 0 4 4, mkBlock 0 1 1, mkBlock 1 7 0], [⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨2, 0, 3⟩, ⟨3, 0, 4⟩, ⟨4, 0, 4⟩, ⟨5, 0, 4⟩, ⟨6, 0, 3⟩, ⟨7, 0, 2⟩, ⟨8, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [5, 3]. -/
@[expose] def entry_8_20_17 : Entry :=
  ⟨[mkBlock 0 4 4, mkBlock 0 4 0, mkBlock 0 1 0, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 2⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩, ⟨5, 0, 2⟩, ⟨5, 1, 1⟩, ⟨6, 0, 1⟩, ⟨6, 1, 2⟩, ⟨7, 0, 1⟩, ⟨7, 1, 1⟩, ⟨8, 1, 2⟩, ⟨9, 1, 1⟩, ⟨10, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [6, 1, 1]. -/
@[expose] def entry_8_20_18 : Entry :=
  ⟨[mkBlock 0 5 5, mkBlock 0 1 0, mkBlock 1 7 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [6, 2]. -/
@[expose] def entry_8_20_19 : Entry :=
  ⟨[mkBlock 0 5 5, mkBlock 0 4 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨4, 0, 1⟩, ⟨4, 1, 1⟩, ⟨5, 1, 1⟩, ⟨6, 1, 1⟩, ⟨7, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [7, 1], column [7, 1]. -/
@[expose] def entry_8_20_20 : Entry :=
  ⟨[mkBlock 0 6 5, mkBlock 0 4 0, mkBlock 0 1 0], [⟨0, 0, 1⟩, ⟨3, 1, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [7, 1]. -/
@[expose] def row_8_20 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_20_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_20_1), ([2, 2, 1, 1, 1, 1], entry_8_20_2), ([2, 2, 2, 1, 1], entry_8_20_3), ([2, 2, 2, 2], entry_8_20_4), ([3, 1, 1, 1, 1, 1], entry_8_20_5), ([3, 2, 1, 1, 1], entry_8_20_6), ([3, 2, 2, 1], entry_8_20_7), ([3, 3, 1, 1], entry_8_20_8), ([3, 3, 2], entry_8_20_9), ([4, 1, 1, 1, 1], entry_8_20_10), ([4, 2, 1, 1], entry_8_20_11), ([4, 2, 2], entry_8_20_12), ([4, 3, 1], entry_8_20_13), ([4, 4], entry_8_20_14), ([5, 1, 1, 1], entry_8_20_15), ([5, 2, 1], entry_8_20_16), ([5, 3], entry_8_20_17), ([6, 1, 1], entry_8_20_18), ([6, 2], entry_8_20_19), ([7, 1], entry_8_20_20)]⟩

/-- Character column for cycle type [7, 1]. -/
@[expose] def chi_8_20 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 2, 1, 1, 1, 1], -1), ([3, 2, 1, 1, 1], 1), ([4, 2, 1, 1], -1), ([5, 2, 1], 1), ([6, 2], -1), ([8], 1)]

/-- Degree 8, row [8], column [1, 1, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_21_0 : Entry :=
  ⟨[mkBlock 0 1 7], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [2, 1, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_21_1 : Entry :=
  ⟨[mkBlock 0 2 7], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩, ⟨6, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [2, 2, 1, 1, 1, 1]. -/
@[expose] def entry_8_21_2 : Entry :=
  ⟨[mkBlock 0 2 6, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 2⟩, ⟨4, 0, 2⟩, ⟨5, 0, 3⟩, ⟨6, 0, 2⟩, ⟨7, 0, 3⟩, ⟨8, 0, 2⟩, ⟨9, 0, 2⟩, ⟨10, 0, 1⟩, ⟨11, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [2, 2, 2, 1, 1]. -/
@[expose] def entry_8_21_3 : Entry :=
  ⟨[mkBlock 0 2 5, mkBlock 0 1 1], [⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 2⟩, ⟨5, 0, 2⟩, ⟨6, 0, 3⟩, ⟨7, 0, 3⟩, ⟨8, 0, 4⟩, ⟨9, 0, 3⟩, ⟨10, 0, 3⟩, ⟨11, 0, 2⟩, ⟨12, 0, 2⟩, ⟨13, 0, 1⟩, ⟨14, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [2, 2, 2, 2]. -/
@[expose] def entry_8_21_4 : Entry :=
  ⟨[mkBlock 0 2 4, mkBlock 0 1 2], [⟨3, 0, 1⟩, ⟨5, 0, 1⟩, ⟨6, 0, 1⟩, ⟨7, 0, 2⟩, ⟨8, 0, 1⟩, ⟨9, 0, 2⟩, ⟨10, 0, 1⟩, ⟨11, 0, 2⟩, ⟨12, 0, 1⟩, ⟨13, 0, 1⟩, ⟨15, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [3, 1, 1, 1, 1, 1]. -/
@[expose] def entry_8_21_5 : Entry :=
  ⟨[mkBlock 0 3 7], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨4, 0, 3⟩, ⟨5, 0, 3⟩, ⟨6, 0, 3⟩, ⟨7, 0, 2⟩, ⟨8, 0, 2⟩, ⟨9, 0, 1⟩, ⟨10, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [3, 2, 1, 1, 1]. -/
@[expose] def entry_8_21_6 : Entry :=
  ⟨[mkBlock 0 3 6, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 3⟩, ⟨4, 0, 5⟩, ⟨5, 0, 6⟩, ⟨6, 0, 7⟩, ⟨7, 0, 8⟩, ⟨8, 0, 8⟩, ⟨9, 0, 7⟩, ⟨10, 0, 6⟩, ⟨11, 0, 5⟩, ⟨12, 0, 3⟩, ⟨13, 0, 2⟩, ⟨14, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [3, 2, 2, 1]. -/
@[expose] def entry_8_21_7 : Entry :=
  ⟨[mkBlock 0 3 5, mkBlock 0 1 1], [⟨2, 0, 1⟩, ⟨3, 0, 2⟩, ⟨4, 0, 3⟩, ⟨5, 0, 4⟩, ⟨6, 0, 6⟩, ⟨7, 0, 7⟩, ⟨8, 0, 8⟩, ⟨9, 0, 8⟩, ⟨10, 0, 8⟩, ⟨11, 0, 7⟩, ⟨12, 0, 6⟩, ⟨13, 0, 4⟩, ⟨14, 0, 3⟩, ⟨15, 0, 2⟩, ⟨16, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [3, 3, 1, 1]. -/
@[expose] def entry_8_21_8 : Entry :=
  ⟨[mkBlock 0 3 5, mkBlock 0 2 1], [⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 3⟩, ⟨5, 0, 3⟩, ⟨6, 0, 5⟩, ⟨7, 0, 5⟩, ⟨8, 0, 7⟩, ⟨9, 0, 6⟩, ⟨10, 0, 7⟩, ⟨11, 0, 5⟩, ⟨12, 0, 5⟩, ⟨13, 0, 3⟩, ⟨14, 0, 3⟩, ⟨15, 0, 1⟩, ⟨16, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [3, 3, 2]. -/
@[expose] def entry_8_21_9 : Entry :=
  ⟨[mkBlock 0 3 4, mkBlock 0 2 2], [⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 2⟩, ⟨6, 0, 2⟩, ⟨7, 0, 4⟩, ⟨8, 0, 4⟩, ⟨9, 0, 5⟩, ⟨10, 0, 4⟩, ⟨11, 0, 5⟩, ⟨12, 0, 4⟩, ⟨13, 0, 4⟩, ⟨14, 0, 2⟩, ⟨15, 0, 2⟩, ⟨16, 0, 1⟩, ⟨17, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [4, 1, 1, 1, 1]. -/
@[expose] def entry_8_21_10 : Entry :=
  ⟨[mkBlock 0 4 7], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 3⟩, ⟨4, 0, 4⟩, ⟨5, 0, 4⟩, ⟨6, 0, 5⟩, ⟨7, 0, 4⟩, ⟨8, 0, 4⟩, ⟨9, 0, 3⟩, ⟨10, 0, 2⟩, ⟨11, 0, 1⟩, ⟨12, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [4, 2, 1, 1]. -/
@[expose] def entry_8_21_11 : Entry :=
  ⟨[mkBlock 0 4 6, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 4⟩, ⟨4, 0, 5⟩, ⟨5, 0, 8⟩, ⟨6, 0, 9⟩, ⟨7, 0, 11⟩, ⟨8, 0, 10⟩, ⟨9, 0, 11⟩, ⟨10, 0, 9⟩, ⟨11, 0, 8⟩, ⟨12, 0, 5⟩, ⟨13, 0, 4⟩, ⟨14, 0, 2⟩, ⟨15, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [4, 2, 2]. -/
@[expose] def entry_8_21_12 : Entry :=
  ⟨[mkBlock 0 4 5, mkBlock 0 1 1], [⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 3⟩, ⟨5, 0, 3⟩, ⟨6, 0, 5⟩, ⟨7, 0, 5⟩, ⟨8, 0, 7⟩, ⟨9, 0, 6⟩, ⟨10, 0, 7⟩, ⟨11, 0, 5⟩, ⟨12, 0, 5⟩, ⟨13, 0, 3⟩, ⟨14, 0, 3⟩, ⟨15, 0, 1⟩, ⟨16, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [4, 3, 1]. -/
@[expose] def entry_8_21_13 : Entry :=
  ⟨[mkBlock 0 4 5, mkBlock 0 2 1], [⟨2, 0, 1⟩, ⟨3, 0, 2⟩, ⟨4, 0, 3⟩, ⟨5, 0, 4⟩, ⟨6, 0, 6⟩, ⟨7, 0, 7⟩, ⟨8, 0, 8⟩, ⟨9, 0, 8⟩, ⟨10, 0, 8⟩, ⟨11, 0, 7⟩, ⟨12, 0, 6⟩, ⟨13, 0, 4⟩, ⟨14, 0, 3⟩, ⟨15, 0, 2⟩, ⟨16, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [4, 4]. -/
@[expose] def entry_8_21_14 : Entry :=
  ⟨[mkBlock 0 4 4, mkBlock 0 3 2], [⟨3, 0, 1⟩, ⟨5, 0, 1⟩, ⟨6, 0, 1⟩, ⟨7, 0, 2⟩, ⟨8, 0, 1⟩, ⟨9, 0, 2⟩, ⟨10, 0, 1⟩, ⟨11, 0, 2⟩, ⟨12, 0, 1⟩, ⟨13, 0, 1⟩, ⟨15, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [5, 1, 1, 1]. -/
@[expose] def entry_8_21_15 : Entry :=
  ⟨[mkBlock 0 5 7], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 3⟩, ⟨4, 0, 4⟩, ⟨5, 0, 4⟩, ⟨6, 0, 5⟩, ⟨7, 0, 4⟩, ⟨8, 0, 4⟩, ⟨9, 0, 3⟩, ⟨10, 0, 2⟩, ⟨11, 0, 1⟩, ⟨12, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [5, 2, 1]. -/
@[expose] def entry_8_21_16 : Entry :=
  ⟨[mkBlock 0 5 6, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 3⟩, ⟨4, 0, 5⟩, ⟨5, 0, 6⟩, ⟨6, 0, 7⟩, ⟨7, 0, 8⟩, ⟨8, 0, 8⟩, ⟨9, 0, 7⟩, ⟨10, 0, 6⟩, ⟨11, 0, 5⟩, ⟨12, 0, 3⟩, ⟨13, 0, 2⟩, ⟨14, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [5, 3]. -/
@[expose] def entry_8_21_17 : Entry :=
  ⟨[mkBlock 0 5 5, mkBlock 0 2 1], [⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 2⟩, ⟨5, 0, 2⟩, ⟨6, 0, 3⟩, ⟨7, 0, 3⟩, ⟨8, 0, 4⟩, ⟨9, 0, 3⟩, ⟨10, 0, 3⟩, ⟨11, 0, 2⟩, ⟨12, 0, 2⟩, ⟨13, 0, 1⟩, ⟨14, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [6, 1, 1]. -/
@[expose] def entry_8_21_18 : Entry :=
  ⟨[mkBlock 0 6 7], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨4, 0, 3⟩, ⟨5, 0, 3⟩, ⟨6, 0, 3⟩, ⟨7, 0, 2⟩, ⟨8, 0, 2⟩, ⟨9, 0, 1⟩, ⟨10, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [6, 2]. -/
@[expose] def entry_8_21_19 : Entry :=
  ⟨[mkBlock 0 6 6, mkBlock 0 1 0], [⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 2⟩, ⟨4, 0, 2⟩, ⟨5, 0, 3⟩, ⟨6, 0, 2⟩, ⟨7, 0, 3⟩, ⟨8, 0, 2⟩, ⟨9, 0, 2⟩, ⟨10, 0, 1⟩, ⟨11, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [7, 1]. -/
@[expose] def entry_8_21_20 : Entry :=
  ⟨[mkBlock 0 7 7], [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩, ⟨5, 0, 1⟩, ⟨6, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- Degree 8, row [8], column [8]. -/
@[expose] def entry_8_21_21 : Entry :=
  ⟨[mkBlock 0 8 7], [⟨0, 0, 1⟩], [⟨1, 0, 0, []⟩]⟩

/-- The cleared row for [8]. -/
@[expose] def row_8_21 : Row :=
  ⟨1, [([1, 1, 1, 1, 1, 1, 1, 1], entry_8_21_0), ([2, 1, 1, 1, 1, 1, 1], entry_8_21_1), ([2, 2, 1, 1, 1, 1], entry_8_21_2), ([2, 2, 2, 1, 1], entry_8_21_3), ([2, 2, 2, 2], entry_8_21_4), ([3, 1, 1, 1, 1, 1], entry_8_21_5), ([3, 2, 1, 1, 1], entry_8_21_6), ([3, 2, 2, 1], entry_8_21_7), ([3, 3, 1, 1], entry_8_21_8), ([3, 3, 2], entry_8_21_9), ([4, 1, 1, 1, 1], entry_8_21_10), ([4, 2, 1, 1], entry_8_21_11), ([4, 2, 2], entry_8_21_12), ([4, 3, 1], entry_8_21_13), ([4, 4], entry_8_21_14), ([5, 1, 1, 1], entry_8_21_15), ([5, 2, 1], entry_8_21_16), ([5, 3], entry_8_21_17), ([6, 1, 1], entry_8_21_18), ([6, 2], entry_8_21_19), ([7, 1], entry_8_21_20), ([8], entry_8_21_21)]⟩

/-- Character column for cycle type [8]. -/
@[expose] def chi_8_21 : List (Shape × ℤ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], -1), ([2, 1, 1, 1, 1, 1, 1], 1), ([3, 1, 1, 1, 1, 1], -1), ([4, 1, 1, 1, 1], 1), ([5, 1, 1, 1], -1), ([6, 1, 1], 1), ([7, 1], -1), ([8], 1)]

/-- Integer certificate data in degree 8. -/
@[expose] def table8 : Table :=
  ⟨shapes8, [([1, 1, 1, 1, 1, 1, 1, 1], row_8_0), ([2, 1, 1, 1, 1, 1, 1], row_8_1), ([2, 2, 1, 1, 1, 1], row_8_2), ([2, 2, 2, 1, 1], row_8_3), ([2, 2, 2, 2], row_8_4), ([3, 1, 1, 1, 1, 1], row_8_5), ([3, 2, 1, 1, 1], row_8_6), ([3, 2, 2, 1], row_8_7), ([3, 3, 1, 1], row_8_8), ([3, 3, 2], row_8_9), ([4, 1, 1, 1, 1], row_8_10), ([4, 2, 1, 1], row_8_11), ([4, 2, 2], row_8_12), ([4, 3, 1], row_8_13), ([4, 4], row_8_14), ([5, 1, 1, 1], row_8_15), ([5, 2, 1], row_8_16), ([5, 3], row_8_17), ([6, 1, 1], row_8_18), ([6, 2], row_8_19), ([7, 1], row_8_20), ([8], row_8_21)], [([1, 1, 1, 1, 1, 1, 1, 1], chi_8_0), ([2, 1, 1, 1, 1, 1, 1], chi_8_1), ([2, 2, 1, 1, 1, 1], chi_8_2), ([2, 2, 2, 1, 1], chi_8_3), ([2, 2, 2, 2], chi_8_4), ([3, 1, 1, 1, 1, 1], chi_8_5), ([3, 2, 1, 1, 1], chi_8_6), ([3, 2, 2, 1], chi_8_7), ([3, 3, 1, 1], chi_8_8), ([3, 3, 2], chi_8_9), ([4, 1, 1, 1, 1], chi_8_10), ([4, 2, 1, 1], chi_8_11), ([4, 2, 2], chi_8_12), ([4, 3, 1], chi_8_13), ([4, 4], chi_8_14), ([5, 1, 1, 1], chi_8_15), ([5, 2, 1], chi_8_16), ([5, 3], chi_8_17), ([6, 1, 1], chi_8_18), ([6, 2], chi_8_19), ([7, 1], chi_8_20), ([8], chi_8_21)]⟩

/-- All finite checks in degree 8 for row [1, 1, 1, 1, 1, 1, 1, 1]. -/
theorem rowChecked_8_0 : table8.checkRow 8 [1, 1, 1, 1, 1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [2, 1, 1, 1, 1, 1, 1]. -/
theorem rowChecked_8_1 : table8.checkRow 8 [2, 1, 1, 1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [2, 2, 1, 1, 1, 1]. -/
theorem rowChecked_8_2 : table8.checkRow 8 [2, 2, 1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [2, 2, 2, 1, 1]. -/
theorem rowChecked_8_3 : table8.checkRow 8 [2, 2, 2, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [2, 2, 2, 2]. -/
theorem rowChecked_8_4 : table8.checkRow 8 [2, 2, 2, 2] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [3, 1, 1, 1, 1, 1]. -/
theorem rowChecked_8_5 : table8.checkRow 8 [3, 1, 1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [3, 2, 1, 1, 1]. -/
theorem rowChecked_8_6 : table8.checkRow 8 [3, 2, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [3, 2, 2, 1]. -/
theorem rowChecked_8_7 : table8.checkRow 8 [3, 2, 2, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [3, 3, 1, 1]. -/
theorem rowChecked_8_8 : table8.checkRow 8 [3, 3, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [3, 3, 2]. -/
theorem rowChecked_8_9 : table8.checkRow 8 [3, 3, 2] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [4, 1, 1, 1, 1]. -/
theorem rowChecked_8_10 : table8.checkRow 8 [4, 1, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [4, 2, 1, 1]. -/
theorem rowChecked_8_11 : table8.checkRow 8 [4, 2, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [4, 2, 2]. -/
theorem rowChecked_8_12 : table8.checkRow 8 [4, 2, 2] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [4, 3, 1]. -/
theorem rowChecked_8_13 : table8.checkRow 8 [4, 3, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [4, 4]. -/
theorem rowChecked_8_14 : table8.checkRow 8 [4, 4] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [5, 1, 1, 1]. -/
theorem rowChecked_8_15 : table8.checkRow 8 [5, 1, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [5, 2, 1]. -/
theorem rowChecked_8_16 : table8.checkRow 8 [5, 2, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [5, 3]. -/
theorem rowChecked_8_17 : table8.checkRow 8 [5, 3] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [6, 1, 1]. -/
theorem rowChecked_8_18 : table8.checkRow 8 [6, 1, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [6, 2]. -/
theorem rowChecked_8_19 : table8.checkRow 8 [6, 2] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [7, 1]. -/
theorem rowChecked_8_20 : table8.checkRow 8 [7, 1] = true := by
  decide +kernel

/-- All finite checks in degree 8 for row [8]. -/
theorem rowChecked_8_21 : table8.checkRow 8 [8] = true := by
  decide +kernel

/-- The complete list of degree-8 rows satisfies the certificate checks. -/
theorem checked8 : table8.Checked 8 := by
  intro μ hm
  change μ ∈ [[1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1], [2, 2, 2, 2], [3, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1], [3, 2, 2, 1], [3, 3, 1, 1], [3, 3, 2], [4, 1, 1, 1, 1], [4, 2, 1, 1], [4, 2, 2], [4, 3, 1], [4, 4], [5, 1, 1, 1], [5, 2, 1], [5, 3], [6, 1, 1], [6, 2], [7, 1], [8]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowChecked_8_0
  · exact rowChecked_8_1
  · exact rowChecked_8_2
  · exact rowChecked_8_3
  · exact rowChecked_8_4
  · exact rowChecked_8_5
  · exact rowChecked_8_6
  · exact rowChecked_8_7
  · exact rowChecked_8_8
  · exact rowChecked_8_9
  · exact rowChecked_8_10
  · exact rowChecked_8_11
  · exact rowChecked_8_12
  · exact rowChecked_8_13
  · exact rowChecked_8_14
  · exact rowChecked_8_15
  · exact rowChecked_8_16
  · exact rowChecked_8_17
  · exact rowChecked_8_18
  · exact rowChecked_8_19
  · exact rowChecked_8_20
  · exact rowChecked_8_21

end LeanSF.HKOYEPositivity.Certificate

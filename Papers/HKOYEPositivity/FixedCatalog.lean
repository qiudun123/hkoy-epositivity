module

public import Papers.HKOYEPositivity.FixedBlocks

/-! # Fixed-multiset expansions through degree six

All q-shifts are allowed. Every successful pair has a certificate with
exactly the upper-leg multiset and zero t-shift in every term.
-/

public section

namespace LeanSF.HKOYEPositivity.Certificate.Separation

/-- All nonzero positive cases in degree 0. -/
@[expose] def catalog0 : Catalog :=
  [(([], []), ⟨1, [⟨1, 0, 0, []⟩]⟩)]

/-- Verify the complete degree-0 table. -/
theorem fixedCheck0 : allPairsCheck catalog0 0 = true := by
  decide +kernel

/-- All nonzero positive cases in degree 1. -/
@[expose] def catalog1 : Catalog :=
  [(([1], [1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0]⟩]⟩)]

/-- Verify the complete degree-1 table. -/
theorem fixedCheck1 : allPairsCheck catalog1 1 = true := by
  decide +kernel

/-- All nonzero positive cases in degree 2. -/
@[expose] def catalog2 : Catalog :=
  [(([1, 1], [1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 1 2 0]⟩]⟩),
   (([2], [2]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 1]⟩]⟩),
   (([2], [1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1]⟩]⟩)]

/-- Verify the complete degree-2 table. -/
theorem fixedCheck2 : allPairsCheck catalog2 2 = true := by
  decide +kernel

/-- All nonzero positive cases in degree 3. -/
@[expose] def catalog3 : Catalog :=
  [(([1, 1, 1], [1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0]⟩]⟩),
   (([2, 1], [2, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0]⟩]⟩),
   (([2, 1], [1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 2 0]⟩]⟩),
   (([3], [3]), ⟨1, [⟨1, 0, 0, [mkBlock 0 3 2]⟩]⟩),
   (([3], [2, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 3 0, mkBlock 0 1 1]⟩, ⟨1, 1, 0, [mkBlock 0 1 1, mkBlock 0 1 0]⟩]⟩),
   (([3], [1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2]⟩]⟩)]

/-- Verify the complete degree-3 table. -/
theorem fixedCheck3 : allPairsCheck catalog3 3 = true := by
  decide +kernel

/-- All nonzero positive cases in degree 4. -/
@[expose] def catalog4 : Catalog :=
  [(([1, 1, 1, 1], [1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 4 0]⟩]⟩),
   (([2, 1, 1], [2, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 4 0]⟩]⟩),
   (([2, 1, 1], [1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 2 0, mkBlock 2 3 0]⟩]⟩),
   (([2, 2], [2, 2]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 1, mkBlock 1 3 1]⟩]⟩),
   (([2, 2], [2, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 3 1]⟩]⟩),
   (([2, 2], [1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 2 1]⟩]⟩),
   (([3, 1], [3, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 4 0]⟩]⟩),
   (([3, 1], [2, 2]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 4 0]⟩]⟩),
   (([3, 1], [2, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 2 0]⟩]⟩),
   (([3, 1], [1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 1 2 0]⟩]⟩),
   (([4], [4]), ⟨1, [⟨1, 0, 0, [mkBlock 0 4 3]⟩]⟩),
   (([4], [3, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 4 1, mkBlock 0 1 1]⟩, ⟨1, 1, 0, [mkBlock 0 4 0, mkBlock 0 1 1, mkBlock 0 1 0]⟩, ⟨1, 2, 0, [mkBlock 0 2 2, mkBlock 0 1 0]⟩]⟩),
   (([4], [2, 2]), ⟨1, [⟨1, 1, 0, [mkBlock 0 3 3]⟩, ⟨1, 1, 0, [mkBlock 0 2 3]⟩]⟩),
   (([4], [2, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 3 1, mkBlock 0 0 1]⟩, ⟨1, 0, 0, [mkBlock 0 3 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 2, mkBlock 0 0 0]⟩]⟩),
   (([4], [1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 3]⟩]⟩)]

/-- Verify the complete degree-4 table. -/
theorem fixedCheck4 : allPairsCheck catalog4 4 = true := by
  decide +kernel

/-- All nonzero positive cases in degree 5. -/
@[expose] def catalog5 : Catalog :=
  [(([1, 1, 1, 1, 1], [1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 4 0, mkBlock 4 5 0]⟩]⟩),
   (([2, 1, 1, 1], [2, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 5 0]⟩]⟩),
   (([2, 1, 1, 1], [1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 4 0]⟩]⟩),
   (([2, 2, 1], [2, 2, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 1, mkBlock 2 4 0]⟩]⟩),
   (([2, 2, 1], [2, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 2 0, mkBlock 1 2 0, mkBlock 2 4 0]⟩]⟩),
   (([2, 2, 1], [1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 2 1, mkBlock 2 3 0]⟩]⟩),
   (([3, 1, 1], [3, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 5 0]⟩]⟩),
   (([3, 1, 1], [2, 2, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 5 0]⟩]⟩),
   (([3, 1, 1], [2, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 2, mkBlock 1 2 0, mkBlock 2 4 0]⟩, ⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 2 4 0]⟩]⟩),
   (([3, 1, 1], [1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 1 2 0, mkBlock 2 3 0]⟩]⟩),
   (([3, 2], [3, 2]), ⟨2, [⟨1, 0, 0, [mkBlock 0 2 1, mkBlock 0 2 0, mkBlock 1 4 0, mkBlock 1 2 0]⟩, ⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 4 0, mkBlock 1 4 0]⟩]⟩),
   (([3, 2], [3, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 4 1]⟩]⟩),
   (([3, 2], [2, 2, 1]), ⟨2, [⟨1, 0, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 1 3 1]⟩, ⟨2, 0, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 1 3 0, mkBlock 1 3 0]⟩, ⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 4 1]⟩]⟩),
   (([3, 2], [2, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 1 3 0, mkBlock 1 3 0]⟩, ⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 1 3 0, mkBlock 1 1 0]⟩]⟩),
   (([3, 2], [1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 1 2 1]⟩]⟩),
   (([4, 1], [4, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 3 2, mkBlock 0 1 0, mkBlock 1 5 0]⟩]⟩),
   (([4, 1], [3, 2]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 5 0]⟩]⟩),
   (([4, 1], [3, 1, 1]), ⟨2, [⟨1, 0, 0, [mkBlock 0 2 2, mkBlock 0 2 0, mkBlock 1 4 0]⟩, ⟨1, 0, 0, [mkBlock 0 2 2, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨1, 2, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 2, mkBlock 0 2 0, mkBlock 1 4 0]⟩, ⟨1, 0, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 2, mkBlock 0 0 0, mkBlock 1 3 0]⟩]⟩),
   (([4, 1], [2, 2, 1]), ⟨6, [⟨2, 1, 0, [mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 1 5 0]⟩, ⟨2, 2, 0, [mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 1 4 0]⟩, ⟨2, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 1 4 0]⟩, ⟨1, 0, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨1, 0, 0, [mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨4, 1, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨1, 1, 0, [mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 0]⟩, ⟨2, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 1 5 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 4 0]⟩]⟩),
   (([4, 1], [2, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 2 0]⟩, ⟨1, 2, 0, [mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 3 0]⟩]⟩),
   (([4, 1], [1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 3, mkBlock 1 2 0]⟩]⟩),
   (([5], [5]), ⟨1, [⟨1, 0, 0, [mkBlock 0 5 4]⟩]⟩),
   (([5], [4, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 4 2, mkBlock 0 3 0, mkBlock 0 0 0]⟩, ⟨1, 0, 0, [mkBlock 0 5 0, mkBlock 0 3 1, mkBlock 0 0 1]⟩, ⟨1, 1, 0, [mkBlock 0 3 3, mkBlock 0 3 0]⟩, ⟨1, 3, 0, [mkBlock 0 3 1, mkBlock 0 3 1, mkBlock 0 0 0]⟩]⟩),
   (([5], [3, 2]), ⟨2, [⟨2, 1, 0, [mkBlock 0 4 4]⟩, ⟨1, 2, 0, [mkBlock 0 5 0, mkBlock 0 2 2, mkBlock 0 2 0]⟩, ⟨1, 1, 0, [mkBlock 0 3 1, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨1, 1, 0, [mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨1, 4, 0, [mkBlock 0 2 2, mkBlock 0 2 1]⟩, ⟨1, 2, 0, [mkBlock 0 3 3, mkBlock 0 1 0]⟩, ⟨1, 1, 0, [mkBlock 0 4 1, mkBlock 0 1 2]⟩, ⟨1, 2, 0, [mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 0 0]⟩, ⟨1, 5, 0, [mkBlock 0 3 3, mkBlock 0 1 0]⟩]⟩),
   (([5], [3, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 1 2]⟩, ⟨1, 1, 0, [mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨1, 1, 0, [mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 0 0]⟩, ⟨1, 1, 0, [mkBlock 0 3 1, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨1, 3, 0, [mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 1 0]⟩, ⟨1, 4, 0, [mkBlock 0 3 4]⟩]⟩),
   (([5], [2, 2, 1]), ⟨2, [⟨2, 1, 0, [mkBlock 0 5 0, mkBlock 0 2 3]⟩, ⟨1, 1, 0, [mkBlock 0 2 4]⟩, ⟨1, 2, 0, [mkBlock 0 4 0, mkBlock 0 1 2, mkBlock 0 1 0]⟩, ⟨2, 3, 0, [mkBlock 0 2 3, mkBlock 0 1 0]⟩, ⟨1, 1, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 1]⟩, ⟨1, 2, 0, [mkBlock 0 2 4]⟩, ⟨1, 2, 0, [mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 1]⟩]⟩),
   (([5], [2, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 3 0, mkBlock 0 1 3]⟩, ⟨1, 1, 0, [mkBlock 0 4 0, mkBlock 0 1 3]⟩, ⟨1, 1, 0, [mkBlock 0 1 3, mkBlock 0 0 0]⟩, ⟨1, 3, 0, [mkBlock 0 1 3, mkBlock 0 1 0]⟩]⟩),
   (([5], [1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 4]⟩]⟩)]

/-- Verify the complete degree-5 table. -/
theorem fixedCheck5 : allPairsCheck catalog5 5 = true := by
  decide +kernel

/-- All nonzero positive cases in degree 6. -/
@[expose] def catalog6 : Catalog :=
  [(([1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 4 0, mkBlock 4 5 0, mkBlock 5 6 0]⟩]⟩),
   (([2, 1, 1, 1, 1], [2, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 4 0, mkBlock 4 6 0]⟩]⟩),
   (([2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 4 0, mkBlock 4 5 0]⟩]⟩),
   (([2, 2, 1, 1], [2, 2, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 1 2 0, mkBlock 2 4 0, mkBlock 3 5 0]⟩]⟩),
   (([2, 2, 1, 1], [2, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 2 0, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 5 0]⟩]⟩),
   (([2, 2, 1, 1], [1, 1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 2 1, mkBlock 2 3 0, mkBlock 3 4 0]⟩]⟩),
   (([2, 2, 2], [2, 2, 2]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 1, mkBlock 1 3 1, mkBlock 2 4 1]⟩]⟩),
   (([2, 2, 2], [2, 2, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 3 1, mkBlock 2 4 1]⟩]⟩),
   (([2, 2, 2], [2, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 2 1, mkBlock 2 4 1]⟩]⟩),
   (([2, 2, 2], [1, 1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 1 2 1, mkBlock 2 3 1]⟩]⟩),
   (([3, 1, 1, 1], [3, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 1, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 6 0]⟩]⟩),
   (([3, 1, 1, 1], [2, 2, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 6 0]⟩]⟩),
   (([3, 1, 1, 1], [2, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 5 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 5 0]⟩]⟩),
   (([3, 1, 1, 1], [1, 1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 1 2 0, mkBlock 2 3 0, mkBlock 3 4 0]⟩]⟩),
   (([3, 2, 1], [3, 2, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0, mkBlock 1 3 0, mkBlock 2 5 0]⟩]⟩),
   (([3, 2, 1], [3, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 1, mkBlock 2 5 0]⟩]⟩),
   (([3, 2, 1], [2, 2, 2]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 3 1, mkBlock 2 5 0]⟩]⟩),
   (([3, 2, 1], [2, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 1 2 0, mkBlock 2 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 1 2 0, mkBlock 2 4 0]⟩]⟩),
   (([3, 2, 1], [1, 1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 1 2 1, mkBlock 2 3 0]⟩]⟩),
   (([3, 3], [3, 3]), ⟨2, [⟨1, 0, 0, [mkBlock 0 3 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 4 0, mkBlock 1 4 0, mkBlock 1 2 0]⟩, ⟨1, 0, 0, [mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 1 4 0, mkBlock 1 2 0, mkBlock 1 2 0]⟩]⟩),
   (([3, 3], [3, 2, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 2, mkBlock 1 4 0, mkBlock 1 4 0, mkBlock 1 2 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 2, mkBlock 1 4 0, mkBlock 1 2 0, mkBlock 1 2 0]⟩]⟩),
   (([3, 3], [3, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 1 4 2]⟩]⟩),
   (([3, 3], [2, 2, 2]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 1 4 2]⟩]⟩),
   (([3, 3], [2, 2, 1, 1]), ⟨2, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 1 4 2]⟩, ⟨1, 0, 0, [mkBlock 0 2 1, mkBlock 0 2 0, mkBlock 1 3 1, mkBlock 1 0 0]⟩, ⟨2, 1, 0, [mkBlock 0 1 2, mkBlock 1 3 1, mkBlock 1 2 0]⟩, ⟨2, 2, 0, [mkBlock 0 2 2, mkBlock 1 3 1, mkBlock 1 2 0]⟩]⟩),
   (([3, 3], [2, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 1 3 2]⟩, ⟨1, 0, 0, [mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 3 2]⟩]⟩),
   (([3, 3], [1, 1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 1 2 2]⟩]⟩),
   (([4, 1, 1], [4, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 3 2, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩]⟩),
   (([4, 1, 1], [3, 2, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩]⟩),
   (([4, 1, 1], [3, 1, 1, 1]), ⟨3, [⟨2, 0, 0, [mkBlock 0 2 2, mkBlock 0 2 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨2, 0, 0, [mkBlock 0 2 2, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 2 5 0]⟩, ⟨1, 0, 0, [mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 2 3 0]⟩, ⟨2, 1, 0, [mkBlock 0 2 2, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 2 5 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 2, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 2 4 0]⟩]⟩),
   (([4, 1, 1], [2, 2, 2]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 6 0]⟩]⟩),
   (([4, 1, 1], [2, 2, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 1 2 0, mkBlock 2 6 0]⟩, ⟨1, 2, 0, [mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 1 2 0, mkBlock 2 3 0]⟩]⟩),
   (([4, 1, 1], [2, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 2 0, mkBlock 2 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 3, mkBlock 1 2 0, mkBlock 2 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 2, mkBlock 0 0 0, mkBlock 1 2 0, mkBlock 2 4 0]⟩]⟩),
   (([4, 1, 1], [1, 1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 3, mkBlock 1 2 0, mkBlock 2 3 0]⟩]⟩),
   (([4, 2], [4, 2]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 1, mkBlock 0 2 1, mkBlock 1 5 1]⟩]⟩),
   (([4, 2], [4, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 5 1]⟩]⟩),
   (([4, 2], [3, 3]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 5 1]⟩]⟩),
   (([4, 2], [3, 2, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 5 1]⟩, ⟨1, 0, 0, [mkBlock 0 2 2, mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 4 0]⟩, ⟨1, 0, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 4 1]⟩]⟩),
   (([4, 2], [3, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 2 3, mkBlock 1 4 1]⟩, ⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 0 0 0, mkBlock 1 4 1]⟩, ⟨1, 1, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 1 4 1]⟩]⟩),
   (([4, 2], [2, 2, 1, 1]), ⟨2, [⟨1, 0, 0, [mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 4 0, mkBlock 1 4 0]⟩, ⟨1, 0, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 1 4 0, mkBlock 1 2 0]⟩, ⟨2, 0, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 4 0]⟩, ⟨2, 1, 0, [mkBlock 0 1 2, mkBlock 0 0 0, mkBlock 1 3 1]⟩, ⟨2, 1, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0, mkBlock 1 2 0]⟩]⟩),
   (([4, 2], [2, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 3, mkBlock 1 3 1]⟩, ⟨1, 1, 0, [mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 3 1]⟩, ⟨1, 2, 0, [mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 3 1]⟩]⟩),
   (([4, 2], [1, 1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 3, mkBlock 1 2 1]⟩]⟩),
   (([5, 1], [5, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 4 3, mkBlock 0 1 0, mkBlock 1 6 0]⟩]⟩),
   (([5, 1], [4, 2]), ⟨2, [⟨1, 0, 0, [mkBlock 0 4 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 6 0]⟩, ⟨1, 1, 0, [mkBlock 0 4 0, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 6 0]⟩, ⟨1, 2, 0, [mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 1 6 0]⟩, ⟨1, 0, 0, [mkBlock 0 3 4, mkBlock 1 6 0]⟩, ⟨1, 0, 0, [mkBlock 0 3 3, mkBlock 0 3 0, mkBlock 1 6 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 2, mkBlock 0 2 1, mkBlock 1 6 0]⟩]⟩),
   (([5, 1], [4, 1, 1]), ⟨3, [⟨1, 0, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 1 4 0]⟩, ⟨1, 0, 0, [mkBlock 0 4 1, mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 2, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨1, 0, 0, [mkBlock 0 3 3, mkBlock 0 3 0, mkBlock 1 6 0]⟩, ⟨1, 0, 0, [mkBlock 0 4 0, mkBlock 0 2 2, mkBlock 0 2 0, mkBlock 1 6 0]⟩, ⟨1, 1, 0, [mkBlock 0 3 3, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨1, 3, 0, [mkBlock 0 3 3, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨1, 2, 0, [mkBlock 0 3 3, mkBlock 0 3 0, mkBlock 1 3 0]⟩, ⟨1, 1, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 1 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 2, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨1, 0, 0, [mkBlock 0 2 2, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨1, 0, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 1 4 0]⟩]⟩),
   (([5, 1], [3, 3]), ⟨1, [⟨1, 1, 0, [mkBlock 0 4 0, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 6 0]⟩, ⟨1, 2, 0, [mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 6 0]⟩]⟩),
   (([5, 1], [3, 2, 1]), ⟨3891, [⟨1358, 0, 0, [mkBlock 0 2 2, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨929, 0, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨1309, 2, 0, [mkBlock 0 4 0, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨3795, 1, 0, [mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨3593, 0, 0, [mkBlock 0 3 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨629, 1, 0, [mkBlock 0 3 3, mkBlock 0 3 0, mkBlock 1 3 0]⟩, ⟨948, 2, 0, [mkBlock 0 2 3, mkBlock 0 2 0, mkBlock 1 5 0]⟩, ⟨1157, 4, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨367, 4, 0, [mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 4 0]⟩, ⟨480, 3, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 6 0]⟩, ⟨472, 2, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 6 0]⟩, ⟨329, 5, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨228, 5, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 4 0]⟩, ⟨192, 1, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨146, 3, 0, [mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 1 3 0]⟩, ⟨1391, 1, 0, [mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 1 6 0]⟩, ⟨681, 0, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨669, 1, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨129, 3, 0, [mkBlock 0 2 3, mkBlock 0 2 0, mkBlock 1 4 0]⟩, ⟨997, 2, 0, [mkBlock 0 2 2, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨2485, 2, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨735, 1, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨625, 0, 0, [mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨727, 1, 0, [mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨196, 2, 0, [mkBlock 0 4 0, mkBlock 0 2 2, mkBlock 0 2 0, mkBlock 1 3 0]⟩, ⟨113, 5, 0, [mkBlock 0 2 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0]⟩, ⟨80, 2, 0, [mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨80, 0, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 2, mkBlock 1 4 0]⟩, ⟨2980, 0, 0, [mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨2814, 1, 0, [mkBlock 0 4 0, mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 1 5 0]⟩, ⟨184, 0, 0, [mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 1 6 0]⟩, ⟨104, 3, 0, [mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 3 0]⟩, ⟨80, 4, 0, [mkBlock 0 2 2, mkBlock 0 1 1, mkBlock 1 4 0]⟩, ⟨12, 1, 0, [mkBlock 0 3 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨12, 0, 0, [mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 1 3 0]⟩, ⟨102, 0, 0, [mkBlock 0 4 0, mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 1 5 0]⟩]⟩),
   (([5, 1], [3, 1, 1, 1]), ⟨4, [⟨4, 0, 0, [mkBlock 0 4 1, mkBlock 0 1 2, mkBlock 1 4 0]⟩, ⟨4, 1, 0, [mkBlock 0 1 2, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨2, 1, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 2 0]⟩, ⟨1, 2, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨4, 1, 0, [mkBlock 0 2 4, mkBlock 1 3 0]⟩, ⟨2, 0, 0, [mkBlock 0 4 0, mkBlock 0 1 2, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨1, 2, 0, [mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 1 4 0]⟩, ⟨2, 0, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨2, 0, 0, [mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨2, 2, 0, [mkBlock 0 3 4, mkBlock 1 2 0]⟩]⟩),
   (([5, 1], [2, 2, 2]), ⟨1, [⟨1, 1, 0, [mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 1 6 0]⟩, ⟨1, 1, 0, [mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨1, 1, 0, [mkBlock 0 1 2, mkBlock 0 0 1, mkBlock 1 4 0]⟩]⟩),
   (([5, 1], [2, 2, 1, 1]), ⟨69, [⟨41, 2, 0, [mkBlock 0 2 3, mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨22, 2, 0, [mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 1 2 0]⟩, ⟨13, 1, 0, [mkBlock 0 3 4, mkBlock 1 4 0]⟩, ⟨13, 0, 0, [mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 1 6 0]⟩, ⟨17, 1, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 2, mkBlock 1 2 0]⟩, ⟨25, 1, 0, [mkBlock 0 1 3, mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨34, 1, 0, [mkBlock 0 2 3, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨4, 1, 0, [mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 1 3 0]⟩, ⟨15, 1, 0, [mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨38, 0, 0, [mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 1 6 0]⟩, ⟨34, 2, 0, [mkBlock 0 1 2, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨4, 2, 0, [mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 1 3 0]⟩, ⟨9, 0, 0, [mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 6 0]⟩, ⟨27, 0, 0, [mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 1, mkBlock 1 4 0]⟩, ⟨9, 1, 0, [mkBlock 0 3 0, mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨21, 1, 0, [mkBlock 0 1 3, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨18, 0, 0, [mkBlock 0 3 1, mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 5 0]⟩, ⟨18, 0, 0, [mkBlock 0 0 1, mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨41, 3, 0, [mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 1 2 0]⟩, ⟨4, 2, 0, [mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 1 3 0]⟩, ⟨3, 1, 0, [mkBlock 0 4 0, mkBlock 0 1 2, mkBlock 0 0 0, mkBlock 1 4 0]⟩, ⟨1, 3, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 1 2 0]⟩, ⟨2, 3, 0, [mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 1 4 0]⟩, ⟨1, 2, 0, [mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 1 4 0]⟩]⟩),
   (([5, 1], [2, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 3 0, mkBlock 0 1 3, mkBlock 1 4 0]⟩, ⟨1, 0, 0, [mkBlock 0 1 3, mkBlock 0 0 0, mkBlock 1 3 0]⟩, ⟨1, 1, 0, [mkBlock 0 2 0, mkBlock 0 0 2, mkBlock 0 0 0, mkBlock 1 2 0]⟩, ⟨1, 2, 0, [mkBlock 0 1 3, mkBlock 0 0 0, mkBlock 1 3 0]⟩]⟩),
   (([5, 1], [1, 1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 4, mkBlock 1 2 0]⟩]⟩),
   (([6], [6]), ⟨1, [⟨1, 0, 0, [mkBlock 0 6 5]⟩]⟩),
   (([6], [5, 1]), ⟨801, [⟨377, 2, 0, [mkBlock 0 5 2, mkBlock 0 1 2]⟩, ⟨198, 0, 0, [mkBlock 0 5 2, mkBlock 0 4 1, mkBlock 0 0 0]⟩, ⟨248, 0, 0, [mkBlock 0 5 3, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨503, 1, 0, [mkBlock 0 5 2, mkBlock 0 4 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨126, 1, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 1]⟩, ⟨234, 0, 0, [mkBlock 0 6 1, mkBlock 0 3 3]⟩, ⟨232, 3, 0, [mkBlock 0 5 0, mkBlock 0 3 3, mkBlock 0 1 0]⟩, ⟨89, 3, 0, [mkBlock 0 4 2, mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 0 0]⟩, ⟨126, 0, 0, [mkBlock 0 5 0, mkBlock 0 5 0, mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 1 1]⟩, ⟨150, 1, 0, [mkBlock 0 5 1, mkBlock 0 5 0, mkBlock 0 1 1, mkBlock 0 1 0]⟩, ⟨207, 1, 0, [mkBlock 0 6 1, mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 0 0]⟩, ⟨190, 2, 0, [mkBlock 0 5 1, mkBlock 0 2 2, mkBlock 0 0 0]⟩, ⟨97, 3, 0, [mkBlock 0 5 0, mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0]⟩, ⟨220, 3, 0, [mkBlock 0 5 2, mkBlock 0 1 1, mkBlock 0 0 0]⟩, ⟨73, 2, 0, [mkBlock 0 6 0, mkBlock 0 3 1, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 0]⟩, ⟨91, 2, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨70, 1, 0, [mkBlock 0 5 0, mkBlock 0 5 0, mkBlock 0 2 2, mkBlock 0 2 0]⟩, ⟨49, 0, 0, [mkBlock 0 6 0, mkBlock 0 4 2, mkBlock 0 2 0, mkBlock 0 0 0]⟩, ⟨44, 0, 0, [mkBlock 0 5 3, mkBlock 0 5 0, mkBlock 0 0 0]⟩, ⟨41, 2, 0, [mkBlock 0 4 2, mkBlock 0 4 1, mkBlock 0 0 0]⟩, ⟨40, 1, 0, [mkBlock 0 6 0, mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨81, 2, 0, [mkBlock 0 4 2, mkBlock 0 4 0, mkBlock 0 0 1]⟩, ⟨37, 1, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨80, 0, 0, [mkBlock 0 6 0, mkBlock 0 6 0, mkBlock 0 4 0, mkBlock 0 2 2]⟩, ⟨70, 0, 0, [mkBlock 0 5 1, mkBlock 0 4 0, mkBlock 0 2 2]⟩, ⟨64, 3, 0, [mkBlock 0 5 1, mkBlock 0 4 0, mkBlock 0 1 1, mkBlock 0 1 0]⟩, ⟨41, 3, 0, [mkBlock 0 6 0, mkBlock 0 4 4]⟩, ⟨24, 0, 0, [mkBlock 0 4 1, mkBlock 0 4 1, mkBlock 0 0 1]⟩, ⟨19, 0, 0, [mkBlock 0 6 1, mkBlock 0 3 1, mkBlock 0 0 1]⟩, ⟨16, 3, 0, [mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 2 2, mkBlock 0 1 0]⟩, ⟨104, 2, 0, [mkBlock 0 6 1, mkBlock 0 2 2, mkBlock 0 2 0]⟩, ⟨32, 3, 0, [mkBlock 0 6 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 1 0]⟩, ⟨32, 4, 0, [mkBlock 0 4 1, mkBlock 0 4 1, mkBlock 0 1 1]⟩]⟩),
   (([6], [4, 2]), ⟨2671, [⟨1078, 1, 0, [mkBlock 0 5 0, mkBlock 0 3 3, mkBlock 0 3 0]⟩, ⟨1173, 1, 0, [mkBlock 0 5 1, mkBlock 0 2 3]⟩, ⟨1569, 2, 0, [mkBlock 0 4 0, mkBlock 0 2 2, mkBlock 0 2 1]⟩, ⟨1207, 3, 0, [mkBlock 0 4 4, mkBlock 0 3 0]⟩, ⟨2177, 4, 0, [mkBlock 0 5 0, mkBlock 0 2 2, mkBlock 0 1 1]⟩, ⟨1674, 4, 0, [mkBlock 0 6 0, mkBlock 0 3 3, mkBlock 0 0 0]⟩, ⟨665, 6, 0, [mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨1829, 6, 0, [mkBlock 0 2 2, mkBlock 0 2 2]⟩, ⟨795, 1, 0, [mkBlock 0 4 4, mkBlock 0 1 0]⟩, ⟨2403, 3, 0, [mkBlock 0 6 0, mkBlock 0 3 3, mkBlock 0 1 0]⟩, ⟨1544, 4, 0, [mkBlock 0 4 4, mkBlock 0 4 0]⟩, ⟨440, 2, 0, [mkBlock 0 5 0, mkBlock 0 3 3, mkBlock 0 2 0]⟩, ⟨520, 2, 0, [mkBlock 0 5 1, mkBlock 0 2 2, mkBlock 0 0 0]⟩, ⟨229, 1, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 1 0]⟩, ⟨538, 2, 0, [mkBlock 0 6 0, mkBlock 0 6 0, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨332, 1, 0, [mkBlock 0 6 2, mkBlock 0 1 1, mkBlock 0 1 0]⟩, ⟨248, 6, 0, [mkBlock 0 2 2, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 0]⟩, ⟨216, 4, 0, [mkBlock 0 5 0, mkBlock 0 2 3, mkBlock 0 1 0]⟩, ⟨289, 3, 0, [mkBlock 0 4 0, mkBlock 0 2 3, mkBlock 0 0 0]⟩, ⟨715, 5, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨185, 5, 0, [mkBlock 0 6 0, mkBlock 0 3 3, mkBlock 0 1 0]⟩, ⟨180, 1, 0, [mkBlock 0 5 1, mkBlock 0 4 0, mkBlock 0 2 2]⟩, ⟨124, 1, 0, [mkBlock 0 6 0, mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨124, 1, 0, [mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 0 2]⟩, ⟨170, 2, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 1]⟩, ⟨384, 3, 0, [mkBlock 0 5 0, mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨901, 4, 0, [mkBlock 0 3 3, mkBlock 0 3 0, mkBlock 0 1 0]⟩, ⟨594, 5, 0, [mkBlock 0 3 1, mkBlock 0 3 1, mkBlock 0 0 1]⟩, ⟨339, 3, 0, [mkBlock 0 5 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨554, 6, 0, [mkBlock 0 3 1, mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 0 0]⟩, ⟨148, 5, 0, [mkBlock 0 6 0, mkBlock 0 2 2, mkBlock 0 2 1]⟩, ⟨109, 6, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨56, 4, 0, [mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 1 1, mkBlock 0 1 0]⟩, ⟨53, 4, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 1, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨41, 2, 0, [mkBlock 0 5 1, mkBlock 0 1 2, mkBlock 0 0 0]⟩, ⟨39, 1, 0, [mkBlock 0 5 0, mkBlock 0 3 1, mkBlock 0 3 1, mkBlock 0 0 0]⟩, ⟨39, 1, 0, [mkBlock 0 4 1, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 1]⟩, ⟨22, 6, 0, [mkBlock 0 3 3, mkBlock 0 3 1]⟩, ⟨18, 1, 0, [mkBlock 0 4 1, mkBlock 0 4 0, mkBlock 0 1 1, mkBlock 0 1 0]⟩, ⟨300, 3, 0, [mkBlock 0 4 1, mkBlock 0 3 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨18, 4, 0, [mkBlock 0 4 0, mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 1 0]⟩]⟩),
   (([6], [4, 1, 1]), ⟨813, [⟨355, 1, 0, [mkBlock 0 5 1, mkBlock 0 4 0, mkBlock 0 1 2]⟩, ⟨664, 3, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 1 0]⟩, ⟨145, 3, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 3]⟩, ⟨423, 0, 0, [mkBlock 0 6 0, mkBlock 0 4 1, mkBlock 0 1 2]⟩, ⟨319, 1, 0, [mkBlock 0 6 0, mkBlock 0 3 1, mkBlock 0 0 2]⟩, ⟨287, 1, 0, [mkBlock 0 4 1, mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨664, 2, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 2]⟩, ⟨169, 4, 0, [mkBlock 0 4 2, mkBlock 0 3 0, mkBlock 0 0 1]⟩, ⟨118, 1, 0, [mkBlock 0 5 2, mkBlock 0 1 2]⟩, ⟨522, 6, 0, [mkBlock 0 2 3, mkBlock 0 2 1]⟩, ⟨146, 6, 0, [mkBlock 0 4 0, mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨84, 1, 0, [mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨264, 2, 0, [mkBlock 0 6 0, mkBlock 0 2 3, mkBlock 0 1 0]⟩, ⟨242, 0, 0, [mkBlock 0 6 1, mkBlock 0 2 3]⟩, ⟨440, 4, 0, [mkBlock 0 4 0, mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨348, 4, 0, [mkBlock 0 6 0, mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 1 0]⟩, ⟨293, 3, 0, [mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 1 2, mkBlock 0 1 0]⟩, ⟨110, 4, 0, [mkBlock 0 4 2, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨338, 5, 0, [mkBlock 0 2 3, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨192, 1, 0, [mkBlock 0 6 0, mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨46, 1, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 2]⟩, ⟨46, 1, 0, [mkBlock 0 5 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 2]⟩, ⟨40, 3, 0, [mkBlock 0 6 0, mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨629, 3, 0, [mkBlock 0 6 0, mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 1 0]⟩, ⟨108, 1, 0, [mkBlock 0 5 0, mkBlock 0 5 0, mkBlock 0 3 1, mkBlock 0 0 1]⟩, ⟨494, 2, 0, [mkBlock 0 5 1, mkBlock 0 4 0, mkBlock 0 1 2]⟩, ⟨136, 0, 0, [mkBlock 0 6 0, mkBlock 0 3 1, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨148, 0, 0, [mkBlock 0 3 1, mkBlock 0 3 1, mkBlock 0 0 1]⟩, ⟨108, 3, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨136, 1, 0, [mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨42, 5, 0, [mkBlock 0 4 2, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨40, 2, 0, [mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨12, 1, 0, [mkBlock 0 5 0, mkBlock 0 5 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨12, 0, 0, [mkBlock 0 6 0, mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨10, 4, 0, [mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 1 2, mkBlock 0 0 0]⟩]⟩),
   (([6], [3, 3]), ⟨70, [⟨38, 2, 0, [mkBlock 0 5 0, mkBlock 0 3 3, mkBlock 0 1 0]⟩, ⟨20, 3, 0, [mkBlock 0 3 3, mkBlock 0 1 1]⟩, ⟨38, 5, 0, [mkBlock 0 3 3, mkBlock 0 3 0, mkBlock 0 1 0]⟩, ⟨5, 2, 0, [mkBlock 0 3 1, mkBlock 0 3 1, mkBlock 0 0 1]⟩, ⟨18, 2, 0, [mkBlock 0 6 1, mkBlock 0 2 2, mkBlock 0 1 0]⟩, ⟨20, 3, 0, [mkBlock 0 3 3, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨27, 3, 0, [mkBlock 0 4 1, mkBlock 0 1 2, mkBlock 0 0 0]⟩, ⟨5, 2, 0, [mkBlock 0 5 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨9, 2, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨10, 2, 0, [mkBlock 0 3 1, mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 0 0]⟩, ⟨14, 4, 0, [mkBlock 0 4 4, mkBlock 0 1 0]⟩, ⟨18, 4, 0, [mkBlock 0 5 0, mkBlock 0 1 1, mkBlock 0 1 1, mkBlock 0 0 0]⟩, ⟨30, 5, 0, [mkBlock 0 2 3, mkBlock 0 1 1]⟩, ⟨5, 3, 0, [mkBlock 0 3 1, mkBlock 0 3 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨9, 2, 0, [mkBlock 0 5 0, mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨15, 5, 0, [mkBlock 0 3 4, mkBlock 0 0 0]⟩, ⟨18, 6, 0, [mkBlock 0 4 4, mkBlock 0 1 0]⟩, ⟨5, 2, 0, [mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 2 3]⟩, ⟨12, 3, 0, [mkBlock 0 6 0, mkBlock 0 2 3, mkBlock 0 1 0]⟩, ⟨4, 2, 0, [mkBlock 0 5 5]⟩, ⟨3, 4, 0, [mkBlock 0 5 0, mkBlock 0 3 3, mkBlock 0 2 0]⟩, ⟨2, 6, 0, [mkBlock 0 3 3, mkBlock 0 3 1]⟩, ⟨25, 8, 0, [mkBlock 0 3 3, mkBlock 0 2 1]⟩]⟩),
   (([6], [3, 2, 1]), ⟨121, [⟨108, 1, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 1 3]⟩, ⟨49, 2, 0, [mkBlock 0 4 0, mkBlock 0 1 2, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨76, 2, 0, [mkBlock 0 4 1, mkBlock 0 3 0, mkBlock 0 1 2]⟩, ⟨40, 3, 0, [mkBlock 0 5 0, mkBlock 0 2 3, mkBlock 0 0 0]⟩, ⟨49, 4, 0, [mkBlock 0 3 4, mkBlock 0 3 0]⟩, ⟨144, 4, 0, [mkBlock 0 2 3, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨82, 4, 0, [mkBlock 0 4 0, mkBlock 0 2 4]⟩, ⟨64, 2, 0, [mkBlock 0 3 1, mkBlock 0 3 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨87, 2, 0, [mkBlock 0 2 3, mkBlock 0 2 1]⟩, ⟨64, 3, 0, [mkBlock 0 4 0, mkBlock 0 2 3, mkBlock 0 2 0]⟩, ⟨75, 1, 0, [mkBlock 0 3 1, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 1]⟩, ⟨76, 1, 0, [mkBlock 0 3 1, mkBlock 0 3 0, mkBlock 0 0 2]⟩, ⟨93, 5, 0, [mkBlock 0 3 4, mkBlock 0 3 0]⟩, ⟨121, 5, 0, [mkBlock 0 2 3, mkBlock 0 0 1]⟩, ⟨61, 4, 0, [mkBlock 0 5 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨56, 4, 0, [mkBlock 0 5 0, mkBlock 0 1 2, mkBlock 0 1 1]⟩, ⟨117, 4, 0, [mkBlock 0 3 1, mkBlock 0 3 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨40, 2, 0, [mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨39, 4, 0, [mkBlock 0 4 0, mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨36, 3, 0, [mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨45, 2, 0, [mkBlock 0 4 0, mkBlock 0 2 3, mkBlock 0 0 0]⟩, ⟨45, 1, 0, [mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 2 3]⟩, ⟨34, 2, 0, [mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 1 1]⟩, ⟨59, 4, 0, [mkBlock 0 3 1, mkBlock 0 0 1, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨29, 3, 0, [mkBlock 0 4 2, mkBlock 0 3 0, mkBlock 0 0 1]⟩, ⟨86, 7, 0, [mkBlock 0 3 4, mkBlock 0 2 0]⟩, ⟨28, 4, 0, [mkBlock 0 2 3, mkBlock 0 2 0, mkBlock 0 2 0]⟩, ⟨25, 2, 0, [mkBlock 0 6 0, mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨13, 1, 0, [mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 0 1, mkBlock 0 0 1]⟩, ⟨13, 1, 0, [mkBlock 0 6 0, mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨35, 7, 0, [mkBlock 0 2 3, mkBlock 0 2 0, mkBlock 0 2 0]⟩, ⟨6, 3, 0, [mkBlock 0 5 0, mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 0 1]⟩, ⟨39, 2, 0, [mkBlock 0 4 1, mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨1, 2, 0, [mkBlock 0 4 5]⟩, ⟨1, 1, 0, [mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 1]⟩]⟩),
   (([6], [3, 1, 1, 1]), ⟨6, [⟨3, 0, 0, [mkBlock 0 5 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 2]⟩, ⟨2, 0, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨5, 2, 0, [mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 2]⟩, ⟨2, 2, 0, [mkBlock 0 5 1, mkBlock 0 1 3]⟩, ⟨2, 3, 0, [mkBlock 0 2 0, mkBlock 0 0 2, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨3, 2, 0, [mkBlock 0 3 1, mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨2, 4, 0, [mkBlock 0 4 0, mkBlock 0 2 4]⟩, ⟨5, 2, 0, [mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨3, 2, 0, [mkBlock 0 4 2, mkBlock 0 0 2]⟩, ⟨2, 1, 0, [mkBlock 0 3 0, mkBlock 0 0 2, mkBlock 0 0 1]⟩, ⟨1, 3, 0, [mkBlock 0 3 0, mkBlock 0 0 2, mkBlock 0 0 1]⟩, ⟨2, 3, 0, [mkBlock 0 3 1, mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨2, 2, 0, [mkBlock 0 6 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 2]⟩, ⟨1, 1, 0, [mkBlock 0 6 0, mkBlock 0 3 0, mkBlock 0 1 3]⟩, ⟨3, 1, 0, [mkBlock 0 5 0, mkBlock 0 3 0, mkBlock 0 1 3]⟩, ⟨1, 0, 0, [mkBlock 0 3 1, mkBlock 0 2 0, mkBlock 0 0 2]⟩, ⟨4, 1, 0, [mkBlock 0 5 0, mkBlock 0 0 2, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨3, 3, 0, [mkBlock 0 1 3, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨2, 4, 0, [mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨1, 2, 0, [mkBlock 0 3 0, mkBlock 0 1 4]⟩, ⟨2, 0, 0, [mkBlock 0 5 2, mkBlock 0 0 2]⟩, ⟨4, 0, 0, [mkBlock 0 4 1, mkBlock 0 0 3]⟩, ⟨4, 5, 0, [mkBlock 0 3 0, mkBlock 0 1 3, mkBlock 0 0 0]⟩, ⟨1, 2, 0, [mkBlock 0 2 0, mkBlock 0 0 2, mkBlock 0 0 1]⟩]⟩),
   (([6], [2, 2, 2]), ⟨11, [⟨3, 3, 0, [mkBlock 0 2 3, mkBlock 0 2 1]⟩, ⟨5, 2, 0, [mkBlock 0 2 4, mkBlock 0 1 0]⟩, ⟨4, 5, 0, [mkBlock 0 5 0, mkBlock 0 1 2, mkBlock 0 1 1]⟩, ⟨2, 6, 0, [mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨2, 6, 0, [mkBlock 0 2 4, mkBlock 0 1 0]⟩, ⟨5, 6, 0, [mkBlock 0 2 3, mkBlock 0 1 1]⟩, ⟨1, 2, 0, [mkBlock 0 3 5]⟩, ⟨5, 3, 0, [mkBlock 0 5 0, mkBlock 0 2 3, mkBlock 0 2 0]⟩, ⟨6, 2, 0, [mkBlock 0 2 4, mkBlock 0 0 0]⟩, ⟨1, 3, 0, [mkBlock 0 4 0, mkBlock 0 1 2, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨3, 2, 0, [mkBlock 0 4 1, mkBlock 0 1 3]⟩, ⟨3, 3, 0, [mkBlock 0 4 0, mkBlock 0 1 3, mkBlock 0 0 0]⟩, ⟨2, 2, 0, [mkBlock 0 3 0, mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 0 0]⟩, ⟨2, 4, 0, [mkBlock 0 6 0, mkBlock 0 1 2, mkBlock 0 1 1]⟩, ⟨4, 5, 0, [mkBlock 0 1 3, mkBlock 0 1 1]⟩, ⟨3, 5, 0, [mkBlock 0 2 3, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨2, 5, 0, [mkBlock 0 1 2, mkBlock 0 0 1, mkBlock 0 0 0]⟩, ⟨1, 7, 0, [mkBlock 0 1 2, mkBlock 0 1 1, mkBlock 0 0 0]⟩, ⟨1, 3, 0, [mkBlock 0 3 0, mkBlock 0 1 2, mkBlock 0 0 1]⟩]⟩),
   (([6], [2, 2, 1, 1]), ⟨31, [⟨21, 1, 0, [mkBlock 0 5 1, mkBlock 0 1 3]⟩, ⟨25, 1, 0, [mkBlock 0 2 5]⟩, ⟨14, 2, 0, [mkBlock 0 5 0, mkBlock 0 2 4]⟩, ⟨38, 2, 0, [mkBlock 0 5 0, mkBlock 0 1 3, mkBlock 0 0 0]⟩, ⟨11, 2, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 3]⟩, ⟨13, 2, 0, [mkBlock 0 5 0, mkBlock 0 0 2, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨11, 3, 0, [mkBlock 0 1 3, mkBlock 0 1 1]⟩, ⟨13, 2, 0, [mkBlock 0 3 0, mkBlock 0 1 3, mkBlock 0 1 0]⟩, ⟨10, 5, 0, [mkBlock 0 4 0, mkBlock 0 1 3, mkBlock 0 1 0]⟩, ⟨24, 5, 0, [mkBlock 0 1 3, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨7, 5, 0, [mkBlock 0 1 3, mkBlock 0 1 0, mkBlock 0 1 0]⟩, ⟨7, 4, 0, [mkBlock 0 1 3, mkBlock 0 1 1]⟩, ⟨5, 4, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨7, 4, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 2]⟩, ⟨7, 4, 0, [mkBlock 0 1 3, mkBlock 0 0 1]⟩, ⟨8, 5, 0, [mkBlock 0 3 0, mkBlock 0 1 3, mkBlock 0 0 0]⟩, ⟨2, 1, 0, [mkBlock 0 4 0, mkBlock 0 4 0, mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨4, 1, 0, [mkBlock 0 3 1, mkBlock 0 3 0, mkBlock 0 0 2]⟩, ⟨24, 3, 0, [mkBlock 0 2 4, mkBlock 0 1 0]⟩, ⟨12, 3, 0, [mkBlock 0 1 3, mkBlock 0 0 1]⟩, ⟨6, 2, 0, [mkBlock 0 0 2, mkBlock 0 0 0, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨6, 1, 0, [mkBlock 0 3 0, mkBlock 0 1 3, mkBlock 0 1 0]⟩, ⟨2, 1, 0, [mkBlock 0 2 0, mkBlock 0 2 0, mkBlock 0 0 2, mkBlock 0 0 0]⟩, ⟨2, 4, 0, [mkBlock 0 3 0, mkBlock 0 1 3, mkBlock 0 0 0]⟩]⟩),
   (([6], [2, 1, 1, 1, 1]), ⟨4, [⟨2, 0, 0, [mkBlock 0 3 1, mkBlock 0 0 3]⟩, ⟨2, 0, 0, [mkBlock 0 4 0, mkBlock 0 0 3, mkBlock 0 0 0]⟩, ⟨4, 1, 0, [mkBlock 0 2 0, mkBlock 0 0 3, mkBlock 0 0 0]⟩, ⟨2, 1, 0, [mkBlock 0 0 3, mkBlock 0 0 0, mkBlock 0 0 0]⟩, ⟨1, 1, 0, [mkBlock 0 4 0, mkBlock 0 2 0, mkBlock 0 0 3]⟩, ⟨1, 0, 0, [mkBlock 0 6 0, mkBlock 0 1 4]⟩, ⟨1, 1, 0, [mkBlock 0 1 4, mkBlock 0 1 0]⟩, ⟨2, 3, 0, [mkBlock 0 3 0, mkBlock 0 1 4]⟩, ⟨1, 3, 0, [mkBlock 0 2 0, mkBlock 0 0 3, mkBlock 0 0 0]⟩, ⟨1, 1, 0, [mkBlock 0 0 3, mkBlock 0 0 1]⟩, ⟨2, 4, 0, [mkBlock 0 1 4, mkBlock 0 1 0]⟩, ⟨1, 0, 0, [mkBlock 0 5 0, mkBlock 0 1 4]⟩]⟩),
   (([6], [1, 1, 1, 1, 1, 1]), ⟨1, [⟨1, 0, 0, [mkBlock 0 1 5]⟩]⟩)]

/-- Verify the complete degree-6 table. -/
theorem fixedCheck6 : allPairsCheck catalog6 6 = true := by
  decide +kernel

/-- Every pair up to degree six is checked. -/
theorem checked_pairs {n : ℕ} (hn : n ≤ 6) :
    ∃ W : Catalog, ∀ p ∈ pairs n, pairCheck W n p = true := by
  have hs : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨catalog0, List.all_eq_true.mp fixedCheck0⟩
  · exact ⟨catalog1, List.all_eq_true.mp fixedCheck1⟩
  · exact ⟨catalog2, List.all_eq_true.mp fixedCheck2⟩
  · exact ⟨catalog3, List.all_eq_true.mp fixedCheck3⟩
  · exact ⟨catalog4, List.all_eq_true.mp fixedCheck4⟩
  · exact ⟨catalog5, List.all_eq_true.mp fixedCheck5⟩
  · exact ⟨catalog6, List.all_eq_true.mp fixedCheck6⟩

/-- Exact classification through degree six for any partition shapes. -/
theorem fixed_iff {n : ℕ} (hn : n ≤ 6) {μ ν : Shape} (hp : (μ,ν) ∈ pairs n) :
    FixedBlocks n (legs μ) (((tableByDegree n).row μ).laurent ν) ↔ ¬ ExceptionPair μ ν := by
  obtain ⟨W, hw⟩ := checked_pairs hn
  refine ⟨?_, checked_pure (hw _ hp)⟩
  intro hx he
  obtain ⟨m, hm, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨l, _, heq⟩ := List.mem_map.mp h
  cases heq
  have hs := (mem_partitionLists.mp hm).1
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h6 : n = 6 := hs.symm
    subst n
    exact impossible_fixedBlocks.1 hx
  · have h6 : n = 6 := hs.symm
    subst n
    exact impossible_fixedBlocks.2 hx

/-- All partitions of degrees zero through five have fixed-leg expansions. -/
theorem fixed_through_five {n : ℕ} (hn : n ≤ 5) (μ ν : Nat.Partition n) :
    FixedBlocks n (legs (partitionRows μ))
      (((tableByDegree n).row (partitionRows μ)).laurent (partitionRows ν)) := by
  apply (fixed_iff (by omega) (pair_mem μ ν)).mpr
  have hs := (mem_partitionLists.mp (partitionRows_mem μ)).1
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> rw [h] at hs <;> simp at hs <;> omega

/-- The split in degree six counts distinct pairs, omitting zero coefficients. -/
theorem degree_six_counts :
    (pairs 6).Nodup ∧
    ((pairs 6).filter (stored 6)).length = 64 ∧
    ((pairs 6).filter (fun p => stored 6 p && !exceptionCheck p.1 p.2)).length = 62 := by
  decide +kernel

/-- The positive count selects exactly nonzero coefficients with the stated
fixed-multiset expansion, as opposed to tests on a sample of exponents. -/
theorem degree_six_selected {μ ν : Shape} (hp : (μ,ν) ∈ pairs 6) :
    (stored 6 (μ,ν) && !exceptionCheck μ ν) = true ↔
      ((tableByDegree 6).row μ).laurent ν ≠ 0 ∧
        FixedBlocks 6 (legs μ) (((tableByDegree 6).row μ).laurent ν) := by
  obtain ⟨W,hw⟩ := checked_pairs (show 6 ≤ 6 by decide)
  rw [Bool.and_eq_true, stored_iff (hw _ hp), fixed_iff (by decide) hp]
  simp only [Bool.not_eq_true', exceptionCheck, decide_eq_false_iff_not, ExceptionPair]

end LeanSF.HKOYEPositivity.Certificate.Separation

module

public import Papers.HKOYEPositivity.RestrictedSupport
public import Papers.HKOYEPositivity.SchurThree
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # The earlier draft's degree-six formulas and the two excluded pairs

The second displayed formula and the second exclusion have different
first partitions. We distinguish them throughout. The separation works
for all integer shifts, so the interval restriction is unnecessary.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Six

open PathExamples Certificate Certificate.Separation CoefficientField SymmetricFunction

/-- The shape (4,2). -/
def part42 : Nat.Partition 6 := Nat.Partition.ofSums 6 ([4,2] : List ℕ) rfl

/-- The shape (3,2,1). -/
def part321 : Nat.Partition 6 := Nat.Partition.ofSums 6 ([3,2,1] : List ℕ) rfl

/-- The shape (2,2,2). -/
def part222 : Nat.Partition 6 := Nat.Partition.ofSums 6 ([2,2,2] : List ℕ) rfl

/-- The shape (2,2,1,1). -/
def part2211 : Nat.Partition 6 := Nat.Partition.ofSums 6 ([2,2,1,1] : List ℕ) rfl

/-- Certification of the literal partition keys. -/
theorem shapes :
    partitionRows part42 = [4,2] ∧ partitionRows part321 = [3,2,1] ∧
    partitionRows part222 = [2,2,2] ∧ partitionRows part2211 = [2,2,1,1] := by
  refine ⟨?_,?_,?_,?_⟩ <;> exact rows_eq rfl (by decide)

/-- The (2,2,2) polynomial representative in the first supplementary expansion. -/
theorem integral222 :
    integralSchur part42 part222 = (table6.row [4,2]).coeff [2,2,2] := by
  rw [integralSchur, shapes.1, shapes.2.2.1]
  rfl

/-- The (2,2,1,1) polynomial representative in the second supplementary expansion. -/
theorem integral2211 :
    integralSchur part42 part2211 = (table6.row [4,2]).coeff [2,2,1,1] := by
  rw [integralSchur, shapes.1, shapes.2.2.2]
  rfl

/-- The first displayed expansion in the actual Macdonald and Hall variables. -/
theorem hall222 :
    hallForm RationalFunction (macdonaldJ part42) (schur RationalFunction part222) =
      (1-t)^2 * (1-q*t) * (q-t) *
        ((1+q*t+q^2*t^2)*(q-t)*(q^2-t)
         + q^2*t*(q-t)*(1-t)
         + q*(1-t^2)*(1-q^3*t^2)) := by
  rw [← realize_integralSchur (by decide), integral222, coeff222]
  simp only [map_mul, map_add, map_sub, map_pow, map_one, LowDegree.realize_qVar,
    LowDegree.realize_tVar]

/-- The second displayed expansion in the actual Macdonald and Hall variables. -/
theorem hall2211 :
    hallForm RationalFunction (macdonaldJ part42) (schur RationalFunction part2211) =
      (1-t)^2 * (1-q*t^2) *
        ((q-t)*(q^2-t)*(1-q*t)
         + q*(q-t)^2*(1-q^2*t^2)
         + q*(q-t)*(q^2-t)*(1-t^2)
         + q^2*(q-t)*(q^2-t)*(1-q*t^2)
         + q^2*t*(q-t)*(q^2-t)*(1-t)) := by
  rw [← realize_integralSchur (by decide), integral2211, coeff2211]
  simp only [map_mul, map_add, map_sub, map_pow, map_one, LowDegree.realize_qVar,
    LowDegree.realize_tVar]

/-- Both particular displayed formulas have the same actual integer
representatives as the full table. -/
theorem displayed :
    integralSchur part42 part222 = formula222.poly ∧
    integralSchur part42 part2211 = formula2211.poly := by
  rw [integral222, integral2211, Row.coeff, Row.coeff]
  constructor <;> exact Expr.eq_of_agrees (bits := 96) (stride := 8) (by decide +kernel)

/-- The displayed identities supply both products directly. -/
theorem displayed_cases : BlockCase part42 part222 ∧ BlockCase part42 part2211 := by
  refine ⟨⟨_,realize_integralSchur (by decide) _ _,?_⟩,
    ⟨_,realize_integralSchur (by decide) _ _,?_⟩⟩
  · rw [displayed.1]
    exact displayed222_expansion
  · rw [displayed.2]
    exact displayed2211_expansion

/-- Classification of all ordinary partition pairs in degree six. -/
theorem fixed_six_iff (μ ν : Nat.Partition 6) :
    FixedCase μ ν ↔ ¬ ((μ = part42 ∧ ν = part222) ∨ (μ = part321 ∧ ν = part2211)) := by
  rw [fixedCase_iff (by decide), ExceptionPair, ← shapes.1, ← shapes.2.1, ← shapes.2.2.1,
    ← shapes.2.2.2]
  simp only [partitionRows_injective.eq_iff]

/-- Both exceptional coefficients are nonzero. The second displayed example
is nonzero and admits a fixed-multiset expansion. -/
theorem distinguish :
    NonzeroSchur part42 part222 ∧ NonzeroSchur part321 part2211 ∧
    NonzeroSchur part42 part2211 ∧ FixedCase part42 part2211 := by
  simp only [nonzero_stored (by decide : 6 ≤ 9), fixed_six_iff, shapes.1,
    shapes.2.1, shapes.2.2.1, shapes.2.2.2]
  decide +kernel

/-- The two functionals separate the genuine Schur polynomials from
every pure product sum, even without grouping into consecutive blocks. -/
theorem separation_actual :
    (∀ p : Certificate.Poly, realize p =
        hallForm RationalFunction (macdonaldJ part42) (schur RationalFunction part222) →
      functional 5 weights42 (extendCoeffs p) = -3 ∧
      ¬ Fixed (legs (partitionRows part42)) (extendCoeffs p)) ∧
    (∀ p : Certificate.Poly, realize p =
        hallForm RationalFunction (macdonaldJ part321) (schur RationalFunction part2211) →
      functional 3 weights321 (extendCoeffs p) = -4 ∧
      ¬ Fixed (legs (partitionRows part321)) (extendCoeffs p)) := by
  constructor
  · intro p hp
    rw [(representative_iff (by decide) _ _ _).mp hp, integralSchur_laurent (by decide),
      shapes.1, shapes.2.2.1]
    exact ⟨target42, impossible42⟩
  · intro p hp
    rw [(representative_iff (by decide) _ _ _).mp hp, integralSchur_laurent (by decide),
      shapes.2.1, shapes.2.2.2]
    exact ⟨target321, impossible321⟩

/-- The bounded problem imposes an interval on the support of every summand. -/
def IntervalFixed (μ ν : Nat.Partition 6) (a b : ℤ) : Prop :=
  ∃ p : Certificate.Poly,
    realize p = hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ∧
    ∃ terms : List (BlockTerm 6), extendCoeffs p = (terms.map BlockTerm.polynomial).sum ∧
      ∀ s ∈ terms, s.tShift = 0 ∧
        ((s.blocks.flatMap unpack).map Prod.fst).Perm (legs (partitionRows μ)) ∧
        ∀ (i : ℤ) (j : ℕ), (s.polynomial.coeff j).coeff i ≠ 0 → a ≤ i ∧ i ≤ b

/-- Forgetting the exponent bounds preserves the prescribed multiset. -/
theorem IntervalFixed.forget {μ ν : Nat.Partition 6} {a b : ℤ} (h : IntervalFixed μ ν a b) :
    FixedCase μ ν := by
  obtain ⟨p,hp,l,hl,hs⟩ := h
  exact ⟨p,hp,l,hl,fun s h => ⟨(hs s h).1,(hs s h).2.1⟩⟩

/-- The earlier draft's interval condition fails for every choice of upper degree,
in particular for the actual q-degree of either coordinate. -/
theorem interval_exclusions (d : ℕ) :
    ¬ IntervalFixed part42 part222 (-3) (d+3) ∧ ¬ IntervalFixed part321 part2211 (-3) (d+3) := by
  exact ⟨fun h => (fixed_six_iff _ _).mp h.forget (Or.inl ⟨rfl,rfl⟩),
    fun h => (fixed_six_iff _ _).mp h.forget (Or.inr ⟨rfl,rfl⟩)⟩

end LeanSF.HKOYEPositivity.Six

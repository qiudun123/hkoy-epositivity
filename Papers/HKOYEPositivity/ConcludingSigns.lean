module

public import Papers.HKOYEPositivity.PositiveQuotient
public import Papers.HKOYEPositivity.SortedExamples
public import SymmetricFunctions.Core.MacdonaldEvaluation
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The positive-power sign and distinct centers of the negative-power summands

Both examples use the two-box row as each partition. The positive-power
formula holds for every shape and is evaluated here before any cancellation
of paths. The separate example at k = 2 computes the two individual positive
summands on the sorted shape and identifies their distinct symmetry centers.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction FiniteGeometric PathExamples

variable {n k : ℕ}

/-- Specialize the integral form before dividing. The parity is that of
the set of selected cells, and all factors use the original diagram. -/
theorem signedElementary_quotient (μ ν : Nat.Partition n) (k : ℕ) :
    (elementaryBasis RationalFunction n).repr
      ⟨macdonaldJAt μ q (q^k), macdonaldJAt_homogeneous μ q (q^k)⟩ ν / (1-q)^n =
      signedElementary μ ν q k := by
  rw [macdonaldJAt_elementaryPolynomial, signedElementary_cleared,
    mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.mpr independent_q_ne_one.symm))]

/-- The diagonal elementary coordinate for the two-box row is the negative
q-integer of length 2k. The identity even holds at k = 0. -/
theorem signedElementary_two (k : ℕ) :
    (elementaryBasis RationalFunction 2).repr
      ⟨macdonaldJAt part2 q (q^k), macdonaldJAt_homogeneous part2 q (q^k)⟩ part2 /
        (1-q)^2 = -qInteger q (2*k) := by
  have h : 1-q^(2*k) = (1-q) * qInteger q (2*k) := by
    rw [qInteger, mul_neg_geom_sum]
  rw [macdonaldJAt_elementaryPolynomial, elementaryPolynomial_eval, (four_four q (q^k)).2,
    ← pow_mul, Nat.mul_comm k 2, h,
    div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr independent_q_ne_one.symm))]
  ring

/-- A strictly negative constant coefficient in the actual integer representative. -/
theorem signedElementary_two_negative (hk : 1 ≤ k) :
    ∃ p : Polynomial ℤ, integerAtQ p = signedElementary part2 part2 q k ∧ p.coeff 0 = -1 := by
  refine ⟨-qInteger Polynomial.X (2*k), ?_, ?_⟩
  · rw [← signedElementary_quotient, signedElementary_two]
    simp [qInteger, integerAtQ_X]
  · have h : 0 < 2*k := by omega
    simp [qInteger, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, h]

/-- The quotient cannot be represented by a polynomial with natural coefficients. -/
theorem signedElementary_two_not_natural (hk : 1 ≤ k) :
    ¬ ∃ p : Polynomial ℕ, naturalAt q p = signedElementary part2 part2 q k := by
  rintro ⟨p, hp⟩
  obtain ⟨r, hr, h⟩ := signedElementary_two_negative hk
  rw [← integerAtQ_nat, ← hr] at hp
  rw [← integerAtQ_injective hp, Polynomial.coeff_map] at h
  change (p.coeff 0 : ℤ) = -1 at h
  omega

/-- Symmetry about d/2, measured by inversion of the indeterminate. -/
def CenteredAtHalf (p : Polynomial ℕ) (d : ℕ) : Prop :=
  naturalAt q p = q^d * naturalAt q⁻¹ p

/-- A polynomial nonzero at the independent parameter has at most one center. -/
theorem CenteredAtHalf.unique {p : Polynomial ℕ} {d e : ℕ}
    (h : CenteredAtHalf p d) (g : CenteredAtHalf p e) (hp : naturalAt q p ≠ 0) : d = e := by
  have hn : naturalAt q⁻¹ p ≠ 0 := by
    intro he
    exact hp (h.trans (by rw [he, mul_zero]))
  exact q_natural_powers_injective (mul_right_cancel₀ hn (h.symm.trans g))

namespace PathExamples

/-- These are exactly the two list entries in the positive formula for
the elementary coefficient of the row of size two at k = 2. -/
theorem two_center_summands :
    let μ := sigma part2 (k := 2) (by decide)
    let D := YoungDiagram.ofPartition μ
    (pairPaths μ part2).map (fun p => positivePathTerm (Polynomial.X : Polynomial ℕ) 2 D p.2) =
      [Polynomial.X^2 * (1 + Polynomial.X), 1 + Polynomial.X] := by
  dsimp only
  rw [sigma2_of_two_le le_rfl, exponent_terms, small_diagrams.1, degree_two_data.2.1]
  simp [exponentTerm, positiveHook, cellArm, cellHeight, two_cells.2.1, two_cells.2.2.2,
    qInteger_succ, mul_comm]

/-- The two terms have centers 5/2 and 1/2. No common center of symmetry exists. -/
theorem two_different_centers :
    let μ := sigma part2 (k := 2) (by decide)
    let D := YoungDiagram.ofPartition μ
    let terms := (pairPaths μ part2).map
      (fun p => positivePathTerm (Polynomial.X : Polynomial ℕ) 2 D p.2)
    ∃ a ∈ terms, ∃ b ∈ terms,
      (∀ d, CenteredAtHalf a d ↔ d = 5) ∧ (∀ d, CenteredAtHalf b d ↔ d = 1) := by
  dsimp only
  rw [two_center_summands]
  let X : Polynomial ℕ := Polynomial.X
  have ha : CenteredAtHalf (X^2 * (1+X)) 5 := by
    simp only [CenteredAtHalf, X, map_mul, map_pow, map_add, map_one, naturalAt_X]
    field_simp [independent_q_ne_zero]
    ring
  have hb : CenteredAtHalf (1+X) 1 := by
    simp only [CenteredAtHalf, X, map_add, map_one, naturalAt_X, pow_one]
    rw [mul_add, mul_one, mul_inv_cancel₀ independent_q_ne_zero, add_comm]
  have hn : naturalAt q (1+X) ≠ 0 := by
    intro he
    have hz := naturalAt_q_injective (he.trans (map_zero (naturalAt q)).symm)
    have := congrArg (fun p : Polynomial ℕ => p.eval 1) hz
    simp [X] at this
  have hm : naturalAt q (X^2 * (1+X)) ≠ 0 := by
    rw [map_mul, map_pow, show naturalAt q X = q from naturalAt_X q]
    exact mul_ne_zero (pow_ne_zero _ independent_q_ne_zero) hn
  exact ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self,
    fun _ => ⟨fun h => h.unique ha hm, fun he => he.symm ▸ ha⟩,
    fun _ => ⟨fun h => h.unique hb hn, fun he => he.symm ▸ hb⟩⟩

end PathExamples

end LeanSF.HKOYEPositivity

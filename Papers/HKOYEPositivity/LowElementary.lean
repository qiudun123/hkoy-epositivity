module

public import Papers.HKOYEPositivity.SchurThree
public import Papers.HKOYEPositivity.SmallBasis
import Mathlib.Tactic.Module
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Integral elementary expansions behind the earlier draft's introductory examples

Specialize the checked integer Schur coefficients simultaneously. At the
two independent parameters this is the genuine integral form. Its elementary
expansions can be evaluated over any commutative ring.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.LowDegree

open PathExamples Certificate CoefficientField SymmetricFunction Finset

variable {R : Type*} [CommRing R]

/-- A specialization of bivariate integer polynomials to any commutative ring. -/
noncomputable def atParameters (x y : R) : Certificate.Poly →+* R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom R) x) y

/-- Specialization of the q and t indeterminates. -/
theorem at_variables (x y : R) : atParameters x y qVar = x ∧ atParameters x y tVar = y := by
  simp [atParameters, qVar, tVar]

/-- The polynomial lift supplied by the degree tables, evaluated coefficientwise. -/
noncomputable def integralAt {n : ℕ} (μ : Nat.Partition n) (_hn : n ≤ 9) (x y : R) :
    SymmetricFunction R :=
  ∑ ν : Nat.Partition n, atParameters x y (integralSchur μ ν) • schur R ν

/-- The low-degree specialization uses precisely the Schur coefficients of J. -/
theorem integralAt_eq {n : ℕ} (μ : Nat.Partition n) (hn : n ≤ 9) :
    integralAt μ hn q t = macdonaldJ μ := by
  have hs := congrArg (fun p : homogeneousSubmodule RationalFunction n => p.val)
    ((schurBasis RationalFunction n).sum_repr ⟨_,macdonaldJ_isHomogeneous μ⟩)
  rw [Submodule.coe_sum] at hs
  refine Eq.trans ?_ hs
  refine Finset.sum_congr rfl ?_
  intro ν _
  rw [Submodule.coe_smul_of_tower, ← hallForm_schur_eq_schurCoeff,
    (hallForm_isSymm RationalFunction).eq, schurBasis_apply]
  exact congrArg (fun a => a • schur RationalFunction ν) (realize_integralSchur hn μ ν)

/-- The three partitions that occur in the Schur expansion in degree three. -/
theorem degree_three_univ : (univ : Finset (Nat.Partition 3)) = {part3,part21,part111} := by
  ext μ
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  exact partition_three_cases μ

/-- The elementary expansion of J₂, with two independent parameters. -/
theorem integral_two (x y : R) :
    integralAt part2 (by decide) x y =
      ((x-1)*(1-y^2)) • elementary R 2 +
      ((1-y)*(1-x*y)) • (elementary R 1 ^ 2) := by
  rw [integralAt, degree_two_univ, sum_insert (by decide +kernel), sum_singleton,
    polynomial2_2, polynomial2_11, s_two, s_eleven]
  simp only [map_mul, map_sub, map_one, (at_variables x y).1, (at_variables x y).2]
  module

/-- The elementary expansion of J₁₁. -/
theorem integral_eleven (x y : R) :
    integralAt part11 (by decide) x y =
      ((1-y)*(1-y^2)) • elementary R 2 := by
  rw [integralAt, degree_two_univ, sum_insert (by decide +kernel), sum_singleton,
    polynomial11_2, polynomial11_11, s_eleven]
  simp only [map_mul, map_sub, map_pow, map_one, map_zero, zero_smul, zero_add, (at_variables x y).2]

/-- The two elementary coordinates of J₂₁. -/
theorem integral_twenty_one (x y : R) :
    integralAt part21 (by decide) x y =
      ((x-1)*(1-y)*(1-y^3)) • elementary R 3 +
      ((1-y)^2*(1-x*y^2)) • (elementary R 2 * elementary R 1) := by
  rw [integralAt, degree_three_univ, sum_insert (by decide +kernel),
    sum_insert (by decide +kernel), sum_singleton, polynomial21_3, polynomial21_21,
    polynomial21_111, s_twenty_one, s_column_three]
  simp only [map_mul, map_sub, map_pow, map_one, map_zero, zero_smul, zero_add,
    (at_variables x y).1, (at_variables x y).2]
  module

/-- The single elementary coordinate of J₁₁₁. -/
theorem integral_column_three (x y : R) :
    integralAt part111 (by decide) x y =
      ((1-y)*(1-y^2)*(1-y^3)) • elementary R 3 := by
  rw [integralAt, degree_three_univ, sum_insert (by decide +kernel),
    sum_insert (by decide +kernel), sum_singleton, polynomial111_3, polynomial111_21,
    polynomial111_111, s_column_three]
  simp only [map_mul, map_sub, map_pow, map_one, map_zero, zero_smul, zero_add, (at_variables x y).2]

/-- The full elementary expansion of J₃, with the common factors retained. -/
theorem integral_three (x y : R) :
    integralAt part3 (by decide) x y =
      ((x-1)^2*(1+x)*(1-y^3)) • elementary R 3 +
      ((x-1)*(1-y)*(1-x*y)*((x+2)+(2*x+1)*y)) • (elementary R 2 * elementary R 1) +
      ((1-y)*(1-x*y)*(1-x^2*y)) • (elementary R 1 ^ 3) := by
  rw [integralAt, degree_three_univ, sum_insert (by decide +kernel),
    sum_insert (by decide +kernel), sum_singleton, polynomial3_3, polynomial3_21,
    polynomial3_111, s_three, s_twenty_one, s_column_three, two_mul]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, (at_variables x y).1, (at_variables x y).2]
  module

end LeanSF.HKOYEPositivity.LowDegree

module

public import Papers.HKOYEPositivity.NormalizedVector
public import Papers.HKOYEPositivity.PlethysticReversal
public import Papers.HKOYEPositivity.SortedExamples
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Normalizations and the specialization at q = 1

No evaluation map on the entire rational function field is assumed.
For P we use the quotient J/c at points off the zero locus of c.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open SymmetricFunction CoefficientField

variable {n k : ℕ}

variable {K : Type} [Field K]

/-- Actual integral hook product at a pair of scalars. -/
noncomputable def hookProductAt (μ : Nat.Partition n) (x y : K) : K :=
  let D := YoungDiagram.ofPartition μ
  ∏ u ∈ D.cells, hookFactor x y D u

theorem hookProductAt_independent (μ : Nat.Partition n) :
    hookProductAt μ q t = macdonaldC μ := (ASEP.macdonaldC_hooks μ).symm

theorem hookProductAt_one (μ : Nat.Partition n) (y : K) :
    let D := YoungDiagram.ofPartition μ
    hookProductAt μ 1 y = ∏ u ∈ D.cells, (1 - y ^ cellHeight D u) := by
  simp [hookProductAt, hookFactor]

theorem hookProductAt_one_ne_zero (μ : Nat.Partition n) : hookProductAt μ 1 t ≠ 0 := by
  rw [hookProductAt_one]
  exact Finset.prod_ne_zero_iff.mpr fun u hu =>
    one_sub_parameter_pow_ne_zero 1 _ (cellHeight_pos hu)

variable [Algebra ℚ K]

/-- Evaluation using the integral numerator and the hook denominator. -/
noncomputable def macdonaldPAt (μ : Nat.Partition n) (x y : K)
    (_h : hookProductAt μ x y ≠ 0) : SymmetricFunction K :=
  (hookProductAt μ x y)⁻¹ • macdonaldJAt μ x y

theorem macdonaldPAt_independent (μ : Nat.Partition n) :
    macdonaldPAt μ q t (by rw [hookProductAt_independent]; exact macdonaldC_ne_zero μ) =
      macdonaldP μ := by
  rw [macdonaldPAt, hookProductAt_independent, macdonaldJAt_parameters, macdonaldJ,
    inv_smul_smul₀ (macdonaldC_ne_zero μ)]

theorem macdonaldJAt_one (μ : Nat.Partition n) (y : K) :
    macdonaldJAt μ 1 y = hookProductAt μ 1 y • elementaryProduct K μ.conjugate := by
  have he : integralVector μ 1 y =
      hookProductAt μ 1 y • elementaryBasis K n μ.conjugate := by
    classical
    apply (elementaryBasis K n).repr.injective
    ext ν
    rw [integralVector_coeff, elementaryPolynomial_eval, pathSum_one, hookProductAt_one,
      map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  rw [integralVector_as_J] at he
  simpa only [Submodule.coe_smul_of_tower, elementaryBasis_eq_product] using
    congrArg Subtype.val he

theorem macdonaldPAt_one (μ : Nat.Partition n) :
    macdonaldPAt μ 1 t (hookProductAt_one_ne_zero μ) =
      elementaryProduct RationalFunction μ.conjugate := by
  rw [macdonaldPAt, macdonaldJAt_one, inv_smul_smul₀ (hookProductAt_one_ne_zero μ)]

theorem normalizedF_modified (μ : Nat.Partition n) (hk : 1 ≤ k) :
    (normalizedF μ k q).val =
      ((q-1)^n)⁻¹ • letterMinusOneAlphabet RationalFunction (q^k)
        (modifiedMacdonaldAt μ q (q^k)) := by
  rw [modifiedMacdonaldAt_q_power μ hk, normalizedF, Submodule.coe_smul_of_tower,
    div_eq_inv_mul, mul_smul]

/-- Both partitions in degree two give exactly the same vector at k=1. -/
theorem normalizedF_degree_two (x : K) (hx : x ≠ 0) (h1 : x ≠ 1) :
    normalizedF PathExamples.part2 1 x = normalizedF PathExamples.part11 1 x ∧
    (normalizedF PathExamples.part11 1 x).val = (1+x) • elementary K 2 := by
  constructor
  · rw [normalizedF_sigma x hx PathExamples.part2 (k := 1) (by decide), PathExamples.sigma2]
  · rw [normalizedF_low _ (by decide), LowDegree.negative_eleven x hx h1]
    simp [FiniteGeometric.qInteger_succ]

end LeanSF.HKOYEPositivity

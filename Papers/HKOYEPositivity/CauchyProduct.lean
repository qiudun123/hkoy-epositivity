module

public import SymmetricFunctions.Core.MacdonaldEvaluation
public import SymmetricFunctions.Models.MacdonaldModes
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # The product side of the two dual Cauchy expansions

The homogeneous marker is a formal variable. After any finite specialization of
both alphabets the kernel becomes the literal product of all pairwise linear
factors, without bounds on the number of variables in either alphabet. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction PowerSeriesFactor

variable {A : Type*} [CommRing A] [Algebra RationalFunction A] {m s : ℕ}

/-- Simultaneous specialization of the stable first alphabet and the s polynomial
variables of the second alphabet. -/
noncomputable def cauchyEvaluation (x : Fin m → A) (z : Fin s → A) :
    MvPolynomial (Fin s) Symmetric →+* A :=
  MvPolynomial.eval₂Hom (finiteAlphabetEvaluation RationalFunction A Finset.univ x).toRingHom z

/-- A kernel coefficient from the first alphabet evaluates as a symmetric function. -/
theorem cauchyEvaluation_C (x : Fin m → A) (z : Fin s → A) (f : Symmetric) :
    cauchyEvaluation x z (MvPolynomial.C f) =
      finiteAlphabetEvaluation RationalFunction A Finset.univ x f :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- Ordinary polynomials in the second alphabet evaluate in that alphabet only. -/
theorem cauchyEvaluation_map (x : Fin m → A) (z : Fin s → A)
    (p : MvPolynomial (Fin s) RationalFunction) :
    cauchyEvaluation x z (MvPolynomial.map (algebraMap RationalFunction Symmetric) p) =
      MvPolynomial.aeval z p := by
  have h : (cauchyEvaluation x z).comp (MvPolynomial.map (algebraMap RationalFunction Symmetric)) =
      (MvPolynomial.aeval z).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, MvPolynomial.map_C, cauchyEvaluation_C, AlgHom.commutes]
      exact (MvPolynomial.aeval_C z r).symm
    intro i
    rw [RingHom.comp_apply, MvPolynomial.map_X]
    exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (MvPolynomial.aeval_X z i).symm
  exact DFunLike.congr_fun h p

/-- The stable elementary kernel evaluates to the literal product of 1+xᵢzⱼu,
with u tracking the common homogeneous degree of both sides. -/
theorem cauchyEvaluation_product (x : Fin m → A) (z : Fin s → A) :
    PowerSeries.map (cauchyEvaluation x z)
      (finiteKernel (elementarySeries RationalFunction) Finset.univ) =
        ∏ i, ∏ j, (1 + PowerSeries.C (x i * z j) * PowerSeries.X) := by
  let : Algebra ℚ A := ((algebraMap RationalFunction A).comp
    (algebraMap ℚ RationalFunction)).toAlgebra
  rw [finiteKernel, map_prod, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  have he : PowerSeries.map (cauchyEvaluation x z)
      (PowerSeries.rescale (MvPolynomial.X j)
        (PowerSeries.map MvPolynomial.C (elementarySeries RationalFunction))) =
      PowerSeries.rescale (-z j)
        (PowerSeries.map (finiteAlphabetEvaluation RationalFunction A Finset.univ x).toRingHom
          (vertexExteriorSeries RationalFunction)) := by
    have hX : cauchyEvaluation x z (MvPolynomial.X j) = z j := MvPolynomial.eval₂Hom_X' _ _ _
    ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, map_mul, map_pow, hX,
      cauchyEvaluation_C, vertexExteriorSeries_eq_rescale, map_neg, map_one]
    rw [← mul_assoc, ← mul_pow, neg_mul_neg, mul_one]
    rfl
  rw [he, map_finiteAlphabetEvaluation_vertexExteriorSeries, FiniteKernel.geometricFactors,
    map_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hC : PowerSeries.rescale (-z j) (PowerSeries.C (x i)) = PowerSeries.C (x i) := by
    ext n
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]
  rw [map_sub, map_one, map_mul, hC, PowerSeries.rescale_X, map_neg, map_mul]
  ring

/-- Macdonald's dual Cauchy identity on the product, for arbitrary finite
alphabets and each common homogeneous degree, including degree zero. -/
theorem macdonald_product_dualCauchy (x : Fin m → A) (z : Fin s → A) (n : ℕ) :
    PowerSeries.coeff n (∏ i, ∏ j, (1 + PowerSeries.C (x i * z j) * PowerSeries.X)) =
      ∑ μ : Nat.Partition n with partitionLength μ ≤ s,
        MvPolynomial.aeval x (finiteMacdonaldP m μ.conjugate) *
          MvPolynomial.aeval z (finiteSwappedP s μ) := by
  rw [← cauchyEvaluation_product, PowerSeries.coeff_map, finiteMacdonald_dualCauchy, map_sum]
  simp only [map_mul, cauchyEvaluation_C, cauchyEvaluation_map,
    finiteAlphabetEvaluation_specialize, finiteMacdonaldP]

/-- The same product expanded in the elementary and monomial bases, with
the identical row restriction in the second alphabet. -/
theorem elementary_product_dualCauchy (x : Fin m → A) (z : Fin s → A) (n : ℕ) :
    PowerSeries.coeff n (∏ i, ∏ j, (1 + PowerSeries.C (x i * z j) * PowerSeries.X)) =
      ∑ μ : Nat.Partition n with partitionLength μ ≤ s,
        MvPolynomial.aeval x (specialize RationalFunction m
          (elementaryProduct RationalFunction μ)).val *
          MvPolynomial.aeval z (MvPolynomial.msymm (Fin s) RationalFunction μ) := by
  rw [← cauchyEvaluation_product, PowerSeries.coeff_map, finiteElementaryKernel_restricted, map_sum]
  simp only [map_mul, cauchyEvaluation_C, cauchyEvaluation_map,
    finiteAlphabetEvaluation_specialize]

end LeanSF.HKOYEPositivity

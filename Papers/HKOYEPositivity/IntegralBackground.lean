module

public import Papers.HKOYEPositivity.IntegralSpecialization
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Polynomial statements for the independent integral form

The ordinary Kostka expansion has natural coefficients before the difference
alphabet is applied. In the usual Schur basis the diagonal already obstructs
positivity for every nonempty partition. All monomial coordinates are integral
polynomials obtained from the Schur coordinates by ordinary Kostka numbers. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

variable {n : ℕ}

/-- The integer polynomial representing the coefficient of mν in Jμ. -/
noncomputable def monomialPolynomial (μ ν : Nat.Partition n) : Certificate.Poly :=
  ∑ τ : Nat.Partition n, (kostkaNumber τ ν : Certificate.Poly) * schurPolynomial μ τ

/-- The monomial basis is dual to the complete products, hence every monomial
coordinate of J is an integral bivariate polynomial. -/
theorem monomialPolynomial_realize (μ ν : Nat.Partition n) :
    Certificate.realize (monomialPolynomial μ ν) =
      (monomialBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν := by
  rw [← hallPairing_completeBasis_eq_monomialCoeff, ← hallForm_homogeneous,
    completeBasis_eq_product, complete_transition]
  simp only [monomialPolynomial, map_sum, map_smul, map_mul, map_natCast,
    schurPolynomial_realize, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [(hallForm_isSymm RationalFunction).eq]

/-- The monomial coefficient polynomial is unique in all degrees. -/
theorem monomialPolynomial_unique (μ ν : Nat.Partition n) :
    ∃! p : Certificate.Poly, Certificate.realize p =
      (monomialBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν :=
  ⟨monomialPolynomial μ ν, monomialPolynomial_realize μ ν,
    fun _ hp => Certificate.realize_injective (hp.trans (monomialPolynomial_realize μ ν).symm)⟩

/-- The classical Kostka expansion with one natural q,t-polynomial for each
Schur index, and with the difference alphabet on the Schur functions. -/
theorem macdonaldJ_kostka_expansion (μ : Nat.Partition n) :
    ∃ K : Nat.Partition n → NaturalParameterPolynomial, macdonaldJ μ =
      ∑ τ : Nat.Partition n, naturalParameterEmbedding (K τ) •
        differenceAlphabet RationalFunction t (schur RationalFunction τ) := by
  refine ⟨fun τ => (QtKostka.originalKostka_positive τ μ).exists.choose, ?_⟩
  rw [← macdonaldJAt_parameters, macdonaldJAt_ordinary, map_sum, evalParameters_independent]
  simp only [map_smul, ordinaryKostkaPolynomial, naturalParameterEmbedding, RingHom.comp_apply]

/-- The preceding expansion uses exactly the original, unmodified Kostka
coefficients, with the second parameter inverted in their definition. -/
theorem macdonaldJ_originalKostka (μ : Nat.Partition n) :
    macdonaldJ μ = ∑ τ : Nat.Partition n, QtKostka.originalKostka τ μ •
      differenceAlphabet RationalFunction t (schur RationalFunction τ) := by
  rw [← macdonaldJAt_parameters, macdonaldJAt_ordinary, map_sum, evalParameters_independent]
  refine Finset.sum_congr rfl ?_
  intro τ _
  rw [map_smul]
  exact congrArg (fun a => a • differenceAlphabet RationalFunction t (schur RationalFunction τ))
    (QtKostka.originalKostka_positive τ μ).exists.choose_spec

/-- Every nonzero polynomial with natural coefficients takes a strictly positive
value when both parameters are one. -/
theorem naturalParameter_one_pos (p : NaturalParameterPolynomial) (hp : p ≠ 0) :
    0 < evalParameters (1 : ℚ) 1 (MvPolynomial.map (Nat.castRingHom ℚ) p) := by
  rw [evalParameters_natural]
  change 0 < p.eval₂ (Nat.castRingHom ℚ) ![1,1]
  rw [MvPolynomial.eval₂_eq]
  refine Finset.sum_pos ?_ (MvPolynomial.support_nonempty.mpr hp)
  intro d hd
  have h (i : Fin 2) : ![(1 : ℚ),1] i = 1 := by fin_cases i <;> rfl
  simp only [h, one_pow, Finset.prod_const_one, mul_one, Nat.coe_castRingHom]
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hd))

/-- The diagonal Schur coefficient of J cannot be a natural polynomial in the
independent parameters for any nonempty shape. -/
theorem macdonaldJ_not_schur_positive (μ : Nat.Partition n) (hn : 0 < n) :
    ¬ ∃ p : NaturalParameterPolynomial, naturalParameterEmbedding p =
      hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction μ) := by
  rw [macdonaldJ_schur_diagonal]
  rintro ⟨p, hp⟩
  have hne : p ≠ 0 := fun h => macdonaldC_ne_zero μ (hp.symm.trans (by rw [h, map_zero]))
  let D := YoungDiagram.ofPartition μ
  have he : MvPolynomial.map (Nat.castRingHom ℚ) p = ∏ c ∈ D.cells,
      (1 - MvPolynomial.X 0 ^ diagramArm D c *
        MvPolynomial.X 1 ^ (diagramLeg D c + 1) : ParameterPolynomial) := by
    apply polynomialEmbedding_injective
    rw [map_prod]
    simp only [map_sub, map_one, map_mul, map_pow]
    exact hp
  have h := naturalParameter_one_pos p hne
  rw [he, map_prod] at h
  have hc : (0,0) ∈ D.cells :=
    (diagramOrigin_mem_iff D).mpr (by rw [YoungDiagram.card_ofPartition]; exact hn)
  rw [Finset.prod_eq_zero hc (by simp [evalParameters_X])] at h
  exact lt_irrefl _ h

end LeanSF.HKOYEPositivity

module

public import SymmetricFunctions.Models.MacdonaldModes
public import SymmetricFunctions.Core.MacdonaldEvaluation
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Plethystic evaluation at a rational function of independent letters

A single Adams operation raises the two parameters and each ordinary
indeterminate to the indicated power. Injectivity on the polynomial ring
ensures that this substitution extends to every rational function. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- Rational functions in independent letters with coefficients in ℚ(q,t). -/
abbrev AlphabetField (ι : Type*) := FractionRing (MvPolynomial ι RationalFunction)

/-- Simultaneous substitution on polynomials before passage to fractions. -/
noncomputable def letterPowers (ι : Type*) (j : ℕ+) :
    MvPolynomial ι RationalFunction →+* MvPolynomial ι RationalFunction :=
  (MvPolynomial.map (adams j).toRingHom).comp (MvPolynomial.expand (j : ℕ)).toRingHom

/-- The substitution does not collapse a nonzero denominator. -/
theorem letterPowers_injective (ι : Type*) (j : ℕ+) : Function.Injective (letterPowers ι j) :=
  (MvPolynomial.map_injective _ (adams_injective j)).comp (MvPolynomial.expand_injective j.property)

/-- Adams operation on all rational functions in q,t and the letters. -/
noncomputable def rationalAdams (ι : Type*) (j : ℕ+) :
    AlphabetField ι →+* AlphabetField ι :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial ι RationalFunction) (AlphabetField ι)).comp (letterPowers ι j))
    (by
      intro p r h
      rw [RingHom.comp_apply, RingHom.comp_apply] at h
      exact letterPowers_injective ι j (IsFractionRing.injective _ _ h))

/-- The extended operation agrees with the polynomial substitution. -/
theorem rationalAdams_polynomial (ι : Type*) (j : ℕ+) (p : MvPolynomial ι RationalFunction) :
    rationalAdams ι j (algebraMap _ (AlphabetField ι) p) =
      algebraMap _ (AlphabetField ι) (letterPowers ι j p) := by
  rw [rationalAdams, IsFractionRing.lift_algebraMap]
  rfl

/-- A letter regarded as an element of the rational function field. -/
noncomputable def rationalLetter {ι : Type*} (i : ι) : AlphabetField ι :=
  algebraMap (MvPolynomial ι RationalFunction) _ (MvPolynomial.X i)

/-- Every letter is sent to its j-th power. -/
theorem rationalAdams_letter {ι : Type*} (j : ℕ+) (i : ι) :
    rationalAdams ι j (rationalLetter i) = rationalLetter i ^ (j : ℕ) := by
  rw [rationalLetter, rationalAdams_polynomial]
  change algebraMap _ _ (MvPolynomial.map (adams j).toRingHom
    (MvPolynomial.expand (j : ℕ) (MvPolynomial.X i))) = _
  rw [MvPolynomial.expand_X, map_pow, MvPolynomial.map_X, map_pow]

/-- On the coefficient field this is the previously defined Adams operation. -/
theorem rationalAdams_coefficient (ι : Type*) (j : ℕ+) (a : RationalFunction) :
    rationalAdams ι j (algebraMap _ (AlphabetField ι) a) =
      algebraMap _ (AlphabetField ι) (adams j a) := by
  rw [IsScalarTower.algebraMap_apply RationalFunction (MvPolynomial ι RationalFunction),
    IsScalarTower.algebraMap_apply RationalFunction (MvPolynomial ι RationalFunction),
    rationalAdams_polynomial]
  change algebraMap _ _ (MvPolynomial.map (adams j).toRingHom
    (MvPolynomial.expand (j : ℕ) (MvPolynomial.C a))) = _
  rw [MvPolynomial.expand_C, MvPolynomial.map_C]
  rfl

/-- Both q and t are among the indeterminates raised to powers. -/
theorem rationalAdams_parameter (ι : Type*) (j : ℕ+) (i : Fin 2) :
    rationalAdams ι j (algebraMap _ (AlphabetField ι) (parameter i)) =
      algebraMap _ (AlphabetField ι) (parameter i) ^ (j : ℕ) := by
  rw [rationalAdams_coefficient, adams_parameter, map_pow]

/-- Plethystic substitution in a rational alphabet preserves the coefficients
of the outer symmetric function. -/
noncomputable def rationalAlphabet {ι : Type*} (a : AlphabetField ι) :
    Symmetric →ₐ[RationalFunction] AlphabetField ι :=
  powerEvaluationInto RationalFunction _ fun j => rationalAdams ι j a

/-- Substitution in a power sum acts on every parameter and every letter. -/
theorem rationalAlphabet_powerSum {ι : Type*} (a : AlphabetField ι) (j : ℕ+) :
    rationalAlphabet a (powerSum RationalFunction j) = rationalAdams ι j a :=
  powerEvaluationInto_powerSum _ _ _ _

/-- The power-sum prescription determines this substitution uniquely. -/
theorem rationalAlphabet_unique {ι : Type*} (a : AlphabetField ι)
    (f : Symmetric →ₐ[RationalFunction] AlphabetField ι)
    (hf : ∀ j : ℕ+, f (powerSum RationalFunction j) = rationalAdams ι j a) :
    f = rationalAlphabet a :=
  powerEvaluationInto_unique _ _ _ _ hf

/-- An ordinary sum of independent letters gives the usual evaluation on those letters. -/
theorem rationalAlphabet_sum {ι : Type*} (s : Finset ι) :
    rationalAlphabet (∑ i ∈ s, rationalLetter i) =
      finiteAlphabetEvaluation RationalFunction (AlphabetField ι) s rationalLetter := by
  symm
  apply rationalAlphabet_unique
  intro j
  rw [finiteAlphabetEvaluation_powerSum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (rationalAdams_letter j i).symm

/-- With X the sum of all finite letters, f[X] is exactly f specialized in
those variables and included into their fraction field. -/
theorem rationalAlphabet_X (m : ℕ) (f : Symmetric) :
    rationalAlphabet (∑ i : Fin m, rationalLetter i) f =
      algebraMap _ (AlphabetField (Fin m)) (specialize RationalFunction m f).val := by
  have h : MvPolynomial.aeval (R := RationalFunction) (fun i : Fin m => rationalLetter i) =
      IsScalarTower.toAlgHom RationalFunction (MvPolynomial (Fin m) RationalFunction)
        (AlphabetField (Fin m)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  rw [rationalAlphabet_sum, finiteAlphabetEvaluation_specialize, h]
  rfl

/-- A rational scalar times an alphabet gives the usual Adams-scaled power sums. -/
theorem rationalAlphabet_scaled {ι : Type*} (a : RationalFunction) (b : AlphabetField ι) :
    rationalAlphabet (algebraMap _ (AlphabetField ι) a * b) =
      (rationalAlphabet b).comp (plethysmRight (a • powerSum RationalFunction 1)) := by
  symm
  apply rationalAlphabet_unique
  intro j
  rw [AlgHom.comp_apply, plethysmRight_scalar_powerSum_one, powerScale_powerSum, map_smul,
    rationalAlphabet_powerSum, map_mul, rationalAdams_coefficient, Algebra.smul_def]

end LeanSF.HKOYEPositivity

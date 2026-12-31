module

public import SymmetricFunctions.DifferenceAlphabet
public import SymmetricFunctions.CoefficientSemilinearMap
public import SymmetricFunctions.DegreeScale
import Mathlib.Tactic.Ring

/-! # Change of coefficients and reversal of a difference alphabet -/

@[expose] public section

namespace LeanSF.SymmetricFunction

/-- The virtual substitution X ↦ (1−z)X commutes with every coefficient homomorphism. -/
theorem mapCoefficients_differenceAlphabet {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (φ : R →+* S) (z : R) (f : SymmetricFunction R) :
    mapCoefficients φ (differenceAlphabet R z f) =
      differenceAlphabet S (φ z) (mapCoefficients φ f) := by
  obtain ⟨p, rfl⟩ := (powerSumAlgEquiv R).surjective f
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_smul_one]
    simp only [map_smul, map_one, mapCoefficients_smul]
  | add p r hp hr => rw [map_add, map_add, map_add, map_add, map_add, hp, hr]
  | mul_X p i hp =>
    let j : ℕ+ := ⟨i+1, i.succ_pos⟩
    rw [map_mul, powerSumAlgEquiv_X, show powerSumAux R (i+1) = powerSum R j by rfl,
      map_mul, map_mul, map_mul, map_mul, hp, differenceAlphabet_powerSum, mapCoefficients_smul,
      mapCoefficients_powerSum, differenceAlphabet_powerSum, map_sub, map_one, map_pow]

/-- The virtual substitution X ↦ (z−1)X, acting on the j-th power sum by z^j−1. -/
noncomputable def letterMinusOneAlphabet (R : Type*) [CommRing R] [Algebra ℚ R] (z : R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  powerScale R fun j => z ^ (j : ℕ) - 1

/-- Values on the power-sum generators. -/
theorem letterMinusOneAlphabet_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (z : R) (j : ℕ+) :
    letterMinusOneAlphabet R z (powerSum R j) = (z ^ (j : ℕ) - 1) • powerSum R j :=
  powerScale_powerSum _ _ _

/-- The virtual alphabet (z−1)X is a degree scaling of (1−z⁻¹)X. -/
theorem letterMinusOneAlphabet_eq_scale (R : Type*) [Field R] [Algebra ℚ R]
    (z : R) (hz : z ≠ 0) :
    letterMinusOneAlphabet R z = (degreeScale R z).comp (differenceAlphabet R z⁻¹) := by
  apply power_algHom_ext
  intro j
  rw [AlgHom.comp_apply, letterMinusOneAlphabet_powerSum, differenceAlphabet_powerSum,
    map_smul, degreeScale_powerSum, smul_smul, sub_mul, one_mul,
    inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz)]

/-- Reversal of the difference alphabet on a homogeneous symmetric function. -/
theorem letterMinusOneAlphabet_homogeneous (R : Type*) [Field R] [Algebra ℚ R]
    (z : R) (hz : z ≠ 0) {n : ℕ} {f : SymmetricFunction R} (hf : IsHomogeneous f n) :
    letterMinusOneAlphabet R z f = z ^ n • differenceAlphabet R z⁻¹ f := by
  rw [letterMinusOneAlphabet_eq_scale R z hz, AlgHom.comp_apply]
  apply degreeScale_of_isHomogeneous
  exact powerScale_isHomogeneous R _ hf

end LeanSF.SymmetricFunction

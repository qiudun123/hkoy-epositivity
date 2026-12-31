module

public import Papers.HKOYEPositivity.MacdonaldF
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # The plethystic quotient in the negative-power specialization

The intermediate operation X/(1−q⁻ᵏ) requires all the power-sum denominators
to be nonzero. This file uses that operation only for nonsingular parameters.
The polynomial identity in MacdonaldF remains valid without this restriction. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- The example pⱼ[(xᵏ−1)X] with its exponent written as a product. -/
theorem letterMinusOne_power {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (k : ℕ) (j : ℕ+) :
    letterMinusOneAlphabet R (x^k) (powerSum R j) =
      (x^(k * (j : ℕ)) - 1) • powerSum R j := by
  rw [letterMinusOneAlphabet_powerSum, pow_mul]

/-- Homogeneous degree n gives the scalar xᵏⁿ on the scaled alphabet xᵏX. -/
theorem homogeneous_power_scale {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (k : ℕ) {n : ℕ} {f : SymmetricFunction R} (hf : IsHomogeneous f n) :
    degreeScale R (x^k) f = x^(k*n) • f := by
  rw [degreeScale_of_isHomogeneous R _ hf, pow_mul]

variable {K : Type} [Field K] [Algebra ℚ K]

/-- The plethystic division X/(1−y), with the full nonsingularity condition on
its power sums. -/
noncomputable def quotientAlphabet (y : K) (hy : ∀ j : ℕ+, 1 - y ^ (j : ℕ) ≠ 0) :
    SymmetricFunction K ≃ₐ[K] SymmetricFunction K :=
  (powerScaleEquiv K (oneMinusPowerUnit K y hy)).symm

/-- Division of the j-th power sum by 1−yʲ. -/
theorem quotientAlphabet_powerSum (y : K) (hy : ∀ j : ℕ+, 1 - y ^ (j : ℕ) ≠ 0) (j : ℕ+) :
    quotientAlphabet y hy (powerSum K j) = (1 - y ^ (j : ℕ))⁻¹ • powerSum K j := by
  rw [quotientAlphabet, powerScaleEquiv_symm_powerSum, Units.val_inv_eq_inv_val]
  rfl

/-- The quotient alphabet undoes multiplication by (1−y). -/
theorem quotientAlphabet_difference (y : K) (hy : ∀ j : ℕ+, 1 - y ^ (j : ℕ) ≠ 0)
    (f : SymmetricFunction K) :
    quotientAlphabet y hy (differenceAlphabet K y f) = f :=
  (powerScaleEquiv K (oneMinusPowerUnit K y hy)).symm_apply_apply f

/-- The quotient (z−1)/(1−z⁻¹) equals z. -/
theorem letter_div_inverse_difference {F : Type*} [Field F]
    (z : F) (hz : z ≠ 0) (hd : 1 - z⁻¹ ≠ 0) :
    (z - 1) / (1 - z⁻¹) = z := by
  rw [div_eq_iff hd, mul_sub, mul_one, mul_inv_cancel₀ hz]

/-- The same cancellation holds as an equality of alphabets, simultaneously
on all power sums. -/
theorem letterMinusOne_comp_quotient (z : K) (hz : z ≠ 0)
    (hd : ∀ j : ℕ+, 1 - z⁻¹ ^ (j : ℕ) ≠ 0) :
    (letterMinusOneAlphabet K z).comp (quotientAlphabet z⁻¹ hd).toAlgHom =
      degreeScale K z := by
  apply power_algHom_ext
  intro j
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, quotientAlphabet_powerSum, map_smul,
    letterMinusOneAlphabet_powerSum, degreeScale_powerSum, smul_smul, mul_comm, ← div_eq_mul_inv]
  exact congrArg (fun a => a • powerSum K j) (by
    rw [inv_pow]
    exact letter_div_inverse_difference (z^(j : ℕ)) (pow_ne_zero _ hz)
      (by simpa only [inv_pow] using hd j))

/-- The defining relation of the modified form after a nonsingular specialization,
with its plethystic quotient still present. -/
theorem modifiedMacdonaldAt_quotient {n : ℕ} (μ : Nat.Partition n) (x z : K)
    (hz : z ≠ 0) (hd : ∀ j : ℕ+, 1 - z⁻¹ ^ (j : ℕ) ≠ 0) :
    modifiedMacdonaldAt μ x z =
      z ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) •
        quotientAlphabet z⁻¹ hd (macdonaldJAt μ x z⁻¹) := by
  rw [macdonaldJAt_modified μ x _ (inv_ne_zero hz), inv_inv, map_smul,
    quotientAlphabet_difference, inv_pow, ← mul_smul, mul_inv_cancel₀ (pow_ne_zero _ hz),
    one_smul]

/-- All power-sum denominators for the manuscript's parameter are nonzero. -/
theorem inverse_q_power_denominators {k : ℕ} (hk : 1 ≤ k) (j : ℕ+) :
    1 - (q^k)⁻¹ ^ (j : ℕ) ≠ 0 := by
  rw [inv_pow, ← pow_mul]
  exact sub_ne_zero.mpr (inv_ne_one.mpr (q_pow_ne_one _ (Nat.mul_pos hk j.property))).symm

/-- The chain of equalities from the modified form to the manuscript's
normalization, using the actual quotient on the field of independent parameters. -/
theorem modifiedMacdonaldAt_q_power {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    letterMinusOneAlphabet RationalFunction (q^k) (modifiedMacdonaldAt μ q (q^k)) =
      q^(k * rowWeight (YoungDiagram.ofPartition μ)) • macdonaldJAt μ q ((q^k)⁻¹) := by
  have hq : q^k ≠ 0 := pow_ne_zero _ (parameter_ne_zero 0)
  let d := ∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1
  let J := macdonaldJAt μ q ((q^k)⁻¹)
  calc
    _ = q^(k*d) • letterMinusOneAlphabet RationalFunction (q^k)
        (quotientAlphabet ((q^k)⁻¹) (inverse_q_power_denominators hk) J) := by
          rw [modifiedMacdonaldAt_quotient μ q _ hq (inverse_q_power_denominators hk),
            map_smul, pow_mul]
    _ = q^(k*d) • degreeScale RationalFunction (q^k) J :=
      congrArg (fun f => q^(k*d) • f) (DFunLike.congr_fun
        (letterMinusOne_comp_quotient _ hq (inverse_q_power_denominators hk)) J)
    _ = q^(k*d + k*n) • J := by
      rw [homogeneous_power_scale q k (show IsHomogeneous J n from
        macdonaldJAt_homogeneous _ _ _), ← mul_smul, pow_add]
    _ = _ := by
      rw [rowWeight_eq_degree_add_moment, Nat.mul_add, Nat.add_comm (k*n)]

end LeanSF.HKOYEPositivity

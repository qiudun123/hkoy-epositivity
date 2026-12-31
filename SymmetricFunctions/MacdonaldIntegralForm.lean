module

public import SymmetricFunctions.ParameterRowOmega
public import SymmetricFunctions.ParameterDualPrincipal
public import SymmetricFunctions.MonomialNaturality
public import SymmetricFunctions.SchurHall
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Inversion of the second parameter and the ordinary Macdonald normalization -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- The substitution q ↦ q, t ↦ t⁻¹ lifts to the entire fraction field by
algebraic independence of the new coordinate tuple. -/
noncomputable def tInversionHom : RationalFunction →ₐ[ℚ] RationalFunction :=
  IsFractionRing.liftAlgHom (g := MvPolynomial.aeval (R := ℚ) (Function.update parameter 1 t⁻¹))
    (algebraicIndependent_update_inv parameter parameter_algebraicIndependent 1)

/-- Evaluation of the lifted substitution on the embedded polynomial ring. -/
theorem tInversionHom_algebraMap (p : ParameterPolynomial) :
    tInversionHom (algebraMap ParameterPolynomial RationalFunction p) =
      MvPolynomial.aeval (Function.update parameter 1 t⁻¹) p := by
  exact IsFractionRing.lift_algebraMap
    (show Function.Injective (MvPolynomial.aeval (R := ℚ) (Function.update parameter 1 t⁻¹)) from
      algebraicIndependent_update_inv parameter parameter_algebraicIndependent 1) p

/-- The first parameter stays fixed. -/
theorem tInversionHom_q : tInversionHom q = q := by
  rw [q, parameter, tInversionHom_algebraMap, MvPolynomial.aeval_X]
  exact Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ _

/-- The second parameter is inverted. -/
theorem tInversionHom_t : tInversionHom t = t⁻¹ := by
  rw [t, parameter, tInversionHom_algebraMap, MvPolynomial.aeval_X, Function.update_self]
  rfl

/-- Two applications are the identity, also on arbitrary fractions. -/
theorem tInversionHom_involutive : Function.Involutive tInversionHom := by
  have h : tInversionHom.comp
      (MvPolynomial.aeval (R := ℚ) (Function.update parameter 1 t⁻¹)) =
      IsScalarTower.toAlgHom ℚ ParameterPolynomial RationalFunction := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    change tInversionHom (Function.update parameter 1 t⁻¹ i) = parameter i
    fin_cases i
    · exact tInversionHom_q
    · change tInversionHom t⁻¹ = t
      rw [map_inv₀, tInversionHom_t, inv_inv]
  have hfield : tInversionHom.toRingHom.comp tInversionHom.toRingHom =
      RingHom.id RationalFunction := by
    apply IsFractionRing.ringHom_ext (A := ParameterPolynomial)
    intro p
    change tInversionHom (tInversionHom
      (algebraMap ParameterPolynomial RationalFunction p)) = _
    rw [tInversionHom_algebraMap]
    exact DFunLike.congr_fun h p
  intro f
  exact DFunLike.congr_fun hfield f

/-- The field involution required for the passage between J and H̃. -/
noncomputable def tInversion : RationalFunction ≃ₐ[ℚ] RationalFunction :=
  AlgEquiv.ofBijective tInversionHom tInversionHom_involutive.bijective

/-- Reversing the second variable fixes q. -/
@[simp] theorem tInversion_q : tInversion q = q := tInversionHom_q

/-- The second generator maps to its reciprocal. -/
@[simp] theorem tInversion_t : tInversion t = t⁻¹ := tInversionHom_t

/-- Applying the t substitution twice fixes each rational function. -/
@[simp] theorem tInversion_involutive (r : RationalFunction) :
    tInversion (tInversion r) = r := tInversionHom_involutive r

/-- Apply t-inversion to coefficients, with elementary generators fixed. -/
noncomputable def coefficientTInversion : Symmetric ≃+* Symmetric :=
  MvPolynomial.mapEquiv ℕ tInversion.toRingEquiv

/-- Inverting t acts by mapping each coefficient in the symmetric function. -/
theorem coefficientTInversion_apply (f : Symmetric) :
    coefficientTInversion f = mapCoefficients tInversion.toRingHom f := rfl

/-- Inverting t transforms the scalar in a scalar multiple by the field automorphism. -/
theorem coefficientTInversion_smul (r : RationalFunction) (f : Symmetric) :
    coefficientTInversion (r • f) = tInversion r • coefficientTInversion f :=
  mapCoefficients_smul tInversion.toRingHom r f

/-- Inverting t preserves weighted homogeneity. -/
theorem coefficientTInversion_isHomogeneous {n : ℕ} {f : Symmetric}
    (hf : IsHomogeneous f n) : IsHomogeneous (coefficientTInversion f) n :=
  mapCoefficients_isHomogeneous tInversion.toRingHom hf

/-- Inverting t twice recovers the input symmetric function. -/
@[simp] theorem coefficientTInversion_involutive (f : Symmetric) :
    coefficientTInversion (coefficientTInversion f) = f := by
  have h : tInversion.toRingHom.comp tInversion.toRingHom = RingHom.id RationalFunction := by
    ext r
    exact tInversion_involutive r
  simp only [coefficientTInversion_apply, mapCoefficients_comp, h, mapCoefficients_id]

/-- Inverting t fixes every individual power sum. -/
@[simp] theorem coefficientTInversion_powerSum (k : ℕ+) :
    coefficientTInversion (powerSum RationalFunction k) = powerSum RationalFunction k :=
  mapCoefficients_powerSum tInversion.toRingHom k

/-- Inverting t fixes each Schur function. -/
@[simp] theorem coefficientTInversion_schur {n : ℕ} (μ : Nat.Partition n) :
    coefficientTInversion (schur RationalFunction μ) = schur RationalFunction μ :=
  mapCoefficients_schur tInversion.toRingHom μ

/-- Inverting t fixes the monomial symmetric functions. -/
@[simp] theorem coefficientTInversion_monomial {n : ℕ} (μ : Nat.Partition n) :
    coefficientTInversion (monomialSymmetric RationalFunction μ) =
      monomialSymmetric RationalFunction μ :=
  mapCoefficients_monomialSymmetric tInversion.toRingHom μ

/-- Conjugating any power scaling applies the field involution to its factors. -/
theorem coefficientTInversion_powerScale (a : ℕ+ → RationalFunction) (f : Symmetric) :
    coefficientTInversion (powerScale RationalFunction a f) =
      powerScale RationalFunction (fun k => tInversion (a k)) (coefficientTInversion f) := by
  let : Algebra RationalFunction RationalFunction := tInversion.toRingHom.toAlgebra
  exact coefficientBaseChange_powerScale RationalFunction RationalFunction a f

/-- Inverting t commutes with the Hall involution. -/
theorem coefficientTInversion_omega (f : Symmetric) :
    coefficientTInversion (omega RationalFunction f) =
      omega RationalFunction (coefficientTInversion f) := by
  let : Algebra RationalFunction RationalFunction := tInversion.toRingHom.toAlgebra
  exact coefficientBaseChange_omega RationalFunction RationalFunction f

/-- Inverting t preserves the virtual alphabet (1−q)X. -/
theorem coefficientTInversion_oneMinusQ (f : Symmetric) :
    coefficientTInversion (oneMinusParameter 0 f) = oneMinusParameter 0 (coefficientTInversion f) := by
  have h := coefficientTInversion_powerScale (fun k => 1 - q ^ (k : ℕ)) f
  simp only [map_sub, map_one, map_pow, tInversion_q] at h
  exact h

/-- Substitution by (1−t⁻¹)X and its inverse, with no coefficient change. -/
noncomputable def oneMinusInvertedT : Symmetric ≃ₐ[RationalFunction] Symmetric :=
  powerScaleEquiv RationalFunction (fun k => Units.mk0 (1 - t⁻¹ ^ (k : ℕ))
    (by
      have ha := one_sub_parameter_pow_ne_zero 1 k k.property
      have hb := (map_ne_zero tInversion).mpr ha
      change tInversion (1 - t ^ (k : ℕ)) ≠ 0 at hb
      simpa only [map_sub, map_one, map_pow, tInversion_t] using hb))

/-- On pᵣ the virtual alphabet (1−t⁻¹)X contributes the multiplier 1−t⁻ʳ. -/
@[simp] theorem oneMinusInvertedT_powerSum (k : ℕ+) :
    oneMinusInvertedT (powerSum RationalFunction k) =
      (1 - t⁻¹ ^ (k : ℕ)) • powerSum RationalFunction k :=
  powerScale_powerSum RationalFunction (fun j => 1 - t⁻¹ ^ (j : ℕ)) k

/-- Inverting t changes (1−t)X into (1−t⁻¹)X. -/
theorem coefficientTInversion_oneMinusT (f : Symmetric) :
    coefficientTInversion (oneMinusParameter 1 f) = oneMinusInvertedT (coefficientTInversion f) := by
  have h := coefficientTInversion_powerScale (fun k => 1 - t ^ (k : ℕ)) f
  simp only [map_sub, map_one, map_pow, tInversion_t] at h
  exact h

/-- The sign and degree factor produced by ω and the inverted alphabet. -/
theorem omega_oneMinusInvertedT (f : Symmetric) :
    omega RationalFunction (oneMinusInvertedT f) =
      degreeScale RationalFunction (-t⁻¹) (oneMinusParameter 1 f) := by
  suffices h : (omega RationalFunction).toAlgHom.comp oneMinusInvertedT.toAlgHom =
      (degreeScale RationalFunction (-t⁻¹)).comp (oneMinusParameter 1).toAlgHom from
    DFunLike.congr_fun h f
  apply power_algHom_ext
  intro k
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, oneMinusInvertedT_powerSum,
    oneMinusParameter_powerSum, map_smul, omega_powerSum, degreeScale_eq_powerScale,
    powerScale_powerSum, smul_smul]
  congr 1
  change _ = (1 - t ^ (k : ℕ)) * (-t⁻¹) ^ (k : ℕ)
  have ht : t ≠ 0 := parameter_ne_zero 1
  rw [neg_pow t⁻¹, inv_pow, mul_left_comm (1 - _) ((-1) ^ (k : ℕ)), sub_mul 1 (t ^ (k : ℕ)),
      one_mul, mul_inv_cancel₀ (pow_ne_zero _ ht)]
  have he : (k : ℕ) - 1 + 1 = (k : ℕ) := Nat.sub_add_cancel k.property
  conv => rhs; lhs; rw [← he, pow_succ]
  ring

/-- Inverting the coefficients of the dual basis restores the ordinary
(1-t)-plethysm up to the uniform degree factor. -/
theorem coefficientTInversion_parameterDual {n : ℕ} (μ : Nat.Partition n) :
    coefficientTInversion (parameterDualMacdonaldBasis 0 n μ).val =
      (-t⁻¹)^n • oneMinusParameter 1 (coefficientTInversion (modifiedMacdonald μ)) := by
  rw [parameterDualMacdonaldBasis_coe]
  change coefficientTInversion (parameterCompleteCoordinates 1 (modifiedMacdonald μ)) = _
  rw [parameterCompleteCoordinates_apply, coefficientTInversion_omega,
    coefficientTInversion_oneMinusT, omega_oneMinusInvertedT,
    degreeScale_of_isHomogeneous _ _ (oneMinusParameter_isHomogeneous 1
      (coefficientTInversion_isHomogeneous (modifiedMacdonald_isHomogeneous μ)))]

/-- Within each column the leg lengths are precisely the row numbers,
read in the reverse order. -/
theorem sum_diagram_leg_eq_sum_row (D : YoungDiagram) :
    ∑ c ∈ D.cells, diagramLeg D c = ∑ c ∈ D.cells, c.1 := by
  have hf : ∀ c ∈ D.cells, c.2 ∈ Finset.range (D.rowLen 0) := by
    intro c hc
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp
      (D.up_left_mem (Nat.zero_le _) (le_refl _) hc))
  rw [← Finset.sum_fiberwise_of_maps_to hf (diagramLeg D),
    ← Finset.sum_fiberwise_of_maps_to hf Prod.fst]
  refine Finset.sum_congr rfl ?_
  intro j _
  change ∑ c ∈ D.col j, diagramLeg D c = ∑ c ∈ D.col j, c.1
  rw [YoungDiagram.col_eq_prod]
  simp only [Finset.sum_product, Finset.sum_singleton, diagramLeg]
  rw [← Finset.sum_range_reflect (fun i => i) (D.colLen j)]
  exact Finset.sum_congr rfl fun i _ => by omega

/-- Macdonald's ordinary leading normalization, before the integral factor. -/
noncomputable def macdonaldP {n : ℕ} (μ : Nat.Partition n) : Symmetric :=
  (tInversion (parameterDualLeading μ))⁻¹ •
    coefficientTInversion (parameterDualMacdonaldBasis 0 n μ).val

/-- The ordinary Macdonald hook product cμ(q,t). -/
noncomputable def macdonaldC {n : ℕ} (μ : Nat.Partition n) : RationalFunction :=
  let D := YoungDiagram.ofPartition μ
  ∏ c ∈ D.cells, (1 - q ^ diagramArm D c * t ^ (diagramLeg D c + 1))

/-- Macdonald's integral form. -/
noncomputable def macdonaldJ {n : ℕ} (μ : Nat.Partition n) : Symmetric :=
  macdonaldC μ • macdonaldP μ

/-- Converting the actual leading coefficient to the usual integral factor. -/
theorem tInversion_parameterDualLeading {n : ℕ} (μ : Nat.Partition n) :
    tInversion (parameterDualLeading μ) =
      (-t⁻¹)^n * (t⁻¹ ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1)) * macdonaldC μ := by
  let D := YoungDiagram.ofPartition μ
  rw [parameterDualLeading_eq_product, map_prod, macdonaldC]
  have hcard : D.cells.card = n := YoungDiagram.card_ofPartition μ
  have hh : (-t⁻¹)^n = ∏ _c ∈ D.cells, -t⁻¹ := by rw [Finset.prod_const, hcard]
  rw [hh, ← sum_diagram_leg_eq_sum_row, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro c _
  rw [map_sub, map_pow, map_pow, tInversion_q, tInversion_t]
  have ht : t ≠ 0 := parameter_ne_zero 1
  have h1 (k : ℕ) : t⁻¹ ^ (k+1) * t ^ (k+1) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht)]
  change q ^ diagramArm D c - t⁻¹ ^ (diagramLeg D c + 1) =
    -t⁻¹ * t⁻¹ ^ diagramLeg D c * (1 - q ^ diagramArm D c * t ^ (diagramLeg D c + 1))
  rw [neg_mul, ← pow_succ', neg_mul, mul_sub, mul_one, mul_left_comm _ (q ^ _), h1, mul_one]
  ring

/-- Inverting the parameter preserves the nonzero leading coordinate used to normalize P. -/
theorem tInversion_parameterDualLeading_ne_zero {n : ℕ} (μ : Nat.Partition n) :
    tInversion (parameterDualLeading μ) ≠ 0 :=
  (map_ne_zero tInversion).mpr (parameterDualMacdonald_q_leading_ne_zero n μ)

/-- The product of the independent-parameter hook factors never vanishes. -/
theorem macdonaldC_ne_zero {n : ℕ} (μ : Nat.Partition n) : macdonaldC μ ≠ 0 := by
  intro h
  have := tInversion_parameterDualLeading_ne_zero μ
  rw [tInversion_parameterDualLeading, h, mul_zero] at this
  exact this rfl

/-- The monic normalization of a degree-n eigenfunction stays in degree n. -/
theorem macdonaldP_isHomogeneous {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (macdonaldP μ) n :=
  (homogeneousSubmodule RationalFunction n).smul_mem _
    (coefficientTInversion_isHomogeneous (parameterDualMacdonaldBasis 0 n μ).property)

/-- Multiplication by the integral-form factor preserves degree n. -/
theorem macdonaldJ_isHomogeneous {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (macdonaldJ μ) n :=
  (homogeneousSubmodule RationalFunction n).smul_mem _ (macdonaldP_isHomogeneous μ)

/-- Passage from the genuine integral form to the modified form,
expressed as a polynomial substitution in the ordinary direction. -/
theorem macdonaldJ_eq_modified {n : ℕ} (μ : Nat.Partition n) :
    macdonaldJ μ = t ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) •
      oneMinusParameter 1 (coefficientTInversion (modifiedMacdonald μ)) := by
  have ht : t ≠ 0 := parameter_ne_zero 1
  have h (m : ℕ) : t⁻¹ ^ m * t ^ m = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m ht)]
  apply (smul_right_inj (tInversion_parameterDualLeading_ne_zero μ)).mp
  rw [macdonaldJ, macdonaldP, smul_comm _ (macdonaldC μ),
    smul_inv_smul₀ (tInversion_parameterDualLeading_ne_zero μ),
    coefficientTInversion_parameterDual, tInversion_parameterDualLeading, mul_smul,
    smul_comm _ (macdonaldC μ), mul_smul, ← mul_smul (t⁻¹ ^ _) (t ^ _), h, one_smul]

/-- The t-inverted integral form is a direct polynomial transform of H̃. -/
theorem coefficientTInversion_macdonaldJ {n : ℕ} (μ : Nat.Partition n) :
    coefficientTInversion (macdonaldJ μ) =
      t⁻¹ ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) •
        oneMinusInvertedT (modifiedMacdonald μ) := by
  rw [macdonaldJ_eq_modified, coefficientTInversion_smul, map_pow, tInversion_t,
    coefficientTInversion_oneMinusT, coefficientTInversion_involutive]

/-- The usual definition H̃μ[X;q,t] = t^n(μ) Jμ[X/(1−t⁻¹);q,t⁻¹],
including the empty partition. -/
theorem modifiedMacdonald_eq_macdonaldJ {n : ℕ} (μ : Nat.Partition n) :
    modifiedMacdonald μ = t ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) •
      oneMinusInvertedT.symm (coefficientTInversion (macdonaldJ μ)) := by
  have ht : t ≠ 0 := parameter_ne_zero 1
  rw [coefficientTInversion_macdonaldJ, map_smul, AlgEquiv.symm_apply_apply,
    inv_pow, smul_inv_smul₀ (pow_ne_zero _ ht)]

end LeanSF.CoefficientField

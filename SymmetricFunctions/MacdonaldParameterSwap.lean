module

public import SymmetricFunctions.MacdonaldCharacterization
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Exchanging the two Macdonald parameters -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- The polynomial substitution exchanging the independent parameters is injective. -/
theorem swapParameterIndependent :
    AlgebraicIndependent ℚ (fun i : Fin 2 => parameter i.rev) :=
  parameter_algebraicIndependent.comp (fun i : Fin 2 => i.rev) (by
    intro i j h
    simpa only [Fin.rev_rev] using congrArg Fin.rev h)

/-- Extend parameter transposition to the field of fractions. -/
noncomputable def parameterSwapHom : RationalFunction →ₐ[ℚ] RationalFunction :=
  IsFractionRing.liftAlgHom (g := MvPolynomial.aeval (R := ℚ) (fun i : Fin 2 => parameter i.rev))
    swapParameterIndependent

/-- On embedded parameter polynomials the exchange is evaluation at the interchanged generators. -/
theorem parameterSwapHom_algebraMap (p : ParameterPolynomial) :
    parameterSwapHom (algebraMap ParameterPolynomial RationalFunction p) =
      MvPolynomial.aeval (fun i : Fin 2 => parameter i.rev) p := by
  exact IsFractionRing.lift_algebraMap
    (show Function.Injective (MvPolynomial.aeval (R := ℚ) (fun i : Fin 2 => parameter i.rev)) from
      swapParameterIndependent) p

/-- Reversing the two indices gives the exchanged parameter. -/
theorem parameterSwapHom_parameter (i : Fin 2) :
    parameterSwapHom (parameter i) = parameter i.rev := by
  rw [parameter, parameterSwapHom_algebraMap, MvPolynomial.aeval_X]

/-- Exchanging the rational parameters twice recovers the input. -/
theorem parameterSwapHom_involutive : Function.Involutive parameterSwapHom := by
  have h : parameterSwapHom.comp
      (MvPolynomial.aeval (R := ℚ) (fun i : Fin 2 => parameter i.rev)) =
      IsScalarTower.toAlgHom ℚ ParameterPolynomial RationalFunction := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, parameterSwapHom_parameter, Fin.rev_rev]
    rfl
  have hfield : parameterSwapHom.toRingHom.comp parameterSwapHom.toRingHom =
      RingHom.id RationalFunction := by
    apply IsFractionRing.ringHom_ext (A := ParameterPolynomial)
    intro p
    change parameterSwapHom (parameterSwapHom
      (algebraMap ParameterPolynomial RationalFunction p)) = _
    rw [parameterSwapHom_algebraMap]
    exact DFunLike.congr_fun h p
  intro f
  exact DFunLike.congr_fun hfield f

/-- The involution of ℚ(q,t) sending q to t and t to q. -/
noncomputable def parameterSwap : RationalFunction ≃ₐ[ℚ] RationalFunction :=
  AlgEquiv.ofBijective parameterSwapHom parameterSwapHom_involutive.bijective

/-- Reversing the two indices gives the exchanged parameter. -/
@[simp] theorem parameterSwap_parameter (i : Fin 2) : parameterSwap (parameter i) = parameter i.rev :=
  parameterSwapHom_parameter i

/-- The first generator maps to the second. -/
@[simp] theorem parameterSwap_q : parameterSwap q = t := parameterSwap_parameter 0

/-- The second generator maps to the first. -/
@[simp] theorem parameterSwap_t : parameterSwap t = q := parameterSwap_parameter 1

/-- Exchanging the rational parameters twice recovers the input. -/
@[simp] theorem parameterSwap_involutive (r : RationalFunction) :
    parameterSwap (parameterSwap r) = r := parameterSwapHom_involutive r

/-- On embedded parameter polynomials the exchange is evaluation at the interchanged generators. -/
theorem parameterSwap_algebraMap (p : ParameterPolynomial) :
    parameterSwap (algebraMap ParameterPolynomial RationalFunction p) =
      MvPolynomial.aeval (fun i : Fin 2 => parameter i.rev) p :=
  parameterSwapHom_algebraMap p

/-- Exchange the parameters of all coefficients, with the alphabet fixed. -/
noncomputable def coefficientSwap : Symmetric ≃+* Symmetric :=
  MvPolynomial.mapEquiv ℕ parameterSwap.toRingEquiv

/-- Exchanging q and t acts by mapping each coefficient in the symmetric function. -/
theorem coefficientSwap_apply (f : Symmetric) :
    coefficientSwap f = mapCoefficients parameterSwap.toRingHom f := rfl

/-- Exchanging q and t acts on a constant function by the corresponding field automorphism. -/
@[simp] theorem coefficientSwap_C (r : RationalFunction) :
    coefficientSwap (MvPolynomial.C r) = MvPolynomial.C (parameterSwap r) :=
  MvPolynomial.map_C _ _

/-- Exchanging q and t transforms the scalar in a scalar multiple by the field automorphism. -/
theorem coefficientSwap_smul (r : RationalFunction) (f : Symmetric) :
    coefficientSwap (r • f) = parameterSwap r • coefficientSwap f :=
  mapCoefficients_smul parameterSwap.toRingHom r f

/-- Exchanging q and t preserves weighted homogeneity. -/
theorem coefficientSwap_isHomogeneous {n : ℕ} {f : Symmetric} (hf : IsHomogeneous f n) :
    IsHomogeneous (coefficientSwap f) n :=
  mapCoefficients_isHomogeneous parameterSwap.toRingHom hf

/-- Exchanging q and t twice recovers the input symmetric function. -/
@[simp] theorem coefficientSwap_involutive (f : Symmetric) :
    coefficientSwap (coefficientSwap f) = f := by
  have h : parameterSwap.toRingHom.comp parameterSwap.toRingHom = RingHom.id RationalFunction := by
    ext r
    exact parameterSwap_involutive r
  simp only [coefficientSwap_apply, mapCoefficients_comp, h, mapCoefficients_id]

/-- Exchanging q and t fixes all elementary functions. -/
@[simp] theorem coefficientSwap_elementary (k : ℕ) :
    coefficientSwap (elementary RationalFunction k) = elementary RationalFunction k :=
  mapCoefficients_elementary parameterSwap.toRingHom k

/-- Exchanging q and t fixes all complete functions. -/
@[simp] theorem coefficientSwap_complete (k : ℕ) :
    coefficientSwap (complete RationalFunction k) = complete RationalFunction k :=
  mapCoefficients_complete parameterSwap.toRingHom k

/-- Exchanging q and t fixes every individual power sum. -/
@[simp] theorem coefficientSwap_powerSum (k : ℕ+) :
    coefficientSwap (powerSum RationalFunction k) = powerSum RationalFunction k :=
  mapCoefficients_powerSum parameterSwap.toRingHom k

/-- Exchanging q and t fixes each Schur function. -/
@[simp] theorem coefficientSwap_schur {n : ℕ} (μ : Nat.Partition n) :
    coefficientSwap (schur RationalFunction μ) = schur RationalFunction μ :=
  mapCoefficients_schur parameterSwap.toRingHom μ

/-- Exchanging q and t fixes the monomial symmetric functions. -/
@[simp] theorem coefficientSwap_monomial {n : ℕ} (μ : Nat.Partition n) :
    coefficientSwap (monomialSymmetric RationalFunction μ) = monomialSymmetric RationalFunction μ :=
  mapCoefficients_monomialSymmetric parameterSwap.toRingHom μ

/-- Exchanging q and t fixes products of power sums indexed by a partition. -/
@[simp] theorem coefficientSwap_powerProduct {n : ℕ} (μ : Nat.Partition n) :
    coefficientSwap (powerProduct RationalFunction μ) = powerProduct RationalFunction μ := by
  rw [powerProduct, map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro j hj
  exact coefficientSwap_powerSum ⟨j, μ.parts_pos hj⟩

/-- Exchanging q and t commutes with the Hall involution. -/
theorem coefficientSwap_omega (f : Symmetric) :
    coefficientSwap (omega RationalFunction f) = omega RationalFunction (coefficientSwap f) := by
  let : Algebra RationalFunction RationalFunction := parameterSwap.toRingHom.toAlgebra
  exact coefficientBaseChange_omega RationalFunction RationalFunction f

/-- Exchange of parameters inverts the scaling defining the ordinary
Macdonald bilinear form. -/
theorem coefficientSwap_macdonaldScale (f : Symmetric) :
    coefficientSwap (macdonaldScale f) = macdonaldScale.symm (coefficientSwap f) := by
  have h : coefficientSwap (powerScale RationalFunction (fun k => macdonaldFactor k) f) =
      powerScale RationalFunction (fun k => parameterSwap (macdonaldFactor k)) (coefficientSwap f) := by
    let : Algebra RationalFunction RationalFunction := parameterSwap.toRingHom.toAlgebra
    exact coefficientBaseChange_powerScale RationalFunction RationalFunction
      (fun k => macdonaldFactor k) f
  have hinv : (fun k : ℕ+ => parameterSwap (macdonaldFactor k)) =
      fun k : ℕ+ => (((macdonaldScaleUnit k)⁻¹ : RationalFunctionˣ) : RationalFunction) := by
    funext k
    change parameterSwap (macdonaldFactor k) = (macdonaldFactor k)⁻¹
    rw [macdonaldFactor, map_div₀, map_sub, map_sub, map_pow, map_pow,
      parameterSwap_q, parameterSwap_t, map_one, inv_div]
  rw [hinv] at h
  exact h


/-- The Hall form transforms naturally under parameter exchange. -/
theorem hallForm_coefficientSwap {n : ℕ} {f g : Symmetric}
    (hf : IsHomogeneous f n) (hg : IsHomogeneous g n) :
    hallForm RationalFunction (coefficientSwap f) (coefficientSwap g) =
      parameterSwap (hallForm RationalFunction f g) := by
  have hs (u : Symmetric) (hu : IsHomogeneous u n) :
      u = ∑ i : Nat.Partition n,
        (schurBasis RationalFunction n).repr ⟨u,hu⟩ i • schur RationalFunction i := by
    have h := congrArg (fun p : homogeneousSubmodule RationalFunction n => p.val)
      ((schurBasis RationalFunction n).sum_repr ⟨u,hu⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, schurBasis_coe] using h.symm
  rw [hs f hf, hs g hg]
  simp only [map_sum, coefficientSwap_smul, coefficientSwap_schur,
    map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hallForm_schur_schur,
    map_mul, apply_ite parameterSwap, map_one, map_zero]

end LeanSF.CoefficientField

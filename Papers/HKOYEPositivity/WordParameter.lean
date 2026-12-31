module

public import SymmetricFunctions.Core.MacdonaldEvaluation

/-! # The normalization of the finite Macdonald spectrum

First interchange q and t, then invert t. This sends the actual
finite swapped P to the finite dual eigenvector divided by its
monomial coefficient. The ordinary eigenvalue equation and the leading
coefficient therefore hold in every finite alphabet.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open CoefficientField FiniteKernel SymmetricFunction

variable {n s : ℕ}

/-- The coefficient change taking the paper's P(t,q) to the
normalization used in the finite Macdonald difference library. -/
noncomputable def spectralChange : RationalFunction ≃+* RationalFunction :=
  parameterSwap.toRingEquiv.trans tInversion.toRingEquiv

theorem spectralChange_apply (a : RationalFunction) :
    spectralChange a = tInversion (parameterSwap a) := rfl

theorem spectralChange_q : spectralChange q = t⁻¹ := by simp [spectralChange_apply]

theorem spectralChange_t : spectralChange t = q := by simp [spectralChange_apply]

theorem spectralChange_swappedP (s : ℕ) (μ : Nat.Partition n) :
    MvPolynomial.map spectralChange.toRingHom (finiteSwappedP s μ) =
      (parameterDualLeading μ)⁻¹ • homogeneousPolynomialSpecialize RationalFunction s n
        (parameterDualMacdonaldBasis 0 n μ) := by
  have h₁ : spectralChange.toRingHom.comp parameterSwap.toRingHom = tInversion.toRingHom := by
    ext a
    change tInversion (parameterSwap (parameterSwap a)) = tInversion a
    rw [parameterSwap_involutive]
  have h₂ : tInversion.toRingHom.comp tInversion.toRingHom = RingHom.id RationalFunction := by
    ext a
    exact tInversion_involutive a
  rw [finiteSwappedP_eq_map, MvPolynomial.map_map, h₁, finiteMacdonaldP_eq_map,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C,
    MvPolynomial.map_map, h₂, MvPolynomial.map_id, map_inv₀]
  change MvPolynomial.C (tInversion (tInversion (parameterDualLeading μ)))⁻¹ * _ = _
  rw [tInversion_involutive, Algebra.smul_def, MvPolynomial.algebraMap_eq]

theorem swappedP_difference (s : ℕ) (μ : Nat.Partition n) :
    finiteMacdonaldDifference (Fin s) 0 (MvPolynomial.map spectralChange.toRingHom (finiteSwappedP s μ)) =
      algebraMap RationalFunction (IndependentVariableField (Fin s)) (partitionCandidateEigenvalue μ) *
        MvPolynomial.aeval (independentNode RationalFunction)
          (MvPolynomial.map spectralChange.toRingHom (finiteSwappedP s μ)) := by
  rw [spectralChange_swappedP, map_smul, finiteMacdonaldDifference_parameterDualMacdonald, map_smul,
    Algebra.smul_def, Algebra.smul_def, mul_left_comm]

theorem swappedP_symmetric (s : ℕ) (μ : Nat.Partition n) :
    (finiteSwappedP s μ).IsSymmetric :=
  (specialize RationalFunction s (coefficientSwap (macdonaldP μ))).property

theorem swappedP_homogeneous (s : ℕ) (μ : Nat.Partition n) :
    (finiteSwappedP s μ).IsHomogeneous n :=
  specialize_isHomogeneous _ (coefficientSwap_isHomogeneous (macdonaldP_isHomogeneous μ)) s

theorem swappedP_leading (μ : Nat.Partition n) (hμ : partitionLength μ ≤ s) :
    (finiteSwappedP s μ).coeff (partitionFiniteSym s μ hμ).val.toFinsupp = 1 := by
  rw [finiteSwappedP_eq_map, MvPolynomial.coeff_map]
  change parameterSwap ((homogeneousPolynomialSpecialize RationalFunction s n (homogeneousMacdonaldP μ)).coeff
    (partitionFiniteSym s μ hμ).val.toFinsupp) = 1
  rw [homogeneousPolynomialSpecialize_coeff_shape, macdonaldP_monic, map_one]

/-- Embed the transformed coefficients in the function field of s independent variables. -/
noncomputable def spectralEval (s : ℕ) :
    RationalFunction →+* IndependentVariableField (Fin s) :=
  (algebraMap RationalFunction (IndependentVariableField (Fin s))).comp spectralChange.toRingHom

theorem spectralEval_apply (s : ℕ) (r : RationalFunction) :
    spectralEval s r = algebraMap RationalFunction (IndependentVariableField (Fin s))
      (spectralChange r) := rfl

theorem spectralEval_q_inv (s : ℕ) : (spectralEval s q)⁻¹ =
    algebraMap RationalFunction (IndependentVariableField (Fin s)) t := by
  rw [spectralEval_apply, spectralChange_q, map_inv₀, inv_inv]

theorem spectralEval_t (s : ℕ) : spectralEval s t =
    algebraMap RationalFunction (IndependentVariableField (Fin s)) q := by
  rw [spectralEval_apply, spectralChange_t]

theorem spectralEval_aeval (x : Fin s → IndependentVariableField (Fin s))
    (p : MvPolynomial (Fin s) RationalFunction) :
    MvPolynomial.eval₂Hom (spectralEval s) x p =
      MvPolynomial.aeval x (MvPolynomial.map spectralChange.toRingHom p) := by
  rw [MvPolynomial.aeval_eq_eval₂Hom]
  exact (MvPolynomial.eval₂_map _ _ _ _).symm

theorem spectralEval_injective (s : ℕ) :
    Function.Injective (MvPolynomial.eval₂Hom (spectralEval s) (independentNode RationalFunction)) := by
  intro p r h
  rw [spectralEval_aeval, spectralEval_aeval] at h
  exact MvPolynomial.map_injective _ spectralChange.injective (independentNode_aeval_injective h)


end LeanSF.HKOYEPositivity.ASEP

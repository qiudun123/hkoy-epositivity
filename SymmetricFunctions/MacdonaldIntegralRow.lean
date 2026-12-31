module

public import SymmetricFunctions.MacdonaldDualCauchy
public import SymmetricFunctions.DiagramHookProduct
public import SymmetricFunctions.ScalarPlethysticEvaluation
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # The one-row integral Macdonald polynomial and the hook-content formula -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Powers of q are distinct since the diagram weights are distinct. -/
theorem q_natural_powers_injective : Function.Injective (fun m : ℕ => q ^ m) := by
  intro i j h
  have he : cellParameterWeight (0,i) = cellParameterWeight (0,j) := by
    simpa only [cellParameterWeight, pow_zero, mul_one] using h
  exact congrArg Prod.snd (cellParameterWeight_injective he)

/-- The single row has row moment zero. -/
theorem sum_row_indiscrete (n : ℕ) :
    ∑ c ∈ (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).cells, c.1 = 0 := by
  rw [partitionDiagram_indiscrete]
  refine Finset.sum_eq_zero ?_
  intro c hc
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((mem_rectangleDiagram _ _ _).mp hc).1)

/-- t inversion leaves the geometric q-denominator unchanged. -/
theorem tInversion_geometricDenominator_q (n : ℕ) :
    tInversion (geometricCompleteDenominator RationalFunction q n) =
      geometricCompleteDenominator RationalFunction q n := by
  simp only [geometricCompleteDenominator, map_prod, map_sub, map_one, map_pow, tInversion_q]

/-- t inversion leaves the q-divided complete function unchanged. -/
theorem coefficientTInversion_parameterComplete_q (n : ℕ) :
    coefficientTInversion (parameterComplete 0 n) = parameterComplete 0 n := by
  apply (oneMinusParameter 0).injective
  have h : oneMinusParameter 0 (parameterComplete 0 n) = complete RationalFunction n :=
    (oneMinusParameter 0).apply_symm_apply _
  rw [← coefficientTInversion_oneMinusQ, h]
  exact mapCoefficients_complete tInversion.toRingHom n

/-- In ordinary normalization, the one-row integral polynomial is the
q-factorial denominator times hₙ[(1−t)X/(1−q)]. -/
theorem macdonaldJ_singleRow (n : ℕ) :
    macdonaldJ (Nat.Partition.indiscrete n) =
      geometricCompleteDenominator RationalFunction q n •
        macdonaldScale.symm (complete RationalFunction n) := by
  rw [macdonaldJ_eq_modified, sum_row_indiscrete, pow_zero, one_smul,
    modifiedMacdonald_indiscrete, coefficientTInversion_smul, tInversion_geometricDenominator_q,
    coefficientTInversion_parameterComplete_q, map_smul]
  congr 1
  apply macdonaldScale.injective
  rw [macdonaldScale_oneMinusT, AlgEquiv.apply_symm_apply]
  exact (oneMinusParameter 0).apply_symm_apply _

/-- The reciprocal scaling realizes the scalar ratio alphabet at a single letter. -/
theorem oneAlphabet_inverseMacdonaldScale (f : Symmetric) :
    oneAlphabet RationalFunction (macdonaldScale.symm f) =
    scalarAlphabet ((1 - t) / (1 - q)) f := by
  suffices h : (oneAlphabet RationalFunction).comp macdonaldScale.symm.toAlgHom =
      scalarAlphabet ((1 - t) / (1 - q)) from DFunLike.congr_fun h f
  apply power_algHom_ext
  intro k
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, scalarAlphabet_powerSum,
    map_div₀, map_sub, map_sub, map_one, adams_q, adams_t]
  change oneAlphabet RationalFunction
    ((powerScaleEquiv RationalFunction macdonaldScaleUnit).symm (powerSum RationalFunction k)) = _
  rw [powerScaleEquiv_symm_powerSum, map_smul, smul_eq_mul,
      show oneAlphabet RationalFunction (powerSum RationalFunction k) = 1 from
        oneAlphabet_powerSumAux _ _ k.property, mul_one]
  change (macdonaldFactor k)⁻¹ = _
  rw [macdonaldFactor, inv_div]

/-- Schur coordinates of the scaled complete polynomial are principal
evaluations on the ratio alphabet. -/
theorem hallForm_inverseMacdonaldScale_complete {n : ℕ} (μ : Nat.Partition n) :
    hallForm RationalFunction (macdonaldScale.symm (complete RationalFunction n))
      (schur RationalFunction μ) =
    scalarAlphabet ((1 - t) / (1 - q)) (schur RationalFunction μ) := by
  have hf : IsHomogeneous (macdonaldScale.symm (schur RationalFunction μ)) n :=
    powerScaleEquiv_symm_isHomogeneous _ macdonaldScaleUnit (schur_isHomogeneous _ μ)
  have hh : hallForm RationalFunction (macdonaldScale.symm (complete RationalFunction n))
      (schur RationalFunction μ) = hallForm RationalFunction (complete RationalFunction n)
        (macdonaldScale.symm (schur RationalFunction μ)) :=
    hallForm_powerScaleEquiv_symm_adjoint _ macdonaldScaleUnit _ _
  rw [hh, (hallForm_isSymm RationalFunction).eq, ← schur_indiscrete, ← oneAlphabet_inverseMacdonaldScale]
  exact hallForm_singleRow_eq_oneAlphabet n ⟨_,hf⟩

/-- The degree-n Schur expansion of hₙ[(1−t)X/(1−q)]. -/
theorem inverseMacdonaldScale_complete_expansion (n : ℕ) :
    macdonaldScale.symm (complete RationalFunction n) =
      ∑ μ : Nat.Partition n, scalarAlphabet ((1 - t) / (1 - q)) (schur RationalFunction μ) •
        schur RationalFunction μ := by
  let f : homogeneousSubmodule RationalFunction n :=
    ⟨_, powerScaleEquiv_symm_isHomogeneous _ macdonaldScaleUnit (complete_isHomogeneous _ n)⟩
  have h := congrArg (fun g : homogeneousSubmodule RationalFunction n => g.val)
    ((schurBasis RationalFunction n).sum_repr f)
  simp only [Submodule.coe_sum, Submodule.coe_smul, schurBasis_coe] at h
  refine h.symm.trans (Finset.sum_congr rfl ?_)
  intro μ _
  rw [← hallForm_schur_eq_schurCoeff, (hallForm_isSymm RationalFunction).eq,
      ← hallForm_inverseMacdonaldScale_complete]
  rfl

/-- The principal generating polynomial in the virtual letter evaluates at
u=t to the required plethystic specialization of any symmetric function. -/
theorem eval_geometricDifferencePolynomial_t (f : Symmetric) :
    (geometricDifferencePolynomial RationalFunction q f).eval t =
      scalarAlphabet ((1-t)/(1-q)) f := by
  suffices h : (Polynomial.aeval t).comp (geometricDifferencePolynomial RationalFunction q) =
      scalarAlphabet ((1-t)/(1-q)) by
    have he := DFunLike.congr_fun h f
    rwa [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at he
  apply power_algHom_ext
  intro k
  rw [AlgHom.comp_apply, scalarAlphabet_powerSum, map_div₀, map_sub, map_sub,
    map_one, adams_q, adams_t, geometricDifferencePolynomial, powerEvaluationInto_powerSum,
    Polynomial.coe_aeval_eq_eval, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, div_eq_mul_inv]

/-- The hook denominator does not vanish at the independent variable q. -/
theorem diagramHookProduct_q_ne_zero (D : YoungDiagram) : diagramHookProduct q D ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => one_sub_parameter_pow_ne_zero 0 _ (Nat.succ_pos _)

/-- In a single cell, extracting the power q^i introduces the signed content. -/
theorem cell_content_factor (i j : ℕ) :
    q^i - t * q^j = q^i * (1 - q ^ ((j : ℤ) - i) * t) := by
  have hq : q ≠ 0 := parameter_ne_zero 0
  rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast, mul_sub, mul_one, ← mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ hq), mul_comm t]

/-- Hook-content formula on the exact alphabet (1−t)/(1−q), with negative
contents interpreted in the field of rational functions. -/
theorem scalarAlphabet_ratio_schur {n : ℕ} (μ : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    scalarAlphabet ((1-t)/(1-q)) (schur RationalFunction μ) =
      q ^ (∑ c ∈ D.cells, c.1) * ∏ c ∈ D.cells,
        (1 - q ^ ((c.2 : ℤ) - c.1) * t) / (1 - q ^ (diagramArm D c + diagramLeg D c + 1)) := by
  intro D
  have h := congrArg (Polynomial.eval t)
    (geometricDifferencePolynomial_schur q q_natural_powers_injective μ)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, eval_geometricDifferencePolynomial_t, cell_content_factor] at h
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at h
  rw [Finset.prod_div_distrib, ← mul_div_assoc]
  apply (eq_div_iff (diagramHookProduct_q_ne_zero D)).mpr
  exact (mul_comm _ _).trans h

/-- The rational expression for the q-hook polynomial. -/
noncomputable def tableauHookQuotient {n : ℕ} (μ : Nat.Partition n) : RationalFunction :=
  q ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) *
    geometricCompleteDenominator RationalFunction q n / diagramHookProduct q (YoungDiagram.ofPartition μ)

/-- The one-row integral Schur coordinate has exactly the signed-content
product and the q-hook quotient as factors. -/
theorem macdonaldJ_singleRow_schur {n : ℕ} (μ : Nat.Partition n) :
    hallForm RationalFunction (macdonaldJ (Nat.Partition.indiscrete n)) (schur RationalFunction μ) =
      tableauHookQuotient μ *
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (1 - q ^ ((c.2 : ℤ) - c.1) * t) := by
  rw [macdonaldJ_singleRow, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hallForm_inverseMacdonaldScale_complete, scalarAlphabet_ratio_schur, Finset.prod_div_distrib,
    tableauHookQuotient, diagramHookProduct]
  ring

/-- The constant term in the content variable gives the hook quotient. -/
theorem tableauHookQuotient_eq_principal {n : ℕ} (μ : Nat.Partition n) :
    tableauHookQuotient μ = geometricCompleteDenominator RationalFunction q n *
      (geometricDifferencePolynomial RationalFunction q (schur RationalFunction μ)).eval 0 := by
  have h := congrArg (Polynomial.eval 0)
    (geometricDifferencePolynomial_schur q q_natural_powers_injective μ)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, zero_mul, sub_zero, Finset.prod_pow_eq_pow_sum] at h
  rw [tableauHookQuotient, div_eq_iff (diagramHookProduct_q_ne_zero _), ← h]
  ring

/-- Principal evaluation in N=b+1 letters agrees with the scaled
evaluation at the reciprocal progression, by reversal of the variables. -/
theorem geometricDifferencePolynomial_reversal (b : ℕ) {n : ℕ} {f : Symmetric}
    (hf : IsHomogeneous f n) :
    (geometricDifferencePolynomial RationalFunction q f).eval (q^(b+1)) =
      (q^b)^n * MvPolynomial.aeval (fun i : Fin (b+1) => q⁻¹ ^ (i : ℕ))
        (specialize RationalFunction (b+1) f).val := by
  let ev := fun z : RationalFunction =>
    (MvPolynomial.aeval (fun i : Fin (b+1) => z ^ (i : ℕ))).comp
      ((MvPolynomial.symmetricSubalgebra (Fin (b+1)) RationalFunction).val.comp
        (specialize RationalFunction (b+1)))
  have he : ev q = (ev q⁻¹).comp (degreeScale RationalFunction (q^b)) := by
    apply power_algHom_ext
    intro k
    simp only [ev, AlgHom.comp_apply, degreeScale_eq_powerScale, powerScale_powerSum, map_smul,
      Subalgebra.val_apply, specialize_powerSum, MvPolynomial.psum, map_sum, map_pow,
      MvPolynomial.aeval_X, smul_eq_mul, Finset.mul_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro i
    rw [← mul_pow, Fin.revPerm_apply, inv_pow, ← pow_sub₀ q
      (show q ≠ 0 from parameter_ne_zero 0) (show (i.rev : ℕ) ≤ b by rw [Fin.val_rev]; omega),
      Fin.val_rev, show b - (b+1-(i.val+1)) = i.val by omega]
  rw [eval_geometricDifferencePolynomial q (fun k => one_sub_parameter_pow_ne_zero 0 k k.property)]
  change ev q f = (q^b)^n * ev q⁻¹ f
  rw [he, AlgHom.comp_apply, degreeScale_of_isHomogeneous _ _ hf, map_smul, smul_eq_mul]

end LeanSF.CoefficientField

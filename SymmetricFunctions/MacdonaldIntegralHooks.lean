module

public import SymmetricFunctions.MacdonaldDualCauchy
public import SymmetricFunctions.ModifiedHooks
public import SymmetricFunctions.OneAlphabetBaseChange
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Integral Macdonald coordinates on the diagonal and on a single column -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Both the monomial and the Schur diagonal of the monic form are one. -/
theorem macdonaldP_schur_diagonal {n : ℕ} (μ : Nat.Partition n) :
    hallForm RationalFunction (macdonaldP μ) (schur RationalFunction μ) = 1 := by
  rw [(hallForm_isSymm RationalFunction).eq]
  change hallForm RationalFunction _ (homogeneousMacdonaldP μ).val = 1
  rw [hallForm_schur_eq_schurCoeff, monomial_schur_lower_leading μ _
    (macdonaldP_dominance μ), macdonaldP_monic]

/-- The integral diagonal is the arm-leg product, in all degrees. -/
theorem macdonaldJ_schur_diagonal {n : ℕ} (μ : Nat.Partition n) :
    hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction μ) = macdonaldC μ := by
  rw [macdonaldJ, map_smul, LinearMap.smul_apply, smul_eq_mul,
    macdonaldP_schur_diagonal, mul_one]

/-- The column coefficient of a homogeneous function is its one-letter
evaluation after applying the Hall involution. -/
theorem hallForm_singleColumn_eq_oneAlphabet_omega {n : ℕ} {f : Symmetric}
    (hf : IsHomogeneous f n) :
    hallForm RationalFunction f (schur RationalFunction (Nat.Partition.indiscrete n).conjugate) =
      oneAlphabet RationalFunction (omega RationalFunction f) := by
  rw [← omega_schur, ← hallForm_omega_adjoint]
  exact hallForm_singleRow_eq_oneAlphabet n ⟨_, omega_isHomogeneous _ hf⟩

/-- One-letter evaluation after the (1−t⁻¹) alphabet is the virtual difference. -/
theorem oneAlphabet_oneMinusInvertedT :
    (oneAlphabet RationalFunction).comp oneMinusInvertedT.toAlgHom =
      oneMinusLetter RationalFunction t⁻¹ := by
  apply power_algHom_ext
  intro j
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, oneMinusInvertedT_powerSum,
      map_smul, smul_eq_mul, oneMinusLetter_powerSum,
      show oneAlphabet RationalFunction (powerSum RationalFunction j) = 1 from
        oneAlphabet_powerSumAux _ _ j.property, mul_one]

/-- The ordinary t-alphabet followed by projection on the single column
is evaluation on the single virtual difference 1−t⁻¹ with its sign and scale. -/
theorem hallForm_oneMinusT_singleColumn {n : ℕ} {f : Symmetric}
    (hf : IsHomogeneous f n) :
    hallForm RationalFunction (oneMinusParameter 1 f)
        (schur RationalFunction (Nat.Partition.indiscrete n).conjugate) =
      (-t)^n * oneMinusLetter RationalFunction t⁻¹ f := by
  have h := oneAlphabet_oneMinusInvertedT
  have he : omega RationalFunction (oneMinusParameter 1 f) =
      (-t)^n • oneMinusInvertedT f := by
    have hh := congrArg coefficientTInversion (omega_oneMinusInvertedT (coefficientTInversion f))
    rw [degreeScale_of_isHomogeneous _ _ (oneMinusParameter_isHomogeneous _
      (coefficientTInversion_isHomogeneous hf)), ← coefficientTInversion_oneMinusT,
      coefficientTInversion_omega, coefficientTInversion_involutive,
      coefficientTInversion_smul, coefficientTInversion_oneMinusT,
      coefficientTInversion_involutive, map_pow, map_neg, map_inv₀, tInversion_t, inv_inv] at hh
    exact hh
  rw [hallForm_singleColumn_eq_oneAlphabet_omega (oneMinusParameter_isHomogeneous 1 hf),
    he, map_smul, smul_eq_mul, ← h]
  rfl

/-- A nonhook Schur function has zero column contribution after substitution. -/
theorem hallForm_oneMinusT_schur_singleColumn_nonhook {n : ℕ} (μ : Nat.Partition n)
    (hn : 0 < n) (hμ : ¬ IsHookPartition μ) :
    hallForm RationalFunction (oneMinusParameter 1 (schur RationalFunction μ))
      (schur RationalFunction (Nat.Partition.indiscrete n).conjugate) = 0 := by
  rw [hallForm_oneMinusT_singleColumn (schur_isHomogeneous _ μ),
    oneMinusLetter_schur_nonhook _ _ _ hn hμ, mul_zero]

/-- A hook of leg length r contributes (1−t)(−t)^(n−1−r). -/
theorem hallForm_oneMinusT_schur_singleColumn_hook {n r : ℕ} (hr : r < n) :
    hallForm RationalFunction
      (oneMinusParameter 1 (schur RationalFunction (hookPartition n r hr)))
      (schur RationalFunction (Nat.Partition.indiscrete n).conjugate) =
      (1-t) * (-t)^(n-1-r) := by
  have ht : t ≠ 0 := parameter_ne_zero 1
  rw [hallForm_oneMinusT_singleColumn (schur_isHomogeneous _ _),
    oneMinusLetter_schur_hook _ _ _ (hookPartition_isHook n r hr) (partitionLength_hookPartition _ _ _)]
  have h1 : -t * (1 - t⁻¹) = 1 - t := by rw [neg_mul, mul_sub, mul_one, mul_inv_cancel₀ ht]; ring
  rw [show n = (n-1-r)+1+r by omega, pow_add, pow_succ,
    show n-1-r+1+r-1-r = n-1-r by omega, ← mul_assoc, mul_right_comm _ ((-t)^r), mul_assoc _ ((-t)^r),
    ← mul_pow, neg_mul_neg, mul_inv_cancel₀ ht, one_pow, mul_one, mul_assoc, h1, mul_comm]

/-- Index the hook coordinates by their leg lengths, without excluding
the initial or terminal hook. -/
theorem modifiedMacdonald_hook_sum {n : ℕ} (μ : Nat.Partition n) (hn : 0 < n)
    (w : RationalFunction) :
    ∑ r : Fin n, hallForm RationalFunction (modifiedMacdonald μ)
        (schur RationalFunction (hookPartition n r.val r.isLt)) * w ^ r.val =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells.erase (0,0), (1 + cellParameterWeight c * w) := by
  classical
  have h := congrArg (Polynomial.eval w) (modifiedMacdonald_hook_poly μ hn)
  rw [← Finset.sum_filter, Polynomial.eval_finsetSum, Polynomial.eval_prod] at h
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [← h]
  apply Finset.sum_bij (fun r _ => hookPartition n r.val r.isLt)
  · intro r _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hookPartition_isHook _ _ _⟩
  · intro r _ s _ hrs
    have he := congrArg partitionLength hrs
    rw [partitionLength_hookPartition, partitionLength_hookPartition] at he
    exact Fin.ext (Nat.succ.inj he)
  · intro lam hlam
    have hhook := (Finset.mem_filter.mp hlam).2
    have hr : partitionLength lam - 1 < n := by
      have := partitionLength_le_degree lam
      omega
    exact ⟨⟨_,hr⟩, Finset.mem_univ _, (hhook.eq_hookPartition hr (by have := hhook.1; omega)).symm⟩
  · intro r _
    rw [partitionLength_hookPartition, Nat.add_sub_cancel]

/-- The hook generating function in ordinary Kostka normalization.
Only the t variable of the modified coordinates is inverted. -/
theorem ordinary_hook_sum {n : ℕ} (μ : Nat.Partition n) (hn : 0 < n) (w : RationalFunction) :
    ∑ r : Fin n, (t ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) *
        tInversion (hallForm RationalFunction (modifiedMacdonald μ)
          (schur RationalFunction (hookPartition n r.val r.isLt)))) * w ^ r.val =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells.erase (0,0), (t^c.1 + q^c.2 * w) := by
  let D := YoungDiagram.ofPartition μ
  have h0 : (0,0) ∈ D.cells := (diagramOrigin_mem_iff D).mpr
    (by rw [show D.card = n from YoungDiagram.card_ofPartition μ]; exact hn)
  have hsum : (∑ c ∈ D.cells, c.1) = ∑ c ∈ D.cells.erase (0,0), c.1 := by
    rw [← Finset.sum_erase_add _ Prod.fst h0, Nat.add_zero]
  have h := congrArg tInversion (modifiedMacdonald_hook_sum μ hn (tInversion w))
  simp only [map_sum, map_mul, map_pow, tInversion_involutive, map_prod, map_add,
    map_one, cellParameterWeight, tInversion_q, tInversion_t] at h
  simp only [mul_assoc]
  rw [← Finset.mul_sum, h, hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro c _
  have ht : t ≠ 0 := parameter_ne_zero 1
  rw [mul_add, mul_one, ← mul_assoc, mul_left_comm _ (q ^ _), inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]

/-- The integral-form coefficient on the single column, as a product
over every cell, including the corner. -/
theorem macdonaldJ_singleColumn {n : ℕ} (μ : Nat.Partition n) :
    hallForm RationalFunction (macdonaldJ μ)
      (schur RationalFunction (Nat.Partition.indiscrete n).conjugate) =
    ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (q^c.2 - t^(c.1+1)) := by
  have hdiff : (oneAlphabet RationalFunction).comp (oneMinusParameter 1).toAlgHom =
      oneMinusLetter RationalFunction t := by
    apply power_algHom_ext
    intro j
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, oneMinusParameter_powerSum,
        map_smul, smul_eq_mul, oneMinusLetter_powerSum,
        show oneAlphabet RationalFunction (powerSum RationalFunction j) = 1 from
          oneAlphabet_powerSumAux _ _ j.property, mul_one]
    rfl
  have hdiff' := oneAlphabet_oneMinusInvertedT
  have hh : oneMinusLetter RationalFunction t⁻¹ (coefficientTInversion (modifiedMacdonald μ)) =
      tInversion (oneMinusLetter RationalFunction t (modifiedMacdonald μ)) := by
    rw [← hdiff, ← hdiff', AlgHom.comp_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, ← coefficientTInversion_oneMinusT,
      coefficientTInversion_apply, ← oneAlphabet_mapCoefficients]
    rfl
  have hN : (-t)^n = ∏ _c ∈ (YoungDiagram.ofPartition μ).cells, -t := by
    rw [Finset.prod_const, show (YoungDiagram.ofPartition μ).cells.card = n from
      YoungDiagram.card_ofPartition μ]
  rw [macdonaldJ_eq_modified, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hallForm_oneMinusT_singleColumn (coefficientTInversion_isHomogeneous
      (modifiedMacdonald_isHomogeneous μ)), hh, oneMinusLetter_modifiedMacdonald, map_prod,
    hN, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro c _
  have ht : t ≠ 0 := parameter_ne_zero 1
  rw [cellParameterWeight, map_sub, map_one, map_mul, map_mul, map_pow, map_pow,
    tInversion_t, tInversion_q, neg_mul, mul_sub, mul_one, ← mul_assoc t t⁻¹,
    mul_inv_cancel₀ ht, one_mul, neg_sub, mul_sub, mul_left_comm _ (q ^ _), inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one, pow_succ]

/-- Isolating the corner gives the product from the hook generating
function at w = −t⁻¹. -/
theorem macdonaldJ_singleColumn_eq_hook_product {n : ℕ} (μ : Nat.Partition n) (hn : 0 < n) :
    hallForm RationalFunction (macdonaldJ μ)
      (schur RationalFunction (Nat.Partition.indiscrete n).conjugate) =
    (1-t) * (-t)^(n-1) * ∏ c ∈ (YoungDiagram.ofPartition μ).cells.erase (0,0),
      (t^c.1 - q^c.2 * t⁻¹) := by
  let D := YoungDiagram.ofPartition μ
  have h0 : (0,0) ∈ D.cells := (diagramOrigin_mem_iff D).mpr
    (by rw [show D.card = n from YoungDiagram.card_ofPartition μ]; exact hn)
  have hN : (-t)^(n-1) = ∏ _c ∈ D.cells.erase (0,0), -t := by
    rw [Finset.prod_const, Finset.card_erase_of_mem h0,
      show D.cells.card = n from YoungDiagram.card_ofPartition μ]
  rw [macdonaldJ_singleColumn, ← Finset.mul_prod_erase _ _ h0, pow_zero, zero_add, pow_one,
    mul_assoc (1-t), hN, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro c _
  have ht : t ≠ 0 := parameter_ne_zero 1
  rw [neg_mul, mul_sub, mul_left_comm t (q ^ _), mul_inv_cancel₀ ht, mul_one,
    neg_sub, pow_succ']

/-- Within row i the factors have q exponents 0,…,μᵢ−1. -/
theorem macdonaldJ_singleColumn_rows {n : ℕ} (μ : Nat.Partition n) :
    hallForm RationalFunction (macdonaldJ μ)
      (schur RationalFunction (Nat.Partition.indiscrete n).conjugate) =
    ∏ i ∈ Finset.range (partitionLength μ),
      ∏ j ∈ Finset.range (partitionPaddedRow μ i), (q^j - t^(i+1)) := by
  rw [macdonaldJ_singleColumn, prod_diagram_rows _ (partitionLength μ) le_rfl]
  rfl

end LeanSF.CoefficientField

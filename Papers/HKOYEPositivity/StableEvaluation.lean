module

public import Papers.HKOYEPositivity.GarsiaTesler
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Degree and uniqueness in the stable Schur evaluation theorem

Translation by one preserves the degree filtration by the expansion into
complete-function adjoints. Conjugating this shift by alphabet negation
treats its inverse. Uniqueness uses all diagrams beyond the first-row bound.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

namespace StableEvaluation

/-- The additive closure of the homogeneous pieces up to degree `r`. -/
def Within (r : ℕ) (f : Symmetric) : Prop :=
  ∀ P : Symmetric → Prop, P 0 → (∀ a b, P a → P b → P (a+b)) →
    (∀ (d : ℕ) (g : Symmetric), d ≤ r → IsHomogeneous g d → P g) → P f

variable {r : ℕ} {f : Symmetric}

/-- Every homogeneous piece in range belongs to the filtration. -/
theorem within {d : ℕ} (hd : d ≤ r) (hf : IsHomogeneous f d) : Within r f :=
  fun _ _ _ h => h _ _ hd hf

/-- Finite summation preserves the filtration. -/
theorem within_sum {ι : Type*} (s : Finset ι) (a : ι → Symmetric)
    (h : ∀ i, Within r (a i)) : Within r (∑ i ∈ s, a i) := by
  classical
  intro P h0 ha hg
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact h0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ha _ _ (h i P h0 ha hg) ih

/-- The filtration controls the usual weighted degree of symmetric functions. -/
theorem Within.bound (hf : Within r f) : degree f ≤ r := by
  apply hf (fun x => degree x ≤ r)
  · exact degree_le_of_isHomogeneous (MvPolynomial.isWeightedHomogeneous_zero _ Nat.succ r)
  · intro a b ha hb
    apply Finset.sup_le
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact (MvPolynomial.le_weightedTotalDegree Nat.succ h).trans ha
    · exact (MvPolynomial.le_weightedTotalDegree Nat.succ h).trans hb
  · exact fun _ _ hd hg => (degree_le_of_isHomogeneous hg).trans hd

/-- It suffices to control a linear operation on the homogeneous pieces. -/
theorem Within.apply (hf : Within r f) (L : Symmetric →ₗ[RationalFunction] Symmetric)
    (h : ∀ (d : ℕ) (g : Symmetric), d ≤ r → IsHomogeneous g d → Within r (L g)) :
    Within r (L f) := by
  intro P h0 ha hg
  apply hf (fun x => P (L x))
  · rwa [map_zero]
  · intro a b u v
    rw [map_add]
    exact ha _ _ u v
  · exact fun d g hd hs => h d g hd hs P h0 ha hg

/-- Negating an alphabet does not increase degree. -/
theorem Within.negate (hf : Within r f) :
    Within r (negativeAlphabet RationalFunction f) := by
  apply hf.apply (negativeAlphabet RationalFunction).toLinearMap
  intro d g hd hg
  change Within r (negativeAlphabet RationalFunction g)
  rw [negativeAlphabet_of_isHomogeneous _ hg]
  exact within hd ((homogeneousSubmodule RationalFunction d).smul_mem _
    (omega_isHomogeneous RationalFunction hg))

/-- Translating by one is a finite sum of operators lowering degree. -/
theorem Within.shift (hf : Within r f) :
    Within r (oneLetterShift RationalFunction f) := by
  apply hf.apply (oneLetterShift RationalFunction).toAlgHom.toLinearMap
  intro d g hd hg
  change Within r (oneLetterShift RationalFunction g)
  rw [oneLetterShift_eq_sum _ g (Nat.lt_succ_self _)]
  apply within_sum
  exact fun i => within ((Nat.sub_le d i).trans hd)
    (perp_isHomogeneous _ (complete_isHomogeneous _ i) hg)

/-- The inverse shift is the conjugate of the forward shift under negation. -/
theorem Within.unshift (hf : Within r f) :
    Within r ((oneLetterShift RationalFunction).symm f) := by
  have he : (oneLetterShift RationalFunction).symm.toAlgHom =
      (negativeAlphabet RationalFunction).comp
        ((oneLetterShift RationalFunction).toAlgHom.comp (negativeAlphabet RationalFunction)) := by
    apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, oneLetterShift_symm_powerSum,
      negativeAlphabet_powerSum, neg_smul, one_smul, map_neg, oneLetterShift_powerSum,
      map_add, map_one]
    abel
  exact (DFunLike.congr_fun he f).symm ▸ hf.negate.shift.negate

/-- Translation and the diagonal operators in Macdonald reciprocity preserve
the degree filtration. -/
theorem Within.transform (hf : Within r f) :
    Within r (macdonaldEvaluationTransform f) := by
  have h₁ : Within r (divideM (negativeAlphabet RationalFunction f)) :=
    hf.negate.apply divideM.toAlgHom.toLinearMap (fun _ _ hd hg =>
      within hd (divideM_isHomogeneous hg))
  have h₂ : Within r (nabla.symm ((oneLetterShift RationalFunction).symm
      (divideM (negativeAlphabet RationalFunction f)))) :=
    h₁.unshift.apply nabla.symm.toLinearMap (fun _ _ hd hg =>
      within hd (nabla_symm_isHomogeneous hg))
  have h₃ := h₂.apply (omega RationalFunction).toAlgHom.toLinearMap
    (fun _ _ hd hg => within hd (omega_isHomogeneous RationalFunction hg))
  exact (h₃.shift.apply multiplyM.toAlgHom.toLinearMap
    (fun _ _ hd hg => within hd (multiplyM_isHomogeneous hg))).negate

/-- The Jacobi–Trudi terms for a tail of size r have degrees r minus a column offset. -/
theorem tail (δ : Nat.Partition r) : Within r (schurTail RationalFunction δ) := by
  unfold schurTail
  apply within_sum
  intro σ
  exact within (Nat.sub_le r (σ 0 : ℕ))
    ((homogeneousSubmodule RationalFunction _).smul_mem _
      (schurTailTerm_isHomogeneous RationalFunction δ σ))

end StableEvaluation

/-- The stable interpolant has degree bounded by the size of the Schur tail. -/
theorem stableSchurInterpolant_degree {r : ℕ} (δ : Nat.Partition r) :
    degree (stableSchurInterpolant δ) ≤ r :=
  (StableEvaluation.tail δ).transform.bound

/-- All sufficiently large diagram alphabets separate arbitrary symmetric functions. -/
theorem stable_diagram_ext {K L : Symmetric} (b : ℕ)
    (h : ∀ (n : ℕ), b ≤ n → ∀ μ : Nat.Partition n,
      scalarAlphabet (partitionB μ) K = scalarAlphabet (partitionB μ) L) : K = L := by
  apply sub_eq_zero.mp
  apply diagramEvaluation_dense q t q_natural_powers_injective (parameter_ne_zero 1) b
  intro D hD
  rw [diagramEvaluation_eq_diagramAlphabet, map_sub, sub_eq_zero]
  have e := h D.card hD (D.toPartition rfl)
  unfold partitionB at e
  rw [YoungDiagram.ofPartition_toPartition] at e
  exact e

/-- The Garsia–Tesler interpolant with its degree bound, Laurent integrality,
and uniqueness on all admissible diagrams. -/
theorem garsiaTesler_unique_bounded {r : ℕ} (δ : Nat.Partition r) :
    ∃! K : Symmetric, degree K ≤ r ∧ HasIntegralLaurentCoefficients K ∧
      ∀ (n : ℕ) (hn : r + partitionPaddedRow δ 0 ≤ n) (μ : Nat.Partition n),
        hallForm RationalFunction (modifiedMacdonald μ)
          (schur RationalFunction (stablePartition δ hn)) =
          scalarAlphabet (partitionB μ) K := by
  refine ⟨stableSchurInterpolant δ, ⟨stableSchurInterpolant_degree δ,
    stableSchurInterpolant_integral δ, fun _ hn μ => stableSchurInterpolant_apply δ hn μ⟩, ?_⟩
  intro K h
  apply stable_diagram_ext (r + partitionPaddedRow δ 0)
  intro n hn μ
  exact (h.2.2 n hn μ).symm.trans (stableSchurInterpolant_apply δ hn μ)

end LeanSF.HKOYEPositivity

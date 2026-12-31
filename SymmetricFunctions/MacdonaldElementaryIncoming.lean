module

public import SymmetricFunctions.D0Operator
public import SymmetricFunctions.OneAlphabetFunctions
public import SymmetricFunctions.ModifiedMacdonaldStar
public import SymmetricFunctions.ModifiedMacdonaldPieriSupport
import Mathlib.Tactic

/-! Positive-degree D0 evaluation and nonzero actual e1 incoming coordinates. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction
open scoped Classical

/-- At one letter, the actual elementary expansion of D0 on a positive
homogeneous component retains only its zeroth and first adjoint modes. -/
theorem oneAlphabet_D0_of_positive_degree
    (n : ℕ) {f : Symmetric} (hf : IsHomogeneous f (n + 1)) :
    oneAlphabet RationalFunction (D0 f) =
      oneAlphabet RationalFunction f -
        oneAlphabet RationalFunction (starPerp (elementary RationalFunction 1) f) := by
  rw [D0_eq_D0Truncated hf]
  have hcut : oneAlphabet RationalFunction (D0Truncated (n+1) f) =
      oneAlphabet RationalFunction (D0Truncated 1 f) := by
    rw [D0Truncated_apply, D0Truncated_apply, map_sum, map_sum]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro r _ hr
    have hr : 1 < r := by simp only [Finset.mem_range] at hr; omega
    simp only [map_smul, smul_eq_mul, D0Term_apply, map_mul,
      oneAlphabet_elementary_eq_zero RationalFunction r hr, mul_zero, zero_mul]
  rw [hcut, D0Truncated_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    one_smul, pow_one]
  rw [D0Term_zero, LinearMap.id_apply]
  simp only [map_add, map_smul, smul_eq_mul, D0Term_apply, map_mul,
    oneAlphabet_elementary_one, one_mul]
  ring

/-- The actual star-adjoint first elementary mode has its nonzero
one-letter evaluation determined by the actual D0 eigenvalue. -/
theorem oneAlphabet_starPerp_elementary_one_modifiedMacdonald
    (n : ℕ) (ν : Nat.Partition (n + 1)) :
    oneAlphabet RationalFunction
      (starPerp (elementary RationalFunction 1) (modifiedMacdonald ν)) =
        M * partitionB ν := by
  have h := oneAlphabet_D0_of_positive_degree n (modifiedMacdonald_isHomogeneous ν)
  rw [modifiedMacdonald_eigenvalue, map_smul, oneAlphabet_modifiedMacdonald,
    smul_eq_mul, mul_one] at h
  change 1 - M * partitionB ν = 1 - _ at h
  linear_combination h

/-- A nonempty actual partition has a nonzero diagram B scalar because
the independent-parameter diagram encoding distinguishes it from empty. -/
theorem partitionB_ne_zero_of_positive_degree (n : ℕ) (ν : Nat.Partition (n+1)) :
    partitionB ν ≠ 0 := by
  intro h
  have hd : YoungDiagram.ofPartition ν = ⊥ :=
    diagramB_injective (h.trans diagramB_bot.symm)
  have hc := congrArg YoungDiagram.card hd
  simp only [YoungDiagram.card_ofPartition] at hc
  change n+1 = 0 at hc
  omega

/-- Pairing with an actual Macdonald basis vector reads its genuine
coordinate, multiplied by the existing nonzero star norm. -/
theorem modifiedMacdonaldBasis_starPairing_coordinate (n : ℕ)
    (μ : Nat.Partition n) (g : homogeneousSubmodule RationalFunction n) :
    starPairing n (modifiedMacdonaldBasis n μ) g =
      (modifiedMacdonaldBasis n).repr g μ * modifiedMacdonaldStarNorm n μ := by
  classical
  calc
    _ = starPairing n (modifiedMacdonaldBasis n μ)
        (∑ ν, (modifiedMacdonaldBasis n).repr g ν • modifiedMacdonaldBasis n ν) := by
      rw [(modifiedMacdonaldBasis n).sum_repr]
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul, modifiedMacdonaldBasis_starPairing]
      simp

/-- Every nonempty actual modified Macdonald vector has a nonzero incoming
coordinate from multiplication by the actual first elementary function.
No Pieri formula or prescribed predecessor is assumed. -/
theorem exists_modifiedMacdonald_elementary_one_incoming
    (n : ℕ) (ν : Nat.Partition (n+1)) :
    ∃ μ : Nat.Partition n,
      (modifiedMacdonaldBasis (n+1)).repr
        (homogeneousElementaryOneMultiply n (modifiedMacdonaldBasis n μ)) ν ≠ 0 := by
  classical
  let g : homogeneousSubmodule RationalFunction n :=
    ⟨starPerp (elementary RationalFunction 1) (modifiedMacdonald ν), by
      change IsHomogeneous _ n
      simpa only [Nat.add_sub_cancel] using
        starPerp_isHomogeneous (elementary_isHomogeneous RationalFunction 1)
          (modifiedMacdonald_isHomogeneous ν)⟩
  have hg : g ≠ 0 := by
    intro hz
    have hv : g.val = 0 := congrArg Subtype.val hz
    have he := oneAlphabet_starPerp_elementary_one_modifiedMacdonald n ν
    change oneAlphabet RationalFunction g.val = _ at he
    rw [hv, map_zero] at he
    exact mul_ne_zero M_ne_zero (partitionB_ne_zero_of_positive_degree n ν) he.symm
  obtain ⟨μ,hμ⟩ : ∃ μ, (modifiedMacdonaldBasis n).repr g μ ≠ 0 := by
    by_contra! h
    apply hg
    apply (modifiedMacdonaldBasis n).repr.injective
    ext μ
    simp only [map_zero, Finsupp.zero_apply, h]
  refine ⟨μ, ?_⟩
  have hp : starPairing n (modifiedMacdonaldBasis n μ) g ≠ 0 := by
    rw [modifiedMacdonaldBasis_starPairing_coordinate]
    exact mul_ne_zero hμ (modifiedMacdonaldStarNorm_ne_zero n μ)
  intro hi
  apply hp
  rw [← starForm_homogeneous]
  change starForm (modifiedMacdonald μ) g.val = 0
  rw [← starPerp_adjoint]
  change starForm (homogeneousElementaryOneMultiply n
    (modifiedMacdonaldBasis n μ)).val (modifiedMacdonaldBasis (n+1) ν).val = 0
  rw [starForm_homogeneous, (starPairing_isSymm (n+1)).eq]
  rw [modifiedMacdonaldBasis_starPairing_coordinate, hi, zero_mul]

end LeanSF.CoefficientField

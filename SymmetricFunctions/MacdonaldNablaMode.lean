module

public import SymmetricFunctions.ModifiedOneMinus
public import SymmetricFunctions.DyckThetaModes
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # The first two neighboring vertex modes and the nabla operator -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Global adjunction of the two neighboring modes, with no homogeneity hypothesis. -/
theorem macdonaldD_neg_one_adjoint_global (f g : Symmetric) :
    starForm (macdonaldD (-1) f) g = -starForm f (macdonaldD 1 g) := by
  have h : LinearMap.comp starForm (macdonaldD (-1)) = -starForm.compl₂ (macdonaldD 1) := by
    apply modifiedMacdonaldGlobalBasis.ext
    rintro ⟨m, μ⟩
    apply modifiedMacdonaldGlobalBasis.ext
    rintro ⟨n, ν⟩
    rw [modifiedMacdonaldGlobalBasis_apply, modifiedMacdonaldGlobalBasis_apply]
    change starForm (macdonaldD (-1) (modifiedMacdonald μ)) (modifiedMacdonald ν) =
      -starForm (modifiedMacdonald μ) (macdonaldD 1 (modifiedMacdonald ν))
    have hf := modifiedMacdonald_isHomogeneous μ
    have hg := modifiedMacdonald_isHomogeneous ν
    by_cases hmn : m = n+1
    · subst m
      exact macdonaldD_neg_one_adjoint hf hg
    have hr := starForm_homogeneous_orthogonal (show m ≠ ((n : ℤ) + 1).toNat by omega)
      ⟨_, hf⟩ ⟨_, macdonaldD_isHomogeneous 1 hg⟩
    rw [show starForm (modifiedMacdonald μ) (macdonaldD 1 (modifiedMacdonald ν)) = 0 from hr,
      neg_zero]
    by_cases hm : m = 0
    · rw [macdonaldD_eq_zero_of_degree_lt _ hf (by omega), map_zero, LinearMap.zero_apply]
    exact starForm_homogeneous_orthogonal (show ((m : ℤ) + -1).toNat ≠ n by omega)
      ⟨_, macdonaldD_isHomogeneous (-1) hf⟩ ⟨_, hg⟩
  exact DFunLike.congr_fun (DFunLike.congr_fun h f) g

/-- Nabla carries the negative-index neighbor to the star adjoint of multiplication by e₁. -/
theorem nabla_macdonaldD_neg_one (f : Symmetric) :
    nabla (macdonaldD (-1) f) = starPerp (elementary RationalFunction 1) (nabla f) := by
  apply sub_eq_zero.mp
  apply starForm_nondegenerate.2
  intro g
  rw [map_sub, ← starPerp_adjoint, ← nabla_star_adjoint, ← nabla_star_adjoint,
    nabla_elementary_one_intertwining, map_neg, LinearMap.neg_apply,
    starForm_isSymm.eq (nabla g), macdonaldD_neg_one_adjoint_global,
    starForm_isSymm.eq f, sub_self]

end LeanSF.CoefficientField

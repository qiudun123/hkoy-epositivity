module

public import SymmetricFunctions.Core.MacdonaldEvaluation
public import Papers.QtKostka.ElementaryExpansion
public import Papers.QtKostka.KostkaSchur
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # From elementary coordinates to the ordinary Schur coordinates

Use the actual cardinalities of semistandard tableaux. The elementary
transition uses the transpose of the Schur shape, while the complete
transition has the original shape. This distinguishes both ordinary
Kostka conditions in the supplementary discussion from an earlier draft.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction QtKostka

variable {n : ℕ}

/-- The ordinary Kostka number of shape μ and partition content λ. -/
noncomputable def kostkaNumber (μ lam : Nat.Partition n) : ℕ :=
  kostkaCount μ (partitionRow lam)

/-- The elementary transition matrix consists of ordinary Kostka numbers
with the first label conjugated. -/
theorem elementary_transition (R : Type*) [CommRing R] (lam : Nat.Partition n) :
    elementaryProduct R lam = ∑ ν : Nat.Partition n,
      (kostkaNumber ν.conjugate lam : R) • schur R ν := by
  rw [elementaryProduct, ← partitionRow_multiset lam, Multiset.map_coe, Multiset.prod_coe,
    ← List.ofFn_comp', List.prod_ofFn]
  exact elementary_prod_schur R (show IsWeakComposition n (partitionRow lam)
    from partitionRow_sum lam)

/-- The complete transition matrix consists of ordinary Kostka numbers. -/
theorem complete_transition (R : Type*) [CommRing R] [Algebra ℚ R] (lam : Nat.Partition n) :
    completeProduct R lam = ∑ ν : Nat.Partition n,
      (kostkaNumber ν lam : R) • schur R ν := by
  rw [completeProduct_eq_prod_rows]
  exact complete_prod_schur R (show IsWeakComposition n (partitionRow lam)
    from partitionRow_sum lam)

/-- The ordinary Hall pairing of a Schur vector with an elementary product. -/
theorem hall_elementary_schur (R : Type*) [CommRing R] [Algebra ℚ R]
    (lam ν : Nat.Partition n) :
    hallForm R (elementaryProduct R lam) (schur R ν) = kostkaNumber ν.conjugate lam := by
  rw [(hallForm_isSymm R).eq, elementary_transition, map_sum]
  simp [map_smul, hallForm_schur_schur]

/-- The ordinary Hall pairing of a Schur vector with a complete product. -/
theorem hall_complete_schur (R : Type*) [CommRing R] [Algebra ℚ R]
    (lam ν : Nat.Partition n) :
    hallForm R (completeProduct R lam) (schur R ν) = kostkaNumber ν lam := by
  rw [(hallForm_isSymm R).eq, complete_transition, map_sum]
  simp [map_smul, hallForm_schur_schur]

/-- Convert the elementary coefficients of any homogeneous vector by the
transpose Kostka matrix. -/
theorem schur_eq_kostka_sum (R : Type*) [CommRing R] [Algebra ℚ R]
    (f : homogeneousSubmodule R n) (ν : Nat.Partition n) :
    hallForm R f.val (schur R ν) =
      ∑ lam : Nat.Partition n, (kostkaNumber ν.conjugate lam : R) *
        (elementaryBasis R n).repr f lam := by
  have h := congrArg (fun g : homogeneousSubmodule R n =>
    hallForm R g.val (schur R ν)) ((elementaryBasis R n).sum_repr f)
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, elementaryBasis_eq_product,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hall_elementary_schur] at h
  exact h.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- The elementary-to-Schur transition of Section 1 applied to the integral form. -/
theorem integral_schur_kostka (μ ν : Nat.Partition n) :
    hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) =
      ∑ lam : Nat.Partition n, (kostkaNumber ν.conjugate lam : RationalFunction) *
        (elementaryBasis RationalFunction n).repr
          ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ lam :=
  schur_eq_kostka_sum RationalFunction ⟨_,macdonaldJ_isHomogeneous μ⟩ ν

end LeanSF.HKOYEPositivity

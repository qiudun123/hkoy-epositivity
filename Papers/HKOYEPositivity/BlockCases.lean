module

public import Papers.HKOYEPositivity.RowContent
public import Papers.HKOYEPositivity.PrincipalMajor
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Supplementary shape families from an earlier draft

The single-row case uses the genuine major index generating function.
The conclusions apply in arbitrary degree, and can be iterated under
simultaneous addition of columns. Outside the dominance order the
coordinate is zero, represented by the empty expansion.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- The single-row block construction, including the empty shape. -/
theorem BlockCase.row {n : ℕ} (ν : Nat.Partition n) :
    BlockCase (Nat.Partition.indiscrete n) ν :=
  row_of_tableau ν (tableauHookQuotient_polynomial ν)

/-- The actual zero coefficients outside the lower Schur flag. -/
theorem schur_zero_outside {n : ℕ} (μ ν : Nat.Partition n) (h : ¬ partitionDominanceLE ν μ) :
    hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) = 0 := by
  rw [macdonaldJ, map_smul, LinearMap.smul_apply, smul_eq_mul,
    (hallForm_isSymm RationalFunction).eq]
  change macdonaldC μ *
    hallForm RationalFunction _ (homogeneousMacdonaldP μ).val = 0
  rw [hallForm_schur_eq_schurCoeff]
  apply mul_eq_zero_of_right
  by_contra he
  exact h ((monomial_schur_lower_iff μ _).mp (macdonaldP_dominance μ) ν he)

/-- All zero coordinates admit the empty block sum in their prescribed degree. -/
theorem BlockCase.of_zero {n : ℕ} {μ ν : Nat.Partition n}
    (h : hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) = 0) :
    BlockCase μ ν :=
  ⟨0, (map_zero _).trans h.symm, by rw [map_zero]; exact zero_hasBlockExpansion _⟩

/-- The block conjecture holds whenever the Schur shape is outside the
dominance support of the Macdonald shape. -/
theorem BlockCase.outside {n : ℕ} (μ ν : Nat.Partition n) (h : ¬ partitionDominanceLE ν μ) :
    BlockCase μ ν := of_zero (schur_zero_outside μ ν h)

/-- Haglund positivity for the diagonal pair. -/
theorem HaglundCase.diagonal {n : ℕ} (μ : Nat.Partition n) (k : ℕ) (hk : 1 ≤ k) :
    HaglundCase μ μ k := (BlockCase.diagonal μ).haglund k hk

/-- Haglund positivity when the Schur label is a column. -/
theorem HaglundCase.column {n : ℕ} (μ : Nat.Partition n) (k : ℕ) (hk : 1 ≤ k) :
    HaglundCase μ (Nat.Partition.indiscrete n).conjugate k :=
  (BlockCase.column μ).haglund k hk

/-- Haglund positivity when the Macdonald label is a row. -/
theorem HaglundCase.row {n : ℕ} (ν : Nat.Partition n) (k : ℕ) (hk : 1 ≤ k) :
    HaglundCase (Nat.Partition.indiscrete n) ν k := (BlockCase.row ν).haglund k hk

/-- The consequence of the simultaneous full-column rule at any positive power. -/
theorem HaglundCase.column_extension {n : ℕ} {μ ν : Nat.Partition n} (h : BlockCase μ ν)
    (N : ℕ) (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N)
    (k : ℕ) (hk : 1 ≤ k) :
    HaglundCase (partitionColumnShift N μ hμ) (partitionColumnShift N ν hν) k :=
  (h.addColumn N hμ hν).haglund k hk

end LeanSF.HKOYEPositivity

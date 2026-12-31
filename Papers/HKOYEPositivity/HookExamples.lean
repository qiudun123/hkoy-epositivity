module

public import Papers.HKOYEPositivity.SortedExamples
public import SymmetricFunctions.Core.MacdonaldEvaluation

/-! # Supplementary calculations of the two modified Macdonald functions of degree two

Use the hook evaluation to compute their actual Schur coordinates.
Specialize the polynomial lifts of the coordinates on the diagonal so
that no map out of the rational function field is required.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.PathExamples

open CoefficientField SymmetricFunction Finset

theorem degree_two_univ : (univ : Finset (Nat.Partition 2)) = {part2,part11} := by
  ext ν
  simp only [mem_univ, true_iff, mem_insert, mem_singleton]
  have h := partitionRows_mem ν
  rw [show partitionLists 2 = [[1,1],[2]] by decide +kernel] at h
  have hp := partitionRows_multiset ν
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> rw [h] at hp
  · exact Or.inr (Nat.Partition.ext hp.symm)
  · exact Or.inl (Nat.Partition.ext hp.symm)

theorem degree_two_hooks :
    hookPartition 2 0 (by decide) = part2 ∧ hookPartition 2 1 (by decide) = part11 := by
  constructor <;> apply Nat.Partition.ext <;> rfl

theorem degree_two_B : partitionB part2 = 1 + q ∧ partitionB part11 = 1 + t := by
  simp [partitionB, diagramB_eq_sum, small_diagrams.1, columnTwo_diagram,
    two_cells.1, columnTwo_cells.1, cellParameterWeight]

theorem degree_two_coordinates (μ : Nat.Partition 2) :
    hallForm RationalFunction (modifiedMacdonald μ) (schur RationalFunction part2) = 1 ∧
    hallForm RationalFunction (modifiedMacdonald μ) (schur RationalFunction part11) =
      partitionB μ - 1 := by
  rw [← degree_two_hooks.1, ← degree_two_hooks.2,
    modifiedMacdonald_hook_coefficient, modifiedMacdonald_first_hook_coefficient]
  simp

theorem modified_two_expansion (μ : Nat.Partition 2) :
    modifiedMacdonald μ =
      schur RationalFunction part2 + (partitionB μ - 1) • schur RationalFunction part11 := by
  have hs := congrArg (fun p : homogeneousSubmodule RationalFunction 2 => p.val)
    ((schurBasis RationalFunction 2).sum_repr (modifiedMacdonaldBasis 2 μ))
  rw [Submodule.coe_sum] at hs
  have he : modifiedMacdonald μ = ∑ ν : Nat.Partition 2,
      hallForm RationalFunction (modifiedMacdonald μ) (schur RationalFunction ν) •
        schur RationalFunction ν := by
    refine hs.symm.trans (Finset.sum_congr rfl ?_)
    intro i _
    rw [Submodule.coe_smul_of_tower, ← hallForm_schur_eq_schurCoeff,
      (hallForm_isSymm RationalFunction).eq, schurBasis_apply]
    rfl
  have hn : part2 ∉ ({part11} : Finset (Nat.Partition 2)) := by decide +kernel
  rw [he, degree_two_univ, sum_insert hn, sum_singleton, (degree_two_coordinates μ).1,
    (degree_two_coordinates μ).2, one_smul]

theorem modified_two :
    modifiedMacdonald part2 = schur RationalFunction part2 + q • schur RationalFunction part11 ∧
    modifiedMacdonald part11 = schur RationalFunction part2 + t • schur RationalFunction part11 := by
  simp only [modified_two_expansion, degree_two_B.1, degree_two_B.2, add_sub_cancel_left,
    and_self]

/-- Polynomial Schur coordinates, used before taking the diagonal. -/
noncomputable def degreeTwoLift (μ ν : Nat.Partition 2) : ParameterPolynomial :=
  if ν = part2 then 1 else if μ = part2 then MvPolynomial.X 0 else MvPolynomial.X 1

theorem degree_two_lift (μ ν : Nat.Partition 2) :
    algebraMap ParameterPolynomial RationalFunction (degreeTwoLift μ ν) =
      hallForm RationalFunction (modifiedMacdonald μ) (schur RationalFunction ν) := by
  have cases' (ρ : Nat.Partition 2) : ρ = part2 ∨ ρ = part11 := by
    simpa only [degree_two_univ, mem_insert, mem_singleton] using (mem_univ ρ)
  have hn : part11 ≠ part2 := by decide +kernel
  rcases cases' ν with rfl | rfl
  · rw [degreeTwoLift, ite_eq_left rfl, map_one, (degree_two_coordinates μ).1]
  · rw [(degree_two_coordinates μ).2, degreeTwoLift, ite_eq_right hn]
    rcases cases' μ with rfl | rfl
    · rw [degree_two_B.1, add_sub_cancel_left, ite_eq_left rfl]
      rfl
    · rw [degree_two_B.2, add_sub_cancel_left, ite_eq_right hn]
      rfl

/-- All Schur coordinates agree at t=q. -/
theorem modified_two_diagonal {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
    (ν : Nat.Partition 2) :
    MvPolynomial.aeval (fun _ : Fin 2 => x) (degreeTwoLift part2 ν) =
      MvPolynomial.aeval (fun _ : Fin 2 => x) (degreeTwoLift part11 ν) := by
  have hn : part11 ≠ part2 := by decide +kernel
  by_cases h : ν = part2 <;> simp [degreeTwoLift, h, hn]

end LeanSF.HKOYEPositivity.PathExamples

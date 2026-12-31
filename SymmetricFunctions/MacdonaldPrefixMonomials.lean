module

public import SymmetricFunctions.MacdonaldPrefixTensor
public import SymmetricFunctions.MacdonaldPrefixUnique

/-! # Coefficients in separated alphabets -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K : Type*} [Field K] {N r s m n p : ℕ}

/-- Restrict an exponent to the first block. -/
noncomputable def fst (d : Fin (r+s) →₀ ℕ) : Fin r →₀ ℕ :=
  alphabetExponent (fun i => d (Fin.castAdd s i))

/-- Restrict an exponent to the second block. -/
noncomputable def snd (d : Fin (r+s) →₀ ℕ) : Fin s →₀ ℕ :=
  alphabetExponent (fun i => d (Fin.natAdd r i))

/-- Splitting an exponent is inverse to the sum of the two reindexed exponents. -/
theorem join_eq_iff (a : Fin r →₀ ℕ) (b : Fin s →₀ ℕ) (d : Fin (r+s) →₀ ℕ) :
    a.mapDomain (Fin.castAdd s) + b.mapDomain (Fin.natAdd r) = d ↔
      a = fst d ∧ b = snd d := by
  let x := a.mapDomain (Fin.castAdd s) + b.mapDomain (Fin.natAdd r)
  have hl (i : Fin r) : x (Fin.castAdd s i) = a i := by
    dsimp only [x]
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective r s),
      Finsupp.mapDomain_of_notMem_range, add_zero]
    rintro ⟨j,h⟩
    exact blocks_disjoint i j h.symm
  have hr (j : Fin s) : x (Fin.natAdd r j) = b j := by
    have hf : Function.Injective (@Fin.natAdd s r) := by
      intro i k hik
      apply Fin.ext
      simpa using congrArg Fin.val hik
    dsimp only [x]
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hf,
      Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨i,h⟩
    exact blocks_disjoint i j h
  constructor
  · rintro rfl
    exact ⟨Finsupp.ext fun i => (hl i).symm, Finsupp.ext fun j => (hr j).symm⟩
  · rintro ⟨ha, hb⟩
    apply Finsupp.ext
    intro i
    change x i = _
    refine Fin.addCases (motive := fun j => x j = d j) (fun j => ?_) (fun j => ?_) i
    · rw [hl, ha]
      rfl
    · rw [hr, hb]
      rfl

/-- Individual coefficients of a product over disjoint alphabets factor. -/
theorem coeff_tensor (P : MvPolynomial (Fin r) K) (Q : MvPolynomial (Fin s) K)
    (d : Fin (r+s) →₀ ℕ) : (tensor P Q).coeff d = P.coeff (fst d) * Q.coeff (snd d) := by
  rw [tensor, P.as_sum, Q.as_sum, map_sum, map_sum, Finset.sum_mul, coeff_sum, coeff_sum,
    coeff_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, coeff_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rename_monomial, rename_monomial, monomial_mul_monomial, coeff_monomial, coeff_monomial,
    coeff_monomial]
  by_cases hi : i = fst d <;> by_cases hj : j = snd d <;> simp [join_eq_iff, hi, hj]

/-- On a cut of partitions the dominant exponent restricts to the upper piece. -/
theorem fst_rows {μ : Nat.Partition n} {u : Nat.Partition m} {v : Nat.Partition p}
    (h : PartitionRowSplit r μ u v) (s : ℕ) : fst (rows (r+s) μ) = rows r u := by
  ext i
  exact ((h.1 i).trans (ite_eq_left i.isLt)).symm

/-- The second block sees the lower dominant exponent. -/
theorem snd_rows {μ : Nat.Partition n} {u : Nat.Partition m} {v : Nat.Partition p}
    (h : PartitionRowSplit r μ u v) (s : ℕ) : snd (rows (r+s) μ) = rows s v := by
  ext i
  exact (h.2 i).symm

end LeanSF.FiniteKernel.Prefix

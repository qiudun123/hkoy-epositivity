module

public import SymmetricFunctions.MacdonaldPrefixProducts

import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Schur coordinate extraction in disjoint alphabets -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

open CoefficientField SymmetricFunction

variable {N r s m n p : ℕ}

/-- The pair of staircase-shifted exponents for a product of alternants. -/
noncomputable def exponents (r s : ℕ) (x : Nat.Partition m) (y : Nat.Partition p) :
    Fin (r+s) →₀ ℕ :=
  (alphabetExponent (partitionAlternantExponent x r)).mapDomain (Fin.castAdd s) +
    (alphabetExponent (partitionAlternantExponent y s)).mapDomain (Fin.natAdd r)

/-- Extract the two Schur coefficients at once, by multiplying by the two
Vandermonde determinants on the respective alphabets. -/
noncomputable def extract (r s : ℕ) (x : Nat.Partition m) (y : Nat.Partition p) :
    MvPolynomial (Fin (r+s)) RationalFunction →ₗ[RationalFunction] RationalFunction where
  toFun P := (P * tensor (staircaseAlternant RationalFunction r)
    (staircaseAlternant RationalFunction s)).coeff (exponents r s x y)
  map_add' P Q := by simp only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' z P := by simp only [smul_mul_assoc, coeff_smul, RingHom.id_apply]

/-- Extracting from a separated product yields the product of the ordinary
Hall coordinates. -/
theorem extract_product {x : Nat.Partition m} {y : Nat.Partition p}
    (hx : partitionLength x ≤ r) (hy : partitionLength y ≤ s)
    (f g : SymmetricFunction RationalFunction) :
    extract r s x y (tensor (specialize RationalFunction r f).val
      (specialize RationalFunction s g).val) =
    hallForm RationalFunction (schur RationalFunction x) f *
      hallForm RationalFunction (schur RationalFunction y) g := by
  let a := alphabetExponent (partitionAlternantExponent x r)
  let b := alphabetExponent (partitionAlternantExponent y s)
  have hh := (join_eq_iff a b (exponents r s x y)).mp rfl
  rw [hallForm_schur_eq_alternant_coefficient _ _ _ hx,
    hallForm_schur_eq_alternant_coefficient _ _ _ hy]
  have hmul (P R : MvPolynomial (Fin r) RationalFunction)
      (Q S : MvPolynomial (Fin s) RationalFunction) :
      tensor P Q * tensor R S = tensor (P*R) (Q*S) := by
    rw [tensor, tensor, tensor, map_mul, map_mul]
    ring
  change (_ * tensor _ _).coeff _ = _
  rw [hmul, coeff_tensor, ← hh.1, ← hh.2]

/-- On Schur polynomials this gives the Kronecker delta for any common cut,
and zero for a smaller prefix. -/
theorem extract_schur {ν : Nat.Partition n} {x : Nat.Partition m} {y : Nat.Partition p}
    (h : PartitionRowSplit r ν x y) (s : ℕ) (hs : n ≤ r+s)
    (μ : Nat.Partition n) (hm : partitionRowPrefix μ r ≤ m) :
    extract r s x y (weightedHomogeneousComponent (cut (r+s) r) m
      (finiteSchur RationalFunction (r+s) μ)) = if ν = μ then 1 else 0 := by
  have hl : partitionLength μ ≤ r+s := (LeanSF.partitionLength_le_degree μ).trans hs
  have hν : partitionLength ν ≤ r+s := (LeanSF.partitionLength_le_degree ν).trans hs
  rcases lt_or_eq_of_le hm with hlt|he
  · have hne : ν ≠ μ := fun e => hlt.ne (e ▸ h.weight)
    rw [component_zero (regular_schur _ μ hl).1 hlt, map_zero, ite_eq_right hne]
  have hd := h.degree
  obtain ⟨u,v,hu⟩ := exists_partitionRowSplit he hd
  rw [schur_split hu s hl, ← specialize_schur, ← specialize_schur,
    extract_product h.length (length_lower h hν), hallForm_schur_schur, hallForm_schur_schur]
  by_cases hn : ν = μ
  · subst μ
    have hx : x = u := by
      apply partitionPaddedRow_injective x u h.length hu.length
      intro i
      rw [h.1, hu.1]
    have hy : y = v := by
      apply partitionPaddedRow_injective y v (length_lower h hν) (length_lower hu hν)
      intro i
      rw [h.2, hu.2]
    rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left rfl, one_mul]
  · rw [ite_eq_right hn]
    by_cases hx : x = u
    · subst u
      have hy : y ≠ v := by
        rintro rfl
        exact hn (split_injective h hu)
      rw [ite_eq_right hy, mul_zero]
    · rw [ite_eq_right hx, zero_mul]

/-- A Macdonald polynomial with the same cut weight as the target has
no terms above that weight in its Schur expansion. -/
theorem extract_macdonald {μ ν : Nat.Partition n} {x : Nat.Partition m} {y : Nat.Partition p}
    (h : PartitionRowSplit r ν x y) (s : ℕ) (hs : n ≤ r+s)
    (hm : partitionRowPrefix μ r = m) :
    extract r s x y (weightedHomogeneousComponent (cut (r+s) r) m (finiteMacdonaldP (r+s) μ)) =
      hallForm RationalFunction (schur RationalFunction ν) (macdonaldP μ) := by
  let f := homogeneousMacdonaldP μ
  change extract r s x y (weightedHomogeneousComponent (cut (r+s) r) m
    (homogeneousPolynomialSpecialize RationalFunction (r+s) n f)) =
    hallForm RationalFunction (schur RationalFunction ν) f.val
  rw [hallForm_schur_eq_schurCoeff]
  have hh := congrArg ((extract r s x y).comp ((weightedHomogeneousComponent (cut (r+s) r) m).comp
    (homogeneousPolynomialSpecialize RationalFunction (r+s) n)))
    ((schurBasis RationalFunction n).sum_repr f)
  simp only [LinearMap.comp_apply, map_sum, map_smul, homogeneousPolynomialSpecialize_apply,
    schurBasis_coe, specialize_schur, smul_eq_mul] at hh
  rw [homogeneousPolynomialSpecialize_apply, ← hh, Finset.sum_eq_single ν]
  · rw [extract_schur h s hs ν h.weight.le, ite_eq_left rfl, mul_one]
  · intro τ _ hne
    by_cases hz : (schurBasis RationalFunction n).repr f τ = 0
    · rw [hz, zero_mul]
    have hu := (monomial_schur_lower_iff μ f).mp (macdonaldP_dominance μ) τ hz
    rw [extract_schur h s hs τ ((hu r).trans_eq hm), ite_eq_right hne.symm, mul_zero]
  · simp

end LeanSF.FiniteKernel.Prefix

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel.Prefix

/-- At any common partial row sum of two labels, the ordinary P-to-Schur
coefficient factors as the product of the two smaller coefficients. -/
theorem macdonaldP_prefix_schur {n m p r : ℕ} {μ ν : Nat.Partition n}
    {u x : Nat.Partition m} {v y : Nat.Partition p}
    (h : PartitionRowSplit r μ u v) (h' : PartitionRowSplit r ν x y) :
    hallForm RationalFunction (macdonaldP μ) (schur RationalFunction ν) =
      hallForm RationalFunction (macdonaldP u) (schur RationalFunction x) *
      hallForm RationalFunction (macdonaldP v) (schur RationalFunction y) := by
  have hl : partitionLength μ ≤ r+n := (LeanSF.partitionLength_le_degree μ).trans (by omega)
  have hν : partitionLength ν ≤ r+n := (LeanSF.partitionLength_le_degree ν).trans (by omega)
  rw [(hallForm_isSymm RationalFunction).eq, ← extract_macdonald h' n (by omega) h.weight,
    macdonald_split h n hl, finiteMacdonaldP, finiteMacdonaldP,
    extract_product h'.length (length_lower h' hν),
    (hallForm_isSymm RationalFunction).eq (schur RationalFunction x),
    (hallForm_isSymm RationalFunction).eq (schur RationalFunction y)]

end LeanSF.CoefficientField

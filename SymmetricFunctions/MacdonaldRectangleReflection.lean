module

public import SymmetricFunctions.MacdonaldRectangleComplement
public import SymmetricFunctions.MacdonaldPrefixSupport

/-! # Reflection of polynomial exponents inside a rectangle -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K L : Type*} [Field K] [Field L] {N w m n : ℕ}
  {μ : Nat.Partition n} {ν : Nat.Partition m} {P : MvPolynomial (Fin N) K}

/-- Subtract every exponent from the width. No reversal of variables is
necessary on symmetric polynomials. -/
noncomputable def reflectExp (w : ℕ) (d : Fin N →₀ ℕ) : Fin N →₀ ℕ :=
  alphabetExponent (fun i => w - d i)

/-- Inversion of all variables, multiplied by the w-th power of the product
of the variables, on polynomials bounded by the width. -/
noncomputable def reflect (w : ℕ) (P : MvPolynomial (Fin N) K) : MvPolynomial (Fin N) K :=
  ∑ d ∈ P.support, monomial (reflectExp w d) (P.coeff d)

/-- Every supported exponent is small enough to be reflected without truncation. -/
theorem Dominated.width (hp : Dominated μ P) (hw : partitionPaddedRow μ 0 ≤ w)
    {d : Fin N →₀ ℕ} (hd : d ∈ P.support) (i : Fin N) : d i ≤ w := by
  have hh := (le_weightedTotalDegree _ hd).trans (hp {i})
  rw [weight_subsetWeight, Finset.sum_singleton, Finset.card_singleton,
    partitionRowPrefix_succ, partitionRowPrefix_zero, zero_add] at hh
  exact hh.trans hw

/-- The coefficient at a reflected exponent is unchanged. -/
theorem coeff_reflect (hp : Dominated μ P) (hw : partitionPaddedRow μ 0 ≤ w)
    (d : Fin N →₀ ℕ) (hd : ∀ i, d i ≤ w) :
    (reflect w P).coeff (reflectExp w d) = P.coeff d := by
  rw [reflect, coeff_sum, Finset.sum_eq_single d]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro e he hne
    rw [coeff_monomial, ite_eq_right]
    intro h
    apply hne
    ext i
    have h1 := hp.width hw he i
    have h2 := hd i
    have h3 : w - e i = w - d i := DFunLike.congr_fun h i
    omega
  · intro hd'
    rw [coeff_monomial, ite_eq_left rfl]
    exact not_not.mp (fun he => hd' (mem_support_iff.mpr he))

/-- The reflected dominant exponent is a reversal of the original one. -/
theorem reflect_rows (h : RectangleComplement N w μ ν) :
    reflectExp w ((rows N μ).mapDomain Fin.rev) = rows N ν := by
  ext i
  have he : ((rows N μ).mapDomain Fin.rev) i = rows N μ i.rev := by
    simpa only [Fin.rev_rev] using
      Finsupp.mapDomain_apply_of_injective Fin.rev_injective (rows N μ) i.rev
  change w - _ = partitionPaddedRow ν i
  rw [he, ← h.symm.2.2 i]
  exact Nat.add_sub_cancel _ _

/-- Monicity survives the reflected reversal. -/
theorem coeff_reflect_rows (h : RectangleComplement N w μ ν)
    (hp : Dominated μ P) (hs : P.IsSymmetric) :
    (reflect w P).coeff (rows N ν) = P.coeff (rows N μ) := by
  rw [← reflect_rows h, coeff_reflect hp (h.width 0)]
  · have hh := coeff_rename_mapDomain Fin.rev Fin.rev_injective P (rows N μ)
    have hr : rename Fin.rev P = P := hs Fin.revPerm
    rw [hr] at hh
    exact hh
  · intro i
    have hh := Finsupp.mapDomain_apply_of_injective Fin.rev_injective (rows N μ) i.rev
    rw [Fin.rev_rev] at hh
    rw [hh]
    exact h.width _

/-- The reflected label bounds every subset degree: complementing the
subset changes an upper bound into the needed lower bound. -/
theorem Dominated.reflect (hp : Dominated μ P) (h : RectangleComplement N w μ ν)
    (hh : P.IsHomogeneous n) : Dominated ν (reflect w P) := by
  intro S
  apply weightedTotalDegree_sum_le
  intro d hd
  have h0 := hp.width (h.width 0) hd
  have hw : (∑ i ∈ S, reflectExp w d i) + ∑ i ∈ S, d i = S.card*w := by
    rw [← Finset.sum_add_distrib]
    have ht (i : Fin N) : reflectExp w d i + d i = w := Nat.sub_add_cancel (h0 i)
    simp only [ht, Finset.sum_const, smul_eq_mul]
  have hu := (le_weightedTotalDegree _ hd).trans (hp Sᶜ)
  rw [weight_subsetWeight, Finset.card_compl, Fintype.card_fin] at hu
  have hl : d.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hh (mem_support_iff.mp hd)
  rw [Finsupp.degree_eq_sum, ← Finset.sum_add_sum_compl S] at hl
  have he := h.weight S.card (by simpa only [Fintype.card_fin] using Finset.card_le_univ S)
  rw [weightedTotalDegree]
  apply Finset.sup_le_iff.mpr
  intro e he'
  rw [mem_support_iff, coeff_monomial] at he'
  split_ifs at he' with hde
  · rw [← hde, weight_subsetWeight]
    omega
  · exact False.elim (he' rfl)

end LeanSF.FiniteKernel.Prefix

module

public import SymmetricFunctions.ModifiedMacdonaldPiIntertwining
public import SymmetricFunctions.ModifiedMacdonaldRows
public import SymmetricFunctions.DifferenceAlphabet
public import SymmetricFunctions.MacdonaldElementaryIncoming
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Evaluation of the modified Macdonald basis on the virtual alphabet 1-u -/

@[expose] public section

namespace LeanSF.SymmetricFunction

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Evaluate a symmetric function on the single virtual difference 1-u.
Its j-th power sum is 1-u^j, including when u is zero. -/
noncomputable def oneMinusLetter (u : R) : SymmetricFunction R →ₐ[R] R :=
  (oneAlphabet R).comp (differenceAlphabet R u)

/-- The alphabet is defined by the difference of two actual letters. -/
theorem oneMinusLetter_powerSum (u : R) (j : ℕ+) :
    oneMinusLetter R u (powerSum R j) = 1 - u ^ (j : ℕ) := by
  rw [oneMinusLetter, AlgHom.comp_apply, differenceAlphabet_powerSum, map_smul]
  have h : oneAlphabet R (powerSum R j) = 1 := oneAlphabet_powerSumAux R j j.property
  rw [h, smul_eq_mul, mul_one]

/-- Setting the second letter to zero recovers the ordinary one-letter functional. -/
theorem oneMinusLetter_zero : oneMinusLetter R 0 = oneAlphabet R := by
  apply power_algHom_ext
  intro j
  rw [oneMinusLetter_powerSum, show (0 : R) ^ (j : ℕ) = 0 from zero_pow j.property.ne', sub_zero]
  exact (oneAlphabet_powerSumAux R j j.property).symm

/-- The signed elementary series of 1-u, with its denominator cleared. -/
theorem oneMinusLetter_exterior (u : R) :
    PowerSeries.map (oneMinusLetter R u).toRingHom (vertexExteriorSeries R) *
      (1 - PowerSeries.C u * PowerSeries.X) = 1 - PowerSeries.X := by
  let A := PowerSeries.map (oneMinusLetter R u).toRingHom (vertexExteriorSeries R)
  let B := PowerSeries.map (oneAlphabet R).toRingHom (completeSeries R)
  have hab : A * ((1 - PowerSeries.C u * PowerSeries.X) * B) = 1 := by
    have h : vertexExteriorSeries R * completeSeries R = 1 := by
      rw [vertexExteriorSeries_eq_rescale]
      exact elementarySeries_completeSeries R
    have h' := congrArg (PowerSeries.map (oneMinusLetter R u).toRingHom) h
    rw [map_mul, map_one] at h'
    rw [← oneAlphabet_difference_completeSeries R u]
    exact h'
  have hb : B * (1 - PowerSeries.X) = 1 := by
    apply PowerSeries.ext
    intro n
    have hc (k : ℕ) : PowerSeries.coeff k B = 1 := by
      unfold B
      rw [PowerSeries.coeff_map]
      simp only [completeSeries, PowerSeries.coeff_mk]
      exact oneAlphabet_complete R k
    rw [mul_sub, mul_one, map_sub, hc]
    cases n with
    | zero => simp
    | succ n => rw [PowerSeries.coeff_succ_mul_X, hc]; simp
  change A * _ = _
  calc
    _ = A * (1 - PowerSeries.C u * PowerSeries.X) * (B * (1 - PowerSeries.X)) := by rw [hb, mul_one]
    _ = _ := by rw [← mul_assoc, mul_assoc A, hab, one_mul]

/-- The evaluated signed coefficients satisfy a first-order recurrence.
The two exceptional terms are exactly the coefficients of 1-z. -/
theorem oneMinusLetter_signed (u : R) (r : ℕ) :
    oneMinusLetter R u (signedElementaryInt R (0 + r)) -
      u * oneMinusLetter R u (signedElementaryInt R (-1 + r)) =
        (if r = 0 then 1 else 0) - (if r = 1 then 1 else 0) := by
  cases r with
  | zero =>
    simp [signedElementaryInt]
  | succ k =>
    have h := congrArg (PowerSeries.coeff (k+1)) (oneMinusLetter_exterior R u)
    rw [mul_sub, mul_one, map_sub, mul_comm _ (PowerSeries.C u * PowerSeries.X),
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sub,
      PowerSeries.coeff_one, PowerSeries.coeff_X] at h
    rw [zero_add, show (-1 : ℤ) + ↑(k+1) = ↑k by omega, signedElementaryInt_natCast,
      signedElementaryInt_natCast]
    simp only [PowerSeries.coeff_map, vertexExteriorSeries, PowerSeries.coeff_mk] at h
    exact h

end LeanSF.SymmetricFunction

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- The first-order virtual evaluation identity, before applying any
eigenvector equation. Both modes use the same translation polynomial. -/
theorem oneMinusLetter_D0_sub (u : RationalFunction) {n : ℕ} {f : Symmetric}
    (hf : IsHomogeneous f (n+1)) :
    oneMinusLetter RationalFunction u (D0 f) -
        u * oneMinusLetter RationalFunction u (macdonaldD (-1) f) =
      oneMinusLetter RationalFunction u f -
        oneMinusLetter RationalFunction u (starPerp (elementary RationalFunction 1) f) := by
  have h (k : ℤ) : macdonaldD k f = ∑ r ∈ Finset.range (n+1+1),
      signedElementaryInt RationalFunction (k + r) * (addMAlphabet f).coeff r :=
    vertexOperator_eq_sum_range RationalFunction denominatorUnit k hf
  rw [D0, h, h, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [map_mul, ← mul_assoc, ← sub_mul, oneMinusLetter_signed]
  simp only [sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), coeff_addMAlphabet, coeff_addMAlphabet,
    elementary_zero, starPerp_apply, map_one, perp_one]
  rfl

/-- Adjunction between the two neighboring vertex modes. -/
theorem macdonaldD_neg_one_adjoint {n : ℕ} {f g : Symmetric}
    (hf : IsHomogeneous f (n+1)) (hg : IsHomogeneous g n) :
    starForm (macdonaldD (-1) f) g = -starForm f (macdonaldD 1 g) := by
  have h : macdonaldD (-1) f = ∑ r ∈ Finset.range (n+1+1),
      signedElementaryInt RationalFunction (-1 + r) * (addMAlphabet f).coeff r :=
    vertexOperator_eq_sum_range RationalFunction denominatorUnit (-1) hf
  have k : macdonaldD 1 g = ∑ r ∈ Finset.range (n+1),
      signedElementaryInt RationalFunction (1 + r) * (addMAlphabet g).coeff r :=
    vertexOperator_eq_sum_range RationalFunction denominatorUnit 1 hg
  rw [h, k, Finset.sum_range_succ', Nat.cast_zero, add_zero,
    signedElementaryInt_of_neg RationalFunction (by decide), zero_mul, add_zero,
    map_sum, LinearMap.sum_apply, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [show (-1 : ℤ) + ↑(r+1) = ↑r by omega, show (1 : ℤ) + ↑r = ↑(r+1) by omega,
    signedElementaryInt_natCast, signedElementaryInt_natCast, coeff_addMAlphabet,
    coeff_addMAlphabet, smul_mul_assoc, smul_mul_assoc, map_smul,
    LinearMap.smul_apply, map_smul, starPerp_adjoint, (starForm_isSymm).eq f,
    starPerp_adjoint, (starForm_isSymm).eq (starPerp (elementary RationalFunction r) g)]
  simp only [pow_succ, mul_neg, mul_one, neg_smul, neg_neg]

/-- Homogeneous expansion in the normalized modified basis, read in the ambient algebra. -/
theorem modifiedMacdonald_sum_repr {n : ℕ} {f : Symmetric}
    (hf : IsHomogeneous f n) :
    ∑ μ : Nat.Partition n, modifiedMacdonaldGlobalBasis.repr f ⟨n, μ⟩ •
      modifiedMacdonald μ = f := by
  let g : homogeneousSubmodule RationalFunction n := ⟨f,hf⟩
  have h := congrArg (homogeneousSubmodule RationalFunction n).subtype
    ((modifiedMacdonaldBasis n).sum_repr g)
  simp only [map_sum, map_smul, Submodule.subtype_apply] at h
  change ∑ μ : Nat.Partition n, modifiedMacdonaldGlobalBasis.repr g.val ⟨n, μ⟩ •
      modifiedMacdonald μ = g.val
  simp only [modifiedMacdonaldGlobalBasis_repr_homogeneous, modifiedMacdonald]
  exact h

/-- The star pairing reads the actual coordinate times the squared norm. -/
theorem starForm_modifiedMacdonald_repr {n : ℕ} {f : Symmetric}
    (hf : IsHomogeneous f n) (μ : Nat.Partition n) :
    starForm f (modifiedMacdonald μ) =
      modifiedMacdonaldGlobalBasis.repr f ⟨n, μ⟩ * modifiedMacdonaldStarNorm n μ := by
  let g : homogeneousSubmodule RationalFunction n := ⟨f, hf⟩
  change starForm g.val (modifiedMacdonaldBasis n μ).val = _
  rw [(starForm_isSymm).eq, starForm_homogeneous, modifiedMacdonaldBasis_starPairing_coordinate]
  exact congrArg (fun a => a * modifiedMacdonaldStarNorm n μ)
    (modifiedMacdonaldGlobalBasis_repr_homogeneous n g μ).symm

/-- The descending transition coefficient of the modified basis, scaled by M. -/
noncomputable def modifiedMacdonaldDown {n : ℕ} (μ : Nat.Partition (n+1))
    (ν : Nat.Partition n) : RationalFunction :=
  modifiedMacdonaldGlobalBasis.repr
    (starPerp (elementary RationalFunction 1) (modifiedMacdonald μ)) ⟨n, ν⟩

/-- Adjointness identifies the scaled down coefficient with the up coefficient
times a quotient of nonzero star norms, with no product formula assumed. -/
theorem modifiedMacdonaldDown_mul_norm {n : ℕ} (μ : Nat.Partition (n+1))
    (ν : Nat.Partition n) :
    modifiedMacdonaldDown μ ν * modifiedMacdonaldStarNorm n ν =
      modifiedMacdonaldGlobalBasis.repr
        (elementary RationalFunction 1 * modifiedMacdonald ν) ⟨n+1, μ⟩ *
          modifiedMacdonaldStarNorm (n+1) μ := by
  have hf : IsHomogeneous (starPerp (elementary RationalFunction 1) (modifiedMacdonald μ)) n :=
    starPerp_isHomogeneous (elementary_isHomogeneous RationalFunction 1)
      (modifiedMacdonald_isHomogeneous μ)
  have hg : IsHomogeneous (elementary RationalFunction 1 * modifiedMacdonald ν) (n+1) := by
    rw [Nat.add_comm]
    exact (elementary_isHomogeneous RationalFunction 1).mul (modifiedMacdonald_isHomogeneous ν)
  rw [modifiedMacdonaldDown, ← starForm_modifiedMacdonald_repr hf,
    ← starForm_modifiedMacdonald_repr hg, starPerp_adjoint, (starForm_isSymm).eq]

/-- A nonzero down coefficient removes one actual cell of the diagram. -/
theorem modifiedMacdonaldDown_support {n : ℕ} {μ : Nat.Partition (n+1)}
    {ν : Nat.Partition n} (h : modifiedMacdonaldDown μ ν ≠ 0) :
    YoungDiagram.ofPartition ν ≤ YoungDiagram.ofPartition μ := by
  apply modifiedMacdonald_elementary_one_support n ν μ
  intro hz
  have hh := modifiedMacdonaldDown_mul_norm μ ν
  rw [hz, zero_mul] at hh
  exact mul_ne_zero h (modifiedMacdonaldStarNorm_ne_zero _ _) hh

/-- The negative first mode inserts exactly the weight of the removed cell. -/
theorem macdonaldD_neg_one_modifiedMacdonald_repr {n : ℕ}
    (μ : Nat.Partition (n+1)) (ν : Nat.Partition n) :
    modifiedMacdonaldGlobalBasis.repr (macdonaldD (-1) (modifiedMacdonald μ)) ⟨n, ν⟩ =
      (partitionB μ - partitionB ν) * modifiedMacdonaldDown μ ν := by
  have h := macdonaldD_neg_one_adjoint (modifiedMacdonald_isHomogeneous μ)
    (modifiedMacdonald_isHomogeneous ν)
  have hf : IsHomogeneous (macdonaldD (-1) (modifiedMacdonald μ)) n := by
    have h' := macdonaldD_isHomogeneous (-1) (modifiedMacdonald_isHomogeneous μ)
    rwa [show ((↑(n+1) : ℤ) + -1).toNat = n by omega] at h'
  have hg : IsHomogeneous (macdonaldD 1 (modifiedMacdonald ν)) (n+1) := by
    have h' := macdonaldD_isHomogeneous 1 (modifiedMacdonald_isHomogeneous ν)
    rwa [show ((↑n : ℤ) + 1).toNat = n+1 by omega] at h'
  rw [starForm_modifiedMacdonald_repr hf, (starForm_isSymm).eq (modifiedMacdonald μ),
    starForm_modifiedMacdonald_repr hg, macdonaldD_one_modifiedMacdonald_repr] at h
  apply mul_right_cancel₀ (modifiedMacdonaldStarNorm_ne_zero n ν)
  rw [h, mul_assoc (partitionB μ - _), modifiedMacdonaldDown_mul_norm]
  ring

/-- The first-order equation for evaluation on a difference, written over the
entire preceding degree. Terms outside the cover relation vanish. -/
theorem oneMinusLetter_modifiedMacdonald_step {n : ℕ} (μ : Nat.Partition (n+1))
    (u : RationalFunction) :
    M * partitionB μ * oneMinusLetter RationalFunction u (modifiedMacdonald μ) =
      ∑ ν : Nat.Partition n, modifiedMacdonaldDown μ ν *
        ((1 - u * (partitionB μ - partitionB ν)) *
          oneMinusLetter RationalFunction u (modifiedMacdonald ν)) := by
  have hf : IsHomogeneous (starPerp (elementary RationalFunction 1) (modifiedMacdonald μ)) n :=
    starPerp_isHomogeneous (elementary_isHomogeneous RationalFunction 1)
      (modifiedMacdonald_isHomogeneous μ)
  have hg : IsHomogeneous (macdonaldD (-1) (modifiedMacdonald μ)) n := by
    have h' := macdonaldD_isHomogeneous (-1) (modifiedMacdonald_isHomogeneous μ)
    rwa [show ((↑(n+1) : ℤ) + -1).toNat = n by omega] at h'
  have h := oneMinusLetter_D0_sub u (modifiedMacdonald_isHomogeneous μ)
  rw [modifiedMacdonald_eigenvalue, map_smul, smul_eq_mul] at h
  have h' : M * partitionB μ * oneMinusLetter RationalFunction u (modifiedMacdonald μ) =
      oneMinusLetter RationalFunction u (starPerp (elementary RationalFunction 1)
        (modifiedMacdonald μ)) -
      u * oneMinusLetter RationalFunction u (macdonaldD (-1) (modifiedMacdonald μ)) := by
    rw [show M * partitionB μ = 1 - partitionCandidateEigenvalue μ by
      rw [partitionB, partitionCandidateEigenvalue, diagramCandidateEigenvalue, sub_sub_cancel],
      sub_mul, one_mul]
    rw [sub_eq_iff_eq_add.mp h]
    ring
  rw [h', ← modifiedMacdonald_sum_repr hf, ← modifiedMacdonald_sum_repr hg,
    map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro ν _
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, macdonaldD_neg_one_modifiedMacdonald_repr]
  unfold modifiedMacdonaldDown
  ring

/-- The sum of the scaled down coefficients follows from H[1]=1. -/
theorem modifiedMacdonaldDown_sum {n : ℕ} (μ : Nat.Partition (n+1)) :
    ∑ ν : Nat.Partition n, modifiedMacdonaldDown μ ν = M * partitionB μ := by
  simpa only [oneMinusLetter_zero, oneAlphabet_modifiedMacdonald, zero_mul,
    sub_zero, one_mul, mul_one] using (oneMinusLetter_modifiedMacdonald_step μ 0).symm

/-- For each nonzero down transition, the quotient of the two cell products
is accounted for by exactly the one new factor, without dividing by it. -/
theorem modifiedMacdonaldDown_cell_product {n : ℕ} {μ : Nat.Partition (n+1)}
    {ν : Nat.Partition n} (h : modifiedMacdonaldDown μ ν ≠ 0) (u : RationalFunction) :
    (1 - u * (partitionB μ - partitionB ν)) *
      ∏ c ∈ (YoungDiagram.ofPartition ν).cells, (1 - u * cellParameterWeight c) =
    ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (1 - u * cellParameterWeight c) := by
  obtain ⟨c,hc,he⟩ := diagram_oneBox_exists (modifiedMacdonaldDown_support h)
    (by simp only [YoungDiagram.card_ofPartition])
  rw [he, Finset.prod_insert hc, partitionB, partitionB, diagramB_oneBox hc he,
    add_sub_cancel_left]

/-- Evaluation of the normalized modified Macdonald function at the virtual
alphabet 1-u. The product includes every cell, also the origin, and works
at a root of any factor. -/
theorem oneMinusLetter_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n)
    (u : RationalFunction) :
    oneMinusLetter RationalFunction u (modifiedMacdonald μ) =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (1 - u * cellParameterWeight c) := by
  induction n with
  | zero =>
    have hz : (YoungDiagram.ofPartition μ).cells = ∅ :=
      Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition μ)
    rw [modifiedMacdonald_zero, map_one, hz, Finset.prod_empty]
  | succ n ih =>
    apply mul_left_cancel₀ (mul_ne_zero M_ne_zero (partitionB_ne_zero_of_positive_degree n μ))
    rw [oneMinusLetter_modifiedMacdonald_step, ← modifiedMacdonaldDown_sum,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ν _
    by_cases h : modifiedMacdonaldDown μ ν = 0
    · rw [h, zero_mul, zero_mul]
    · rw [ih ν, modifiedMacdonaldDown_cell_product h]

end LeanSF.CoefficientField

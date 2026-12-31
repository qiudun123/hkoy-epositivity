module

public import Papers.HKOYEPositivity.MacdonaldSpecialization
public import Papers.HKOYEPositivity.CellWeights
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # The polynomial integral form and the specialization at t = q⁻ᵏ -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

/-- The ordinary integral form over the polynomial parameter ring, obtained from
the original Kostka coefficients by the virtual substitution X ↦ (1−t)X. -/
noncomputable def macdonaldJPolynomial {n : ℕ} (μ : Nat.Partition n) :
    SymmetricFunction ParameterPolynomial :=
  differenceAlphabet ParameterPolynomial (MvPolynomial.X 1)
    (∑ τ : Nat.Partition n, ordinaryKostkaPolynomial τ μ • schur ParameterPolynomial τ)

/-- Ordinary integral Macdonald function evaluated at two parameter values. -/
noncomputable def macdonaldJAt {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (μ : Nat.Partition n) (x y : R) : SymmetricFunction R :=
  mapCoefficients (evalParameters x y) (macdonaldJPolynomial μ)

/-- The original Kostka expansion holds over every commutative rational algebra. -/
theorem macdonaldJAt_ordinary {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (μ : Nat.Partition n) (x y : R) :
    macdonaldJAt μ x y = differenceAlphabet R y
      (∑ τ : Nat.Partition n, evalParameters x y (ordinaryKostkaPolynomial τ μ) • schur R τ) := by
  rw [macdonaldJAt, macdonaldJPolynomial, mapCoefficients_differenceAlphabet,
    evalParameters_X, map_sum]
  simp only [mapCoefficients_smul, mapCoefficients_schur]
  rfl

/-- Specialization commutes with the polynomial direction of the relation between
the ordinary and modified forms whenever the second value is nonzero. -/
theorem macdonaldJAt_modified {R : Type} [Field R] [Algebra ℚ R]
    {n : ℕ} (μ : Nat.Partition n) (x y : R) (hy : y ≠ 0) :
    macdonaldJAt μ x y =
      y ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) •
        differenceAlphabet R y (modifiedMacdonaldAt μ x y⁻¹) := by
  rw [macdonaldJAt_ordinary, modifiedMacdonaldAt, map_modifiedMacdonaldPolynomial,
    ← map_smul, Finset.smul_sum]
  apply congrArg (differenceAlphabet R y)
  apply Finset.sum_congr rfl
  intro τ _
  rw [ordinaryKostkaPolynomial_eval τ μ x y hy, mul_smul]

/-- Inversion on the polynomial lift agrees with inversion on all coefficients
of the normalized modified Macdonald function. -/
theorem modifiedMacdonaldAt_inversion {n : ℕ} (μ : Nat.Partition n) :
    modifiedMacdonaldAt μ q t⁻¹ = coefficientTInversion (modifiedMacdonald μ) := by
  rw [← modifiedMacdonaldAt_parameters, modifiedMacdonaldAt, modifiedMacdonaldAt,
    map_modifiedMacdonaldPolynomial, map_modifiedMacdonaldPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [coefficientTInversion_smul, coefficientTInversion_schur, evalParameters_inversion]

/-- At the independent parameters the polynomial representative is the genuine
integral form cμPμ. -/
theorem macdonaldJAt_parameters {n : ℕ} (μ : Nat.Partition n) :
    macdonaldJAt μ q t = macdonaldJ μ := by
  rw [macdonaldJAt_modified μ q t (parameter_ne_zero 1), modifiedMacdonaldAt_inversion,
    macdonaldJ_eq_modified]
  have h := oneMinusParameter_eq_differenceAlphabet 1
  exact congrArg (fun g => t ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) • g)
    (DFunLike.congr_fun h.symm _)

/-- The lifted integral form embeds into the rational function algebra without loss. -/
theorem macdonaldJPolynomial_spec {n : ℕ} (μ : Nat.Partition n) :
    mapCoefficients (algebraMap ParameterPolynomial RationalFunction) (macdonaldJPolynomial μ) =
      macdonaldJ μ := by
  rw [← evalParameters_independent]
  exact macdonaldJAt_parameters μ

/-- The one-based manuscript normalization N is n plus the zero-based row moment. -/
theorem rowWeight_eq_degree_add_moment {n : ℕ} (μ : Nat.Partition n) :
    rowWeight (YoungDiagram.ofPartition μ) =
      n + ∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1 := by
  rw [← sum_row_index, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    show (YoungDiagram.ofPartition μ).cells.card = n from YoungDiagram.card_ofPartition μ,
    add_comm]


/-- The integral form before specialization is homogeneous of the original degree. -/
theorem macdonaldJPolynomial_homogeneous {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (macdonaldJPolynomial μ) n := by
  unfold macdonaldJPolynomial
  apply powerScale_isHomogeneous
  exact (homogeneousSubmodule ParameterPolynomial n).sum_mem fun τ _ =>
    (homogeneousSubmodule ParameterPolynomial n).smul_mem _ (schur_isHomogeneous _ τ)

/-- Every specialization keeps the original homogeneous degree. -/
theorem macdonaldJAt_homogeneous {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (μ : Nat.Partition n) (x y : R) :
    IsHomogeneous (macdonaldJAt μ x y) n := by
  rw [macdonaldJAt_ordinary]
  apply powerScale_isHomogeneous
  exact (homogeneousSubmodule R n).sum_mem fun τ _ =>
    (homogeneousSubmodule R n).smul_mem _ (schur_isHomogeneous R τ)

/-- Clearing the manuscript's normalization gives exactly the modified function
at the difference alphabet (xᵏ−1)X. This identity even allows x = 1. -/
theorem macdonaldJAt_negative_modified {K : Type} [Field K] [Algebra ℚ K]
    (x : K) (hx : x ≠ 0) {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    x^(k * rowWeight (YoungDiagram.ofPartition μ)) • macdonaldJAt μ x ((x^k)⁻¹) =
      letterMinusOneAlphabet K (x^k) (modifiedMacdonaldAt μ x (x^k)) := by
  have hxk := pow_ne_zero k hx
  have hH : IsHomogeneous (modifiedMacdonaldAt μ x (x^k)) n :=
    modifiedMacdonaldPolynomial_specialized_homogeneous _ _
  rw [macdonaldJAt_modified μ x _ (inv_ne_zero hxk), inv_inv,
    letterMinusOneAlphabet_homogeneous K _ hxk hH, rowWeight_eq_degree_add_moment, pow_mul,
    pow_add, inv_pow, ← mul_smul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hxk), mul_one]

/-- At t = x⁻ᵏ the normalized integral form is invariant under any rearrangement
of the shifted rows. -/
theorem shifted_macdonaldJAt_negative {K : Type} [Field K] [Algebra ℚ K]
    (x : K) (hx : x ≠ 0) {n k : ℕ} (μ ρ : Nat.Partition n)
    (e : Equiv.Perm (Fin (n+1))) (he : shifted μ k = shifted ρ k ∘ e) :
    x^(k * rowWeight (YoungDiagram.ofPartition μ)) • macdonaldJAt μ x ((x^k)⁻¹) =
      x^(k * rowWeight (YoungDiagram.ofPartition ρ)) • macdonaldJAt ρ x ((x^k)⁻¹) := by
  rw [macdonaldJAt_negative_modified x hx, macdonaldJAt_negative_modified x hx,
    shifted_modifiedMacdonaldAt x hx ρ μ e he]

/-- Sorting the shifted rows preserves the entire normalized integral form. -/
theorem sigma_macdonaldJAt_negative {K : Type} [Field K] [Algebra ℚ K]
    (x : K) (hx : x ≠ 0) {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    x^(k * rowWeight (YoungDiagram.ofPartition μ)) • macdonaldJAt μ x ((x^k)⁻¹) =
      x^(k * rowWeight (YoungDiagram.ofPartition (sigma μ hk))) •
        macdonaldJAt (sigma μ hk) x ((x^k)⁻¹) :=
  (shifted_macdonaldJAt_negative x hx _ μ (Tuple.sort (shifted μ k)) (sigma_shifted μ hk)).symm

end LeanSF.HKOYEPositivity

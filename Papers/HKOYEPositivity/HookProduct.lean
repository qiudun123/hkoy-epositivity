module

public import Papers.HKOYEPositivity.HookForms
public import Papers.HKOYEPositivity.HookPoles
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # A product formula for the integral hook coordinate

The common factors of the residue denominator cancel against the powers
introduced by the change of variables. The only remaining scalar is the
Gaussian coefficient with lower index the arm length of the hook.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Hook

open CoefficientField SymmetricFunction Finset

/-- The geometric denominator contains only q, hence is fixed by t inversion. -/
theorem den_inversion (m : ℕ) : tInversion (den m) = den m := by
  simp only [den,geometricCompleteDenominator,map_prod,map_sub,map_one,map_pow,tInversion_q]

/-- The sign of the reversed hook combined with the sign of the nodes
to its left is the sign of the degree. -/
theorem weight_sign {n : ℕ} (μ : Nat.Partition n) (j : Fin n) :
    weight μ j * (-1)^j.val = (-1 : RationalFunction)^n *
      t^(n + ∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) * tInversion (coordinate μ j) := by
  have h : (-1 : RationalFunction)^n = (-1)^(j.rev.val+1) * (-1)^j.val := by
    rw [← pow_add]
    congr 1
    simp only [Fin.val_rev]
    omega
  rw [weight, h]
  ring

/-- The product formula before division by the two shorter geometric denominators. -/
theorem coordinate_cleared {n : ℕ} (μ : Nat.Partition n) (j : Fin n)
    (hj : j.val < (YoungDiagram.ofPartition μ).rowLen 0) :
    let D := YoungDiagram.ofPartition μ
    coordinate μ j * (den j.val * den (D.rowLen 0-j.val-1)) =
      den (D.rowLen 0-1) * cellProduct q t D j.val := by
  intro D
  let m := D.rowLen 0
  let N := nodeFactor m j.val
  let S := (-1 : RationalFunction)^n * t^(n + ∑ c ∈ D.cells, c.1)
  let B := ∏ c ∈ internalCells D, (1-cellParameterWeight c)
  let E := ∏ i ∈ range m, (q^j.val-q^i*t^D.colLen i)
  let d := den j.val * den (m-j.val-1)
  have h₁ : residue μ j * (N * ((-1)^j.val * d)) = E := by
    rw [show N * ((-1)^j.val * d) = _ from (node_denominator m j.val hj).symm]
    exact endpoint_residue μ j hj
  have h₂ : partitionPi μ = den (m-1) * B := pi_split μ (Nat.zero_lt_of_lt j.isLt)
  have h₃ : N * (S * tInversion (cellProduct q t D j.val)) = E * B :=
    product_normalization μ j.val
  have h₄ : S * tInversion (coordinate μ j) = weight μ j * (-1)^j.val :=
    (weight_sign μ j).symm
  have hs : N*S ≠ 0 := mul_ne_zero (nodeFactor_ne_zero _ _)
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (parameter_ne_zero 1)))
  apply tInversion.injective
  rw [map_mul, map_mul, den_inversion, den_inversion, map_mul, den_inversion]
  apply mul_left_cancel₀ hs
  calc
    _ = N * (S * tInversion (coordinate μ j)) * d := by
      change N*S*(tInversion (coordinate μ j)*d) = _
      ring
    _ = den (m-1) * ((residue μ j * (N * ((-1)^j.val * d))) * B) := by
      rw [h₄, weight_eq_residue, h₂]
      ring
    _ = _ := by
      rw [h₁, ← h₃]
      change _ = N*S*(den (m-1)*_)
      ring

/-- The integral hook coefficient is a product of one binomial per cell
times a natural q-polynomial, with no hidden denominator. -/
theorem coordinate_product {n : ℕ} (μ : Nat.Partition n) (j : Fin n)
    (hj : j.val < (YoungDiagram.ofPartition μ).rowLen 0) :
    ∃ f : Polynomial ℕ, coordinate μ j =
      Polynomial.eval₂ (Nat.castRingHom RationalFunction) q f *
        cellProduct q t (YoungDiagram.ofPartition μ) j.val := by
  let m := (YoungDiagram.ofPartition μ).rowLen 0
  have hm : j.val < m := hj
  obtain ⟨f,hf⟩ := gaussian_witness j.val (m-j.val-1)
  rw [show j.val+(m-j.val-1) = m-1 by omega] at hf
  refine ⟨f, mul_right_cancel₀ (mul_ne_zero (den_ne_zero j.val) (den_ne_zero (m-j.val-1))) ?_⟩
  rw [mul_right_comm (Polynomial.eval₂ _ _ f), hf]
  exact coordinate_cleared μ j hj

end LeanSF.HKOYEPositivity.Hook

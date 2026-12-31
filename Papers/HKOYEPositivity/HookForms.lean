module

public import Papers.HKOYEPositivity.HookColumns
public import Papers.HKOYEPositivity.HookGaussian
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # The integral hook product before specialization

Each first-row cell is assigned the height of its column and the horizontal
offset from the arm of the hook. Every higher cell is assigned its two
coordinates. All exponents are natural after removing explicit q powers
from the numerator and denominator of a single residue.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Hook

open CoefficientField Finset

/-- The two q-exponents and the t-exponent in the factor of cell c. -/
def powers (D : YoungDiagram) (j : ℕ) (c : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if c.1 = 0 then (c.2-j, j-c.2, D.colLen c.2) else (c.2, 0, c.1)

/-- A binomial with both q-exponents nonnegative. -/
def cellFactor {R : Type*} [CommRing R] (x y : R) (D : YoungDiagram) (j : ℕ) (c : ℕ × ℕ) : R :=
  x ^ (powers D j c).1 - x ^ (powers D j c).2.1 * y ^ (powers D j c).2.2

/-- The contribution of the diagram after the natural q-binomial has been removed. -/
def cellProduct {R : Type*} [CommRing R] (x y : R) (D : YoungDiagram) (j : ℕ) : R :=
  ∏ c ∈ D.cells, cellFactor x y D j c

/-- At a first-row cell the difference of column labels appears as two
ordinary nonnegative powers after cancellation of the common q power. -/
theorem terminal_factor (i j h : ℕ) :
    q^(min i j) * (-(t^h) * tInversion (q^(i-j) - q^(j-i) * t^h)) =
      q^j - q^i * t^h := by
  have ht : t^h ≠ 0 := pow_ne_zero _ (parameter_ne_zero 1)
  rw [map_sub, map_mul, map_pow, map_pow, map_pow, tInversion_t, tInversion_q, inv_pow,
    neg_mul, mul_sub, mul_left_comm (t^h) (q^_), mul_inv_cancel₀ ht, mul_one, neg_sub,
    mul_sub, ← pow_add, mul_left_comm _ (t^h), ← pow_add,
    show min i j + (j-i) = j by omega, show min i j + (i-j) = i by omega, mul_comm (t^h)]

/-- At an internal cell the reciprocal t power is cleared by its row factor. -/
theorem internal_factor (D : YoungDiagram) (j : ℕ) (c : ℕ × ℕ) (hc : c ∈ internalCells D) :
    -(t^c.1) * tInversion (cellFactor q t D j c) = 1-cellParameterWeight c := by
  have ht : t^c.1 ≠ 0 := pow_ne_zero _ (parameter_ne_zero 1)
  simp only [cellFactor, powers, ite_eq_right (mem_filter.mp hc).2, pow_zero, one_mul,
    map_sub, map_pow, tInversion_q, tInversion_t, inv_pow, cellParameterWeight]
  rw [neg_mul, mul_sub, mul_inv_cancel₀ ht, neg_sub, mul_comm]

/-- The total normalizing factor splits into the signed t-powers of
the column ends and the remaining internal cells. -/
theorem normalization_split {n : ℕ} (μ : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (-1 : RationalFunction)^n * t ^ (n + ∑ c ∈ D.cells, c.1) =
      (∏ i ∈ range (D.rowLen 0), -(t^D.colLen i)) * ∏ c ∈ internalCells D, -(t^c.1) := by
  intro D
  rw [← product_terminal D (fun c => -(t^c.1))]
  have hc : D.cells.card = n := YoungDiagram.card_ofPartition μ
  simp only [show ∀ i : ℕ, -(t^i) = (-1)*t^i from fun i => (neg_one_mul _).symm,
    prod_mul_distrib, prod_const, hc, prod_pow_eq_pow_sum, sum_add_distrib, sum_const,
    smul_eq_mul, mul_one]
  rw [Nat.add_comm]

/-- The ordinary polynomial product, expressed in the t-inverted variables
used for the modified evaluation. -/
theorem product_normalization {n : ℕ} (μ : Nat.Partition n) (j : ℕ) :
    let D := YoungDiagram.ofPartition μ
    nodeFactor (D.rowLen 0) j * ((-1 : RationalFunction)^n *
      t^(n + ∑ c ∈ D.cells, c.1) * tInversion (cellProduct q t D j)) =
      (∏ i ∈ range (D.rowLen 0), (q^j-q^i*t^D.colLen i)) *
        ∏ c ∈ internalCells D, (1-cellParameterWeight c) := by
  intro D
  have he := normalization_split μ
  rw [he, cellProduct, product_initial, map_mul, map_prod, map_prod]
  rw [mul_mul_mul_comm (∏ i ∈ range (D.rowLen 0), -(t^D.colLen i)), ← mul_assoc,
    nodeFactor, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl (internal_factor D j))
  intro i _
  exact terminal_factor _ _ _

end LeanSF.HKOYEPositivity.Hook

module

public import Papers.HKOYEPositivity.IntegralCoordinates
public import Papers.HKOYEPositivity.Marked
public import Papers.HKOYEPositivity.LowElementary

/-! # Normalized negative powers and their natural polynomial witnesses

The actual integral coefficients are specialized before normalization.
The cleared equation is also meaningful when x = 1. The polynomial
witness supplies the value at that removable singularity.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction LowDegree

variable {n k : ℕ}

/-- The elementary coordinate polynomial prescribed by the sorted paths. -/
noncomputable def positiveElementary (μ ν : Nat.Partition n) (hk : 1 ≤ k) : Polynomial ℕ :=
  let D := YoungDiagram.ofPartition (sigma μ hk)
  sortedWitness μ hk wordRow (orbitWords (D.rowLen 0) ν)

/-- The Schur witness obtained from the ordinary transpose Kostka matrix. -/
noncomputable def positiveSchur (μ ν : Nat.Partition n) (hk : 1 ≤ k) : Polynomial ℕ :=
  ∑ lam : Nat.Partition n, (kostkaNumber ν.conjugate lam : Polynomial ℕ) *
    positiveElementary μ lam hk

theorem positiveElementary_marks (μ ν : Nat.Partition n) (hk : 1 ≤ k) (j : ℕ) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    (positiveElementary μ ν hk).coeff j =
      Fintype.card {p : MarkedPath D k wordRow (orbitWords (D.rowLen 0) ν) // markWeight p.2 = j} :=
  marked_coeff _ _ wordRow (orbitWords_nodup _ _) j

theorem positiveElementary_at_one (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    (positiveElementary μ ν hk).eval 1 =
      Fintype.card (MarkedPath D k wordRow (orbitWords (D.rowLen 0) ν)) :=
  marked_eval_one _ _ wordRow (orbitWords_nodup _ _)

variable {K : Type*} [Field K]

/-- Evaluation of a natural polynomial in one parameter. -/
noncomputable def naturalAt (x : K) : Polynomial ℕ →+* K :=
  Polynomial.eval₂RingHom (Nat.castRingHom K) x

theorem naturalAt_X (x : K) : naturalAt x Polynomial.X = x :=
  Polynomial.eval₂_X _ _

theorem elementaryPolynomial_eval (x y : K) (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    atParameters x y (elementaryPolynomial μ ν) =
      pathSum x y D wordRow (orbitWords (D.rowLen 0) ν) := by
  simp only [elementaryPolynomial, map_pathSum]
  simp [atParameters]

theorem positiveElementary_eval (x : K) (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    naturalAt x (positiveElementary μ ν hk) =
      positivePathSum x k D wordRow (orbitWords (D.rowLen 0) ν) := by
  simp only [positiveElementary, sortedWitness, map_positivePathSum, naturalAt_X]

theorem sorted_elementary_cleared (x : K) (hx : x ≠ 0) (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    x^(k * rowWeight (YoungDiagram.ofPartition (sigma μ hk))) *
      atParameters x ((x^k)⁻¹) (elementaryPolynomial (sigma μ hk) ν) =
        (x-1)^n * naturalAt x (positiveElementary μ ν hk) := by
  rw [elementaryPolynomial_eval, positiveElementary_eval]
  simpa only [YoungDiagram.card_ofPartition] using
    specialize_pathSum x ((x^k)⁻¹) k (mul_inv_cancel₀ (pow_ne_zero k hx))
      (YoungDiagram.ofPartition (sigma μ hk)) wordRow
      (orbitWords ((YoungDiagram.ofPartition (sigma μ hk)).rowLen 0) ν)
      (fun u hu => (sigma_arm_lt μ hk u hu).le)

theorem sorted_schur_cleared (x : K) (hx : x ≠ 0) (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    x^(k * rowWeight (YoungDiagram.ofPartition (sigma μ hk))) *
      atParameters x ((x^k)⁻¹) (schurPolynomial (sigma μ hk) ν) =
        (x-1)^n * naturalAt x (positiveSchur μ ν hk) := by
  simp only [schurPolynomial, positiveSchur, map_sum, map_mul, map_natCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro lam _
  rw [mul_left_comm, sorted_elementary_cleared x hx μ lam hk, mul_left_comm]

end LeanSF.HKOYEPositivity

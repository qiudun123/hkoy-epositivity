module

public import SymmetricFunctions.RankClearedDifferenceAction

/-! # Initial parts of the cleared Macdonald difference equation -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K : Type*} [Field K] {N r s m n p : ℕ}

/-- Difference denominator on a finite alphabet. -/
noncomputable def den (K : Type*) [Field K] (N : ℕ) : MvPolynomial (Fin N) K :=
  commonDifferenceDenominator Finset.univ X

/-- The cleared weight of the i-th summand. -/
noncomputable def wt (b : K) (i : Fin N) : MvPolynomial (Fin N) K :=
  clearedDifferenceWeight Finset.univ X (C b) i

/-- The initial part of P at the weighted degree of D. -/
noncomputable def lead (w : Fin N → ℕ) (D P : MvPolynomial (Fin N) K) :=
  weightedHomogeneousComponent w (weightedTotalDegree w D) P

/-- The equation with a general denominator D and cleared weights W.
The additive constant and common scalar of the D₀ normalization are removed. -/
def Equation (a c : K) (D : MvPolynomial (Fin N) K)
    (W : Fin N → MvPolynomial (Fin N) K) (P : MvPolynomial (Fin N) K) : Prop :=
  (∑ i, W i * variableRescale i a P) = C c * (D * P)

/-- Eigenvalue of a monomial at the dominant end of the alphabet. -/
def spectrum (a b : K) (e : Fin N → ℕ) : K :=
  ∑ i, b ^ i.val * a ^ e i

variable {a b c : K} {D P Q : MvPolynomial (Fin N) K}
  {W : Fin N → MvPolynomial (Fin N) K}

/-- The unnormalized equation follows from the usual cleared D₀ equation. -/
theorem equation_of_cleared (hb : b ≠ 1)
    (h : clearedDifferenceAction K Finset.univ a b P =
      C (b ^ N + (1-b)*c) * (den K N * P)) :
    Equation a c (den K N) (wt b) P := by
  rw [clearedDifferenceAction, Finset.card_univ, Fintype.card_fin, map_add, map_mul, add_mul,
    ← Finset.mul_sum] at h
  have hh : (C (1-b) : MvPolynomial (Fin N) K) ≠ 0 :=
    C_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hb))
  apply mul_left_cancel₀ hh
  rw [← mul_assoc]
  exact add_left_cancel h

/-- The difference of two solutions is again a solution. -/
theorem Equation.sub (h : Equation a c D W P) (h' : Equation a c D W Q) :
    Equation a c D W (P-Q) := by
  unfold Equation
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib, show (∑ i, W i * variableRescale i a P) =
    C c * (D * P) from h, show (∑ i, W i * variableRescale i a Q) = C c * (D * Q) from h']

/-- Passing to a weighted component at a proved upper bound preserves
the eigenvalue, with weights and denominator replaced by their initial parts. -/
theorem Equation.component (h : Equation a c D W P) (w : Fin N → ℕ)
    (hd : ∀ i, weightedTotalDegree w (W i) ≤ weightedTotalDegree w D)
    (hp : weightedTotalDegree w P ≤ m) :
    Equation a c (lead w D D) (fun i => lead w D (W i)) (weightedHomogeneousComponent w m P) := by
  have he := congrArg (weightedHomogeneousComponent w (weightedTotalDegree w D + m))
    (show (∑ i, W i * variableRescale i a P) = C c * (D * P) from h)
  rw [map_sum, weightedHomogeneousComponent_C_mul,
    weightedComponent_mul_of_bounds K w D P _ _ le_rfl hp] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  rw [weightedComponent_mul_of_bounds K w (W i) _ _ _ (hd i)
    ((weightedTotalDegree_variableRescale_le w i a P).trans hp), weightedComponent_variableRescale]
  rfl

/-- Initial equation for the actual Macdonald and Schur difference weights. -/
theorem Equation.initial (h : Equation a c (den K N) (wt b) P) (w : Fin N → ℕ)
    (hp : weightedTotalDegree w P ≤ m) :
    Equation a c (lead w (den K N) (den K N)) (fun i => lead w (den K N) (wt b i))
      (weightedHomogeneousComponent w m P) :=
  h.component w (fun i => weightedDegree_clearedDifferenceWeight_le K w Finset.univ b i
    (Finset.mem_univ i)) hp

end LeanSF.FiniteKernel.Prefix

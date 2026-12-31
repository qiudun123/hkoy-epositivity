module

public import Papers.HKOYEPositivity.WordHecke
public import Papers.HKOYEPositivity.PathExamples

/-! # The intermediate polynomial identities in Sections 3 and 4 -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

namespace ASEP

open MvPolynomial Finset

variable {K : Type*} [Field K]

/-- The geometric sum for the difference quotient of a pure power. -/
theorem T_power_geometric (q : K) (i b : ℕ) :
    T q i (X i ^ b) = q • (X i ^ b) - (q • X i - X (i+1)) *
      ∑ a ∈ range b, X i ^ a * X (i+1) ^ (b-1-a) := by
  have h : (X i - X (i+1) : MvPolynomial ℕ K) ≠ 0 :=
    sub_ne_zero.mpr fun e => (Nat.ne_of_lt (Nat.lt_succ_self i)) (X_injective e)
  apply mul_left_cancel₀ h
  rw [T_cleared, map_pow, rename_X, Equiv.swap_apply_left,
    mul_sub (X i - X (i+1) : MvPolynomial ℕ K),
    mul_left_comm (X i - X (i+1)) (q • X i - X (i+1)),
    mul_comm (X i - X (i+1) : MvPolynomial ℕ K) (∑ a ∈ range b, X i ^ a * X (i+1) ^ (b-1-a)), geom_sum₂_mul]

/-- The two sums before canceling their shared interior terms. The
first index is shifted by one to run from 1 through b. -/
theorem T_power_separate (q : K) (i b : ℕ) :
    T q i (X i ^ b) =
      q • (X i ^ b) - q • (∑ a ∈ range b, X i ^ (a+1) * X (i+1) ^ (b-(a+1))) +
      ∑ a ∈ range b, X i ^ a * X (i+1) ^ (b-a) := by
  rw [T_power_geometric, sub_mul, sub_sub_eq_add_sub, smul_mul_assoc, add_sub_right_comm,
    Finset.mul_sum, Finset.mul_sum]
  have hx (a : ℕ) :
      (X i : MvPolynomial ℕ K) * (X i ^ a * X (i+1) ^ (b-1-a)) =
        X i ^ (a+1) * X (i+1) ^ (b-(a+1)) := by
    rw [← mul_assoc, ← pow_succ', show b-1-a = b-(a+1) by omega]
  have hy (a : ℕ) (ha : a ∈ range b) :
      (X (i+1) : MvPolynomial ℕ K) * (X i ^ a * X (i+1) ^ (b-1-a)) =
        X i ^ a * X (i+1) ^ (b-a) := by
    have := mem_range.mp ha
    rw [mul_left_comm, ← pow_succ', show b-1-a+1 = b-a by omega]
  simp_rw [hx]
  rw [Finset.sum_congr rfl hy]

end ASEP

namespace PathExamples

/-- Factoring the three contributions in Example 4.4 before reducing
the expression inside the parentheses. -/
theorem five_three_collect {R : Type*} [CommRing R] (q t : R) :
    (q-1)*t*(1-q*t^2)*(1-t) + (q-1)*t*((q-1)*t^2)*(1-t) + (q-1)*(1-t)^2 =
      (q-1)*(1-t)*(t-q*t^3+q*t^3-t^3+1-t) := by
  ring

theorem five_three_cancel {R : Type*} [CommRing R] (q t : R) :
    (q-1)*(1-t)*(t-q*t^3+q*t^3-t^3+1-t) = (q-1)*(1-t)*(1-t^3) := by
  ring

end PathExamples

end LeanSF.HKOYEPositivity

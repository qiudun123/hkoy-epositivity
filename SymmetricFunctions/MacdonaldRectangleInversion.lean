module

public import SymmetricFunctions.MacdonaldRectangleReflection

/-! # Inversion of the finite alphabet and shift weights -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K L : Type*} [Field K] [Field L] {N w m n : ℕ}
  {μ : Nat.Partition n} {ν : Nat.Partition m} {P : MvPolynomial (Fin N) K}

/-- Inverting a tuple and clearing the common monomial on a single term. -/
theorem aeval_reflect_term [Algebra K L] {x : Fin N → L} (hx : ∀ i, x i ≠ 0)
    {d : Fin N →₀ ℕ} (hd : ∀ i, d i ≤ w) (c : K) :
    aeval x (monomial (reflectExp w d) c) =
      (∏ i, x i)^w * aeval (fun i => (x i)⁻¹) (monomial d c) := by
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    mul_left_comm _ (algebraMap K L c), ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [reflectExp, alphabetExponent_apply, pow_sub₀ _ (hx i) (hd i), inv_pow]

/-- Evaluation of the reflected polynomial at nonzero nodes. -/
theorem aeval_reflect [Algebra K L] {x : Fin N → L} (hx : ∀ i, x i ≠ 0)
    (hp : Dominated μ P) (hw : partitionPaddedRow μ 0 ≤ w) :
    aeval x (reflect w P) = (∏ i, x i)^w * aeval (fun i => (x i)⁻¹) P := by
  rw [reflect, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hd => aeval_reflect_term hx (hp.width hw hd) _

/-- Reflection reverses the variable shift and contributes the common scalar aʷ. -/
theorem aeval_rescale_reflect [Algebra K L] {x : Fin N → L} (hx : ∀ i, x i ≠ 0)
    (hp : Dominated μ P) (hw : partitionPaddedRow μ 0 ≤ w)
    {a : K} (ha : a ≠ 0) (i : Fin N) :
    aeval x (variableRescale i a (reflect w P)) =
      (algebraMap K L a)^w * (∏ i, x i)^w *
        aeval (fun j => (x j)⁻¹) (variableRescale i a⁻¹ P) := by
  let y := Function.update x i (algebraMap K L a * x i)
  have hy (j : Fin N) : y j ≠ 0 := by
    by_cases hj : j = i
    · subst j
      simpa only [y, Function.update_self] using
        mul_ne_zero ((map_ne_zero (algebraMap K L)).mpr ha) (hx i)
    rw [show y j = x j from Function.update_of_ne hj _ _]
    exact hx j
  have he : (fun j => (y j)⁻¹) =
      Function.update (fun j => (x j)⁻¹) i (algebraMap K L a⁻¹ * (x i)⁻¹) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [y, mul_comm]
    simp only [y, Function.update_of_ne hj]
  have hprod : ∏ j, y j = algebraMap K L a * ∏ j, x j := by
    rw [show y = _ from rfl, Finset.prod_update_of_mem (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ x (Finset.mem_univ i), mul_assoc, Finset.sdiff_singleton_eq_erase]
  rw [aeval_variableRescale, aeval_reflect hy hp hw, hprod, mul_pow, he, aeval_variableRescale]

/-- Inverse nodes reverse the shift weight up to a common power. -/
theorem differenceWeight_inv {x : Fin N → K} (hx : ∀ i, x i ≠ 0)
    {b : K} (hb : b ≠ 0) (i : Fin N) :
    differenceWeight Finset.univ x b i = b^(N-1) *
      differenceWeight Finset.univ (fun j => (x j)⁻¹) b⁻¹ i := by
  let S := Finset.univ.erase i
  have he : b^(N-1) = ∏ _j ∈ S, b := by simp [S]
  rw [he, differenceWeight, differenceWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have h (a c : K) (ha : a ≠ 0) (hc : c ≠ 0) :
      a⁻¹ - b⁻¹ * c⁻¹ = -(a-b*c)/(a*b*c) := by field_simp; ring
  have h' : (x i)⁻¹ - (x j)⁻¹ = -(x i-x j)/(x i*x j) := by
    field_simp [hx]
    ring
  rw [h _ _ (hx i) (hx j), h', div_div_div_comm, neg_div_neg_eq,
    show x i * b * x j / (x i * x j) = b from by field_simp [hx], mul_div_cancel₀ _ hb]

end LeanSF.FiniteKernel.Prefix

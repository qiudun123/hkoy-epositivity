module

public import SymmetricFunctions.MacdonaldRectangleInversion

/-! # Reflecting the finite difference equation -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K L : Type*} [Field K] [Field L] {N w m n : ℕ}
  {μ : Nat.Partition n} {ν : Nat.Partition m} {P : MvPolynomial (Fin N) K}

/-- The cleared equation is equivalent to its ordinary fraction-field
evaluation when evaluation at the given nodes is injective. -/
theorem equation_at_nodes_iff [Algebra K L] {a b c : K} {x : Fin N → L}
    (hx : Function.Injective x) :
    aeval x (∑ i, wt b i * variableRescale i a P) = aeval x (C c * (den K N * P)) ↔
      (∑ i, differenceWeight Finset.univ x (algebraMap K L b) i *
        aeval x (variableRescale i a P)) = algebraMap K L c * aeval x P := by
  simp only [map_sum, map_mul, aeval_C, wt, den, aeval_clearedDifferenceWeight,
    aeval_commonDifferenceDenominator]
  have he (i : Fin N) : clearedDifferenceWeight Finset.univ x (algebraMap K L b) i =
      commonDifferenceDenominator Finset.univ x *
        differenceWeight Finset.univ x (algebraMap K L b) i :=
    (commonDenominator_mul_differenceWeight _ _ _ hx.injOn _ (Finset.mem_univ i)).symm
  simp only [he, mul_assoc, ← Finset.mul_sum]
  rw [mul_left_comm (algebraMap K L c),
    mul_right_inj' (commonDifferenceDenominator_ne_zero _ _ hx.injOn)]

/-- The factor from node inversion changes the spectral scalar to that
of the complementary label. -/
theorem spectrum_reflect (h : RectangleComplement N w μ ν) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    spectrum a b (rows N ν) = b^(N-1) * a^w * spectrum a⁻¹ b⁻¹ (rows N μ) := by
  rw [spectrum, spectrum, Finset.mul_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  change b ^ i.val * a ^ partitionPaddedRow ν i = b ^ (N-1) * a ^ w *
    (b⁻¹ ^ i.rev.val * a⁻¹ ^ partitionPaddedRow μ i.rev)
  rw [← h.symm.2.2 i, show N - 1 = i.val + i.rev.val by simp only [Fin.rev, Fin.val_mk]; omega,
    pow_add, pow_add, inv_pow, inv_pow]
  field_simp

/-- The complementary exponent transform sends the inverse-parameter
equation to the original equation in the given rectangle. -/
theorem Equation.reflect {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Equation a⁻¹ (spectrum a⁻¹ b⁻¹ (rows N μ)) (den K N) (wt b⁻¹) P)
    (hμ : RectangleComplement N w μ ν) (hp : Dominated μ P) :
    Equation a (spectrum a b (rows N ν)) (den K N) (wt b) (reflect w P) := by
  let L := FractionRing (MvPolynomial (Fin N) K)
  let x : Fin N → L := independentNode K
  let y := fun j => (x j)⁻¹
  have hx : Function.Injective x := independentNode_injective
  have hz (i : Fin N) : x i ≠ 0 := independentNode_ne_zero _
  have hy : Function.Injective y := inv_injective.comp hx
  let B := algebraMap K L b
  let A := algebraMap K L a
  have hB : B ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hb
  unfold Equation at h ⊢
  apply independentNode_aeval_injective
  apply (equation_at_nodes_iff hx).mpr
  have hi := (equation_at_nodes_iff hy).mp (congrArg (aeval y) h)
  rw [spectrum_reflect hμ ha hb, map_mul, map_mul, map_pow, map_pow,
    aeval_reflect hz hp (hμ.width 0)]
  rw [map_inv₀] at hi
  have ht (i : Fin N) :
      differenceWeight Finset.univ x B i * aeval x (variableRescale i a (Prefix.reflect w P)) =
      (B^(N-1) * A^w * (∏ j, x j)^w) *
        (differenceWeight Finset.univ y B⁻¹ i * aeval y (variableRescale i a⁻¹ P)) := by
    rw [differenceWeight_inv hz hB, aeval_rescale_reflect hz hp (hμ.width 0) ha]
    dsimp only [y,A]
    ring
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ht i) ?_
  rw [← Finset.mul_sum, hi]
  dsimp only [A,B]
  ring

end LeanSF.FiniteKernel.Prefix

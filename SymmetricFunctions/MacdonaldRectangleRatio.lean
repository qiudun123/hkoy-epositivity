module

public import SymmetricFunctions.MacdonaldRectangleHooks
public import SymmetricFunctions.MacdonaldRectangleCoordinates

import all Mathlib.RingTheory.OreLocalization.Basic

/-! # The unpaired hooks of a rectangle complement -/

@[expose] public section

namespace LeanSF.CoefficientField.HookRatio

open SymmetricFunction

variable {N w m n : ℕ}

variable {μ : Nat.Partition n} {ν : Nat.Partition m}

/-- On complementary shapes, the internal pair products agree after reversing
and exchanging row indices. -/
theorem pair_complement (h : RectangleComplement N w μ ν) (i j : Fin N) :
    pair μ i j = pair ν j.rev i.rev := by
  have he : partitionPaddedRow μ i - partitionPaddedRow μ j =
      partitionPaddedRow ν j.rev - partitionPaddedRow ν i.rev := by
    have hi := h.2.2 i
    have hj := h.2.2 j
    omega
  have hi : j.val - i.val = i.rev.val - j.rev.val := by simp only [Fin.rev, Fin.val_mk]; omega
  simp only [pair, he, hi]

/-- Thus the whole pair product is invariant under rotation of the complement. -/
theorem pairs_complement (h : RectangleComplement N w μ ν) :
    (∏ i : Fin N, ∏ j : Fin N, pair μ i j) = ∏ i : Fin N, ∏ j : Fin N, pair ν i j := by
  rw [Finset.prod_comm]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  exact Fintype.prod_equiv Fin.revPerm _ _ fun j => pair_complement h j i

/-- A shorter terminal run divides the longer with consecutive exponents. -/
theorem run_extension (l : ℕ) {d e : ℕ} (hd : d ≤ e) :
    run l e = run l d * ∏ j ∈ Finset.range (e-d), (1 - q^(d+j)*t^(l+1)) := by
  unfold run
  conv_lhs => rw [← Nat.add_sub_of_le hd, Finset.prod_range_add]

/-- For nested complements the hook ratio is an ordinary product with
one factor per box in the difference. -/
theorem nested (h : RectangleComplement N w μ ν)
    (hsub : ∀ i : Fin N, partitionPaddedRow ν i ≤ partitionPaddedRow μ i) :
    macdonaldC μ = macdonaldC ν *
      ∏ i : Fin N, ∏ j ∈ Finset.range (partitionPaddedRow μ i - partitionPaddedRow ν i),
        (1-q^(partitionPaddedRow ν i+j)*t^(N-i.val-1+1)) := by
  rw [product μ h.1, product ν h.2.1, pairs_complement h, mul_right_comm _ (∏ _ : Fin N, _)]
  congr 1
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact run_extension _ (hsub i)

/-- The number of residual hooks in the preceding identity. -/
theorem nested_degree (h : RectangleComplement N w μ ν)
    (hsub : ∀ i : Fin N, partitionPaddedRow ν i ≤ partitionPaddedRow μ i) :
    m + (∑ i : Fin N, (partitionPaddedRow μ i - partitionPaddedRow ν i)) = n := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => Nat.add_sub_of_le (hsub i))
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (partitionPaddedRow ν),
    Fin.sum_univ_eq_sum_range (partitionPaddedRow μ), ← partitionRowPrefix,
    ← partitionRowPrefix, partitionRowPrefix_stable μ h.1,
    partitionRowPrefix_stable ν h.2.1] at he
  exact he

end LeanSF.CoefficientField.HookRatio

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Reflecting both labels in a rectangle, with the source complement
contained in the original shape, reduces integral Schur coordinates by
a product of ordinary factors of total length n-m. -/
theorem macdonaldJ_complement_schur {N w n m : ℕ} {μ ν : Nat.Partition n}
    {x y : Nat.Partition m} (h : RectangleComplement N w μ x)
    (h' : RectangleComplement N w ν y)
    (hsub : ∀ i : Fin N, partitionPaddedRow x i ≤ partitionPaddedRow μ i) :
    hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) =
      hallForm RationalFunction (macdonaldJ x) (schur RationalFunction y) *
      ∏ i : Fin N, ∏ j ∈ Finset.range (partitionPaddedRow μ i - partitionPaddedRow x i),
        (1-q^(partitionPaddedRow x i+j)*t^(N-i.val-1+1)) := by
  simp only [macdonaldJ, map_smul, LinearMap.smul_apply, smul_eq_mul,
    macdonaldP_complement_schur h h', HookRatio.nested h hsub, mul_right_comm]

end LeanSF.CoefficientField

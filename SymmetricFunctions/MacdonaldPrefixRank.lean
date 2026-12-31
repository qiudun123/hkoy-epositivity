module

public import SymmetricFunctions.MacdonaldPrefixOperator

/-! # Rank filtration after a decreasing weight filtration -/

@[expose] public section

namespace LeanSF.FiniteKernel.Prefix

open PolynomialWeight MvPolynomial

variable {K : Type*} [Field K] {N r s m n p : ℕ}

/-- Components for two different gradings commute. -/
theorem lead_commute (v w : Fin N → ℕ) (D P : MvPolynomial (Fin N) K) :
    lead v D (lead w D P) = lead w D (lead v D P) := by
  ext d
  simp only [lead, coeff_weightedHomogeneousComponent]
  split_ifs <;> rfl

/-- Taking a component cannot enlarge a weighted degree, even when the
component is taken with respect to a different grading. -/
theorem lead_degree_le (v w : Fin N → ℕ) (D P : MvPolynomial (Fin N) K) :
    weightedTotalDegree v (lead w D P) ≤ weightedTotalDegree v P := by
  rw [weightedTotalDegree]
  apply Finset.sup_le_iff.mpr
  intro d hd
  apply le_weightedTotalDegree
  rw [mem_support_iff] at hd ⊢
  intro h
  simp [lead, coeff_weightedHomogeneousComponent, h] at hd

/-- The top rank and top decreasing-weight degrees are attained together
on the common denominator, since the same member of each pair is maximal. -/
theorem den_degree_add (K : Type*) [Field K] {w : Fin N → ℕ} (hw : Antitone w) :
    weightedTotalDegree (rankWeight N + w) (den K N) =
      weightedTotalDegree (rankWeight N) (den K N) + weightedTotalDegree w (den K N) := by
  simp only [den, weightedDegree_commonDifferenceDenominator, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply]
  rcases le_total i j with hij|hji
  · have h := hw hij
    have hi := show i.val ≤ j.val from hij
    rw [rankWeight_eq, rankWeight_eq]
    omega
  · have h := hw hji
    have hi := show j.val ≤ i.val from hji
    rw [rankWeight_eq, rankWeight_eq]
    omega

/-- In particular the rank degree of the leading denominator is unchanged. -/
theorem lead_den_rank_degree (K : Type*) [Field K] {w : Fin N → ℕ} (hw : Antitone w) :
    weightedTotalDegree (rankWeight N) (lead w (den K N) (den K N)) =
      weightedTotalDegree (rankWeight N) (den K N) := by
  refine le_antisymm (lead_degree_le _ _ _ _) ?_
  let D := den K N
  have hd : D ≠ 0 := polynomial_commonDifferenceDenominator_ne_zero K Finset.univ
  obtain ⟨d, hs, he⟩ := Finset.exists_mem_eq_sup D.support (support_nonempty.mpr hd)
    (Finsupp.weight (rankWeight N + w))
  change weightedTotalDegree (rankWeight N + w) D = _ at he
  rw [den_degree_add K hw] at he
  have he' : Finsupp.weight (rankWeight N + w) d =
      Finsupp.weight (rankWeight N) d + Finsupp.weight w d := by
    simp only [Finsupp.weight_eq_sum, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  rw [he'] at he
  have hv := le_weightedTotalDegree (rankWeight N) hs
  have hw' := le_weightedTotalDegree w hs
  have hew : Finsupp.weight w d = weightedTotalDegree w D := by unfold D at *; omega
  have hev : Finsupp.weight (rankWeight N) d = weightedTotalDegree (rankWeight N) D := by
    unfold D at *
    omega
  have hl : d ∈ (lead w D D).support := by
    rw [mem_support_iff, lead, coeff_weightedHomogeneousComponent, ite_eq_left hew]
    exact mem_support_iff.mp hs
  exact hev.ge.trans (le_weightedTotalDegree (rankWeight N) hl)

/-- The initial solution, followed by taking its own highest rank part,
has a diagonal difference operator. -/
theorem Equation.rank {a b c : K} {P : MvPolynomial (Fin N) K} {w : Fin N → ℕ}
    (hw : Antitone w)
    (h : Equation a c (lead w (den K N) (den K N)) (fun i => lead w (den K N) (wt b i)) P) :
    (∑ i : Fin N, C (b ^ i.val) * variableRescale i a (lead (rankWeight N) P P)) =
      C c * lead (rankWeight N) P P := by
  let D := den K N
  let H := lead w D D
  let v := rankWeight N
  have hv : weightedTotalDegree v H = weightedTotalDegree v D := lead_den_rank_degree K hw
  have hd (i : Fin N) : weightedTotalDegree v (lead w D (wt b i)) ≤ weightedTotalDegree v H :=
    (lead_degree_le v w D _).trans ((weightedDegree_clearedDifferenceWeight_le K v Finset.univ b
      i (Finset.mem_univ i)).trans_eq hv.symm)
  have hinit := h.component v hd (le_refl _)
  have hw' (i : Fin N) : lead v H (lead w D (wt b i)) = C (b ^ i.val) * lead v H H := by
    have hwt : lead v D (wt b i) = C (b ^ i.val) * lead v D D :=
      rankComponent_clearedDifferenceWeight K N i b
    have he (Q : MvPolynomial (Fin N) K) : lead v H Q = lead v D Q := by rw [lead, hv]; rfl
    rw [he, he, lead_commute, hwt, show H = lead w D D from rfl, lead_commute v w D D]
    exact weightedHomogeneousComponent_C_mul _ _ _
  have hD : D ≠ 0 := polynomial_commonDifferenceDenominator_ne_zero K Finset.univ
  have hH : H ≠ 0 := weightedComponent_top_ne_zero K w D hD
  apply mul_left_cancel₀ (show lead v H H ≠ 0 from weightedComponent_top_ne_zero K v H hH)
  change (∑ i, lead v H (lead w D (wt b i)) * variableRescale i a (lead v P P)) =
    C c * (lead v H H * lead v P P) at hinit
  rw [Finset.mul_sum, mul_left_comm (lead v H H) (C c)]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hinit
  rw [hw', mul_comm (C _) (lead v H H), mul_assoc]

end LeanSF.FiniteKernel.Prefix

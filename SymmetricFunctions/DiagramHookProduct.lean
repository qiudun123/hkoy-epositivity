module

public import SymmetricFunctions.ParameterDualPrincipal
public import SymmetricFunctions.StaircaseEvaluation
public import Mathlib.Algebra.Polynomial.Roots
public import SymmetricFunctions.GeometricCompleteClearing
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Hook lengths and the gaps in the Schur alternant exponents -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- In a fixed row, the shifted hook lengths are pairwise distinct. -/
theorem row_hook_injective (D : YoungDiagram) (i : ℕ) :
    Set.InjOn (fun j => diagramArm D (i,j) + diagramLeg D (i,j))
      ↑(Finset.range (D.rowLen i)) := by
  intro j hj k hk he
  have hj' := Finset.mem_range.mp hj
  have hk' := Finset.mem_range.mp hk
  simp only [diagramArm, diagramLeg] at he
  rcases le_total j k with h | h
  · have := D.colLen_anti j k h
    omega
  · have := D.colLen_anti k j h
    omega

/-- A hook length in row i cannot be the gap between the i-th and a
later alternant exponent. The two cases are whether column k reaches row j. -/
theorem row_hook_ne_gap {n N : ℕ} (μ : Nat.Partition n) (i j : Fin N)
    (hij : i < j) (k : ℕ) (hk : k < partitionPaddedRow μ i) :
    let D := YoungDiagram.ofPartition μ
    diagramArm D (i.val,k) + diagramLeg D (i.val,k) ≠
      partitionAlternantExponent μ N i - partitionAlternantExponent μ N j - 1 := by
  intro D
  have hi : i.val < D.colLen k :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hk)
  have hj : j.val < D.colLen k ↔ k < D.rowLen j :=
    YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen
  change k < D.rowLen i at hk
  simp only [diagramArm, diagramLeg, partitionAlternantExponent, partitionPaddedRow, Fin.val_rev]
  unfold D at *
  omega

/-- In each row, hooks and gaps together exhaust all positive integers
up to the alternant exponent. Both lists are indexed from zero. -/
theorem row_hook_gap_product {M : Type*} [CommMonoid M] (F : ℕ → M)
    {n N : ℕ} (μ : Nat.Partition n) (hμ : partitionLength μ ≤ N) (i : Fin N) :
    let D := YoungDiagram.ofPartition μ
    let r := partitionAlternantExponent μ N
    (∏ k ∈ Finset.range (D.rowLen i), F (diagramArm D (i.val,k) + diagramLeg D (i.val,k))) *
      (∏ j ∈ Finset.Ioi i, F (r i - r j - 1)) = ∏ j ∈ Finset.range (r i), F j := by
  intro D r
  let s := (Finset.range (D.rowLen i)).disjSum (Finset.Ioi i)
  let g : ℕ ⊕ Fin N → ℕ := Sum.elim (fun k => diagramArm D (i.val,k) + diagramLeg D (i.val,k))
    (fun j => r i - r j - 1)
  have hr : StrictAnti r := partitionAlternantExponent_strictAnti μ N
  have hinj : Set.InjOn g ↑s := by
    intro a ha b hb he
    cases a <;> cases b
    · exact congrArg Sum.inl (row_hook_injective D i
        (Finset.inl_mem_disjSum.mp ha) (Finset.inl_mem_disjSum.mp hb) he)
    · exact False.elim (row_hook_ne_gap μ i _ (Finset.mem_Ioi.mp (Finset.inr_mem_disjSum.mp hb))
        _ (Finset.mem_range.mp (Finset.inl_mem_disjSum.mp ha)) he)
    · exact False.elim (row_hook_ne_gap μ i _ (Finset.mem_Ioi.mp (Finset.inr_mem_disjSum.mp ha))
        _ (Finset.mem_range.mp (Finset.inl_mem_disjSum.mp hb)) he.symm)
    · rename_i j k
      have hj := hr (Finset.mem_Ioi.mp (Finset.inr_mem_disjSum.mp ha))
      have hk := hr (Finset.mem_Ioi.mp (Finset.inr_mem_disjSum.mp hb))
      change r i - r j - 1 = r i - r k - 1 at he
      exact congrArg Sum.inr (hr.injective (by omega))
  have heq : s.image g = Finset.range (r i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_range]
      cases x with
      | inl k =>
        have hk := Finset.mem_range.mp (Finset.inl_mem_disjSum.mp hx)
        have hc : D.colLen k ≤ N := (D.colLen_anti 0 k (Nat.zero_le _)).trans hμ
        change D.rowLen i - k - 1 + (D.colLen k - i.val - 1) < D.rowLen i + (i.rev : ℕ)
        rw [Fin.val_rev]
        omega
      | inr j =>
        have hj := hr (Finset.mem_Ioi.mp (Finset.inr_mem_disjSum.mp hx))
        change r i - r j - 1 < r i
        omega
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
      unfold s
      rw [Finset.card_disjSum, Finset.card_range, Fin.card_Ioi]
      change D.rowLen i + (i.rev : ℕ) ≤ _
      rw [Fin.val_rev]
      omega
  rw [← heq, Finset.prod_image hinj]
  exact (Finset.prod_disjSum _ _ (fun x => F (g x))).symm

/-- The geometric alternant is a Vandermonde matrix, with the powers
of the later nodes separated from their positive differences. -/
theorem geometricAlternant_det {R : Type*} [CommRing R] (z : R) {N : ℕ}
    (r : Fin N → ℕ) (hr : StrictAnti r) :
    (AlphabetSeries.powerAlternantMatrix (fun i : Fin N => z ^ (i : ℕ)) r).det =
      (∏ i, (z ^ r i) ^ (i : ℕ)) *
        (∏ i, ∏ j ∈ Finset.Ioi i, (1 - z^(r i - r j))) := by
  have hm : AlphabetSeries.powerAlternantMatrix (fun i : Fin N => z ^ (i : ℕ)) r =
      Matrix.vandermonde (fun i => z ^ r i) := by
    ext i j
    exact pow_right_comm z (j : ℕ) (r i)
  have hfac (i : Fin N) :
      ∏ j ∈ Finset.Ioi i, (z ^ r j - z ^ r i) =
        (∏ j ∈ Finset.Ioi i, z ^ r j) * ∏ j ∈ Finset.Ioi i, (1 - z^(r i - r j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (hr (Finset.mem_Ioi.mp hj)).le]
  rw [hm, Matrix.det_vandermonde]
  simp only [hfac, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm' (t' := Finset.univ) (s' := Finset.Iio) (by
    intro i j
    simp only [Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_univ, true_and, and_true])]
  simp only [Finset.prod_const, Fin.card_Iio]

/-- The hook product that occurs in the principal specialization. -/
noncomputable def diagramHookProduct {R : Type*} [CommRing R] (z : R) (D : YoungDiagram) : R :=
  ∏ c ∈ D.cells, (1 - z ^ (diagramArm D c + diagramLeg D c + 1))

/-- Clearing the hook denominator of the geometric alternant leaves
one shifted q-factorial and a power of the node in every row. -/
theorem diagramHookProduct_mul_alternant {R : Type*} [CommRing R] (z : R)
    {n N : ℕ} (μ : Nat.Partition n) (hμ : partitionLength μ ≤ N) :
    let r := partitionAlternantExponent μ N
    diagramHookProduct z (YoungDiagram.ofPartition μ) *
      (AlphabetSeries.powerAlternantMatrix (fun i : Fin N => z ^ (i : ℕ)) r).det =
    ∏ i : Fin N, (z ^ r i) ^ (i : ℕ) * geometricCompleteDenominator R z (r i) := by
  intro r
  let D := YoungDiagram.ofPartition μ
  have hD : diagramHookProduct z D = ∏ i : Fin N, ∏ k ∈ Finset.range (D.rowLen i),
      (1 - z ^ (diagramArm D (i.val,k) + diagramLeg D (i.val,k) + 1)) := by
    rw [diagramHookProduct, prod_diagram_rows _ N hμ,
      Fin.prod_univ_eq_prod_range (fun i => ∏ k ∈ Finset.range (D.rowLen i),
        (1 - z ^ (diagramArm D (i,k) + diagramLeg D (i,k) + 1)))]
  rw [geometricAlternant_det z r (partitionAlternantExponent_strictAnti μ N),
    hD, mul_left_comm, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  have hx := row_hook_gap_product (fun k => 1 - z^(k+1)) μ hμ i
  change _ * (∏ j ∈ Finset.Ioi i, (1 - z ^ (r i - r j - 1 + 1))) =
    geometricCompleteDenominator R z (r i) at hx
  rw [← hx]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [Nat.sub_add_cancel (show 1 ≤ r i - r j by
    have : r j < r i := partitionAlternantExponent_strictAnti μ N (Finset.mem_Ioi.mp hj)
    omega)]

/-- The staircase is the geometric alternant for the empty shape. -/
theorem geometric_staircase_det {R : Type*} [CommRing R] (z : R) (N : ℕ) :
    (AlphabetSeries.powerAlternantMatrix (fun i : Fin N => z ^ (i : ℕ))
      (fun i => (i.rev : ℕ))).det =
    ∏ i : Fin N, (z ^ (i.rev : ℕ)) ^ (i : ℕ) * geometricCompleteDenominator R z i.rev := by
  let μ := Nat.Partition.indiscrete 0
  have hμ := partitionLength_le_degree μ
  have he : (YoungDiagram.ofPartition μ).cells = ∅ :=
    Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition μ)
  have hr : partitionAlternantExponent μ N = fun i => (i.rev : ℕ) := by
    funext i
    rw [partitionAlternantExponent, partitionPaddedRow_eq_zero μ (hμ.trans (Nat.zero_le _)), zero_add]
  have h := diagramHookProduct_mul_alternant z μ (hμ.trans (Nat.zero_le N))
  simpa only [diagramHookProduct, he, Finset.prod_empty, one_mul, hr] using h

/-- The extra factors compared with the staircase are precisely the
individual cells of row i. No division by a node is required. -/
theorem geometric_factorial_row {R : Type*} [CommRing R] (z : R) {N : ℕ}
    (i : Fin N) (m : ℕ) :
    (z ^ (m + (i.rev : ℕ))) ^ (i : ℕ) *
      geometricCompleteDenominator R z (m + (i.rev : ℕ)) =
    (∏ j ∈ Finset.range m, (z ^ (i : ℕ) - z ^ N * z ^ j)) *
      ((z ^ (i.rev : ℕ)) ^ (i : ℕ) * geometricCompleteDenominator R z i.rev) := by
  have hnum : ∏ j ∈ Finset.range m, (z ^ (i : ℕ) - z ^ N * z ^ j) =
      (z ^ (i : ℕ)) ^ m * ∏ j ∈ Finset.range m, (1 - z ^ ((i.rev : ℕ) + j + 1)) := by
    have hc : (z ^ (i : ℕ)) ^ m = ∏ _j ∈ Finset.range m, z ^ (i : ℕ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    rw [mul_sub, mul_one, ← pow_add, ← pow_add, Fin.val_rev,
      show i.val + (N - (i.val+1) + j + 1) = N+j by omega]
  rw [hnum, pow_add, mul_pow, pow_right_comm z m i.val,
    geometricCompleteDenominator, geometricCompleteDenominator, Nat.add_comm m,
    Finset.prod_range_add]
  ring

/-- The finite geometric hook-content identity in a form free of
negative exponents. N is arbitrary above the number of nonempty rows. -/
theorem finite_geometric_schur_hook {R : Type*} [Field R] (z : R)
    (hz : Function.Injective (fun m : ℕ => z^m))
    {n N : ℕ} (μ : Nat.Partition n) (hμ : partitionLength μ ≤ N) :
    diagramHookProduct z (YoungDiagram.ofPartition μ) *
      MvPolynomial.aeval (fun i : Fin N => z ^ (i : ℕ))
        (specialize R N (schur R μ)).val =
    ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (z^c.1 - z^N * z^c.2) := by
  let u := fun i : Fin N => z ^ (i : ℕ)
  have hu : Function.Injective u := fun _ _ h => Fin.ext (hz h)
  have hne := aeval_staircaseAlternant_ne_zero (R := R) u hu
  apply mul_right_cancel₀ hne
  rw [mul_assoc, ← map_mul, specialize_schur_mul_staircaseAlternant _ _ _ hμ,
    aeval_staircaseAlternant, schurAlternant, AlphabetSeries.aeval_powerAlternant]
  unfold u
  rw [diagramHookProduct_mul_alternant z μ hμ, geometric_staircase_det,
    prod_diagram_rows _ N hμ, ← Fin.prod_univ_eq_prod_range
      (fun i => ∏ j ∈ Finset.range ((YoungDiagram.ofPartition μ).rowLen i), (z^i - z^N*z^j)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => geometric_factorial_row z i (partitionPaddedRow μ i)

/-- Polynomial in u obtained by the virtual alphabet (1−u)/(1−z).
The polynomial form permits exact interpolation over infinitely many lengths. -/
noncomputable def geometricDifferencePolynomial (R : Type*) [Field R] [Algebra ℚ R] (z : R) :
    SymmetricFunction R →ₐ[R] Polynomial R :=
  powerEvaluationInto R (Polynomial R) (fun k =>
    (1 - Polynomial.X ^ (k : ℕ)) * Polynomial.C (1 - z^(k : ℕ))⁻¹)

/-- Evaluating u at z^N gives the finite alphabet 1,z,…,z^(N−1). -/
theorem eval_geometricDifferencePolynomial {R : Type*} [Field R] [Algebra ℚ R] (z : R)
    (hz : ∀ k : ℕ+, 1 - z ^ (k : ℕ) ≠ 0) (N : ℕ) (f : SymmetricFunction R) :
    (geometricDifferencePolynomial R z f).eval (z^N) =
      MvPolynomial.aeval (fun i : Fin N => z ^ (i : ℕ)) (specialize R N f).val := by
  let ev := (MvPolynomial.aeval (fun i : Fin N => z ^ (i : ℕ))).comp
    ((MvPolynomial.symmetricSubalgebra (Fin N) R).val.comp (specialize R N))
  suffices h : (Polynomial.aeval (z^N)).comp (geometricDifferencePolynomial R z) = ev by
    have he := DFunLike.congr_fun h f
    rw [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at he
    exact he
  apply power_algHom_ext
  intro k
  simp only [AlgHom.comp_apply, geometricDifferencePolynomial, powerEvaluationInto_powerSum,
    Polynomial.coe_aeval_eq_eval, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ev, Subalgebra.val_apply,
    specialize_powerSum, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
  have hs : ∑ i : Fin N, (z ^ (i : ℕ)) ^ (k : ℕ) =
      ∑ i ∈ Finset.range N, (z ^ (k : ℕ)) ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => pow_right_comm _ _ _)
  rw [hs, pow_right_comm z N, ← geom_sum_mul_neg, mul_assoc, mul_inv_cancel₀ (hz k), mul_one]

/-- The hook-content identity as a polynomial identity in the extra variable. -/
theorem geometricDifferencePolynomial_schur {R : Type*} [Field R] [Algebra ℚ R] (z : R)
    (hz : Function.Injective (fun m : ℕ => z^m)) {n : ℕ} (μ : Nat.Partition n) :
    Polynomial.C (diagramHookProduct z (YoungDiagram.ofPartition μ)) *
      geometricDifferencePolynomial R z (schur R μ) =
    ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (Polynomial.C (z^c.1) - Polynomial.X *
      Polynomial.C (z^c.2)) := by
  have hn (k : ℕ+) : 1 - z ^ (k : ℕ) ≠ 0 :=
    sub_ne_zero.mpr (by
      intro he
      exact k.property.ne (hz (show z^0 = z^(k : ℕ) by rw [pow_zero, he])))
  apply Polynomial.eq_of_infinite_eval_eq
  refine ((Set.Ici_infinite (partitionLength μ)).image hz.injOn).mono ?_
  rintro _ ⟨N,hN,rfl⟩
  change Polynomial.eval _ _ = Polynomial.eval _ _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, eval_geometricDifferencePolynomial z hn]
  exact finite_geometric_schur_hook z hz μ hN

end LeanSF.CoefficientField

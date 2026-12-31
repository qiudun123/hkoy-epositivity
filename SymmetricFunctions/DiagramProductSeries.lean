module

public import SymmetricFunctions.ModifiedHooks
public import SymmetricFunctions.ParameterDualPrincipal
public import SymmetricFunctions.StableSchurTail
import Mathlib.Tactic.Ring

/-! # The elementary generating polynomial of a diagram alphabet -/

@[expose] public section

namespace LeanSF

open SymmetricFunction

variable {R : Type*} [CommRing R]

/-- The ordinary generating polynomial of elementary symmetric functions in a finite alphabet. -/
noncomputable def finiteElementarySeries {N : ℕ} (w : Fin N → R) : Polynomial R :=
  ∏ i, (1 + Polynomial.C (w i) * Polynomial.X)

/-- Elementary generating polynomial of the diagram with cell weights q^j t^i. -/
noncomputable def diagramElementarySeries (q t : R) (D : YoungDiagram) : Polynomial R :=
  ∏ c ∈ D.cells, (1 + Polynomial.C (q^c.2 * t^c.1) * Polynomial.X)

/-- Elementary generating coefficients agree with ordinary finite specialization. -/
theorem finiteElementarySeries_coeff {N : ℕ} (w : Fin N → R) (j : ℕ) :
    (finiteElementarySeries w).coeff j =
      MvPolynomial.aeval w (MvPolynomial.esymm (Fin N) R j) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, ← coeff_prod_one_add_letter,
    Multiset.map_map]
  rfl

/-- The constant term of the ordinary elementary generating polynomial. -/
theorem finiteElementarySeries_zero {N : ℕ} (w : Fin N → R) :
    (finiteElementarySeries w).coeff 0 = 1 := by
  simp [Polynomial.coeff_zero_eq_eval_zero, finiteElementarySeries, Polynomial.eval_prod]

/-- The constant term of the diagram elementary generating polynomial. -/
theorem diagramElementarySeries_zero (q t : R) (D : YoungDiagram) :
    (diagramElementarySeries q t D).coeff 0 = 1 := by
  simp [Polynomial.coeff_zero_eq_eval_zero, diagramElementarySeries, Polynomial.eval_prod]

/-- Rescale all letters of the diagram by the same additional scalar. -/
theorem coeff_rescale_letter (q : R) (P : Polynomial R) (i : ℕ) :
    (Polynomial.compRingHom (Polynomial.C q * Polynomial.X) P).coeff i =
      q^i * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, Polynomial.coeff_add, hp, hr, Polynomial.coeff_add, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    change ((Polynomial.C a).comp _ * Polynomial.X.comp _ ^n).coeff i = _
    rw [Polynomial.C_comp, Polynomial.X_comp]
    rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : n = i
    · rw [hi, ite_eq_left rfl, ite_eq_left rfl, mul_comm]
    · simp [Ne.symm hi]

private theorem diagramElementarySeries_row (q w : R) (a : ℕ) :
    (∏ j ∈ Finset.range a, (1 + Polynomial.C (q^j * w) * Polynomial.X)) *
        (1 + Polynomial.C (q^a*w) * Polynomial.X) =
      (∏ j ∈ Finset.range a, Polynomial.compRingHom (Polynomial.C q * Polynomial.X)
        (1 + Polynomial.C (q^j*w) * Polynomial.X)) *
        (1 + Polynomial.C w * Polynomial.X) := by
  let F := fun j : ℕ => 1 + Polynomial.C (q^j*w) * Polynomial.X
  have h (j : ℕ) : Polynomial.compRingHom (Polynomial.C q * Polynomial.X) (F j) = F (j+1) := by
    unfold F
    rw [map_add, map_one, map_mul]
    change 1 + (Polynomial.C _).comp _ * Polynomial.X.comp _ = _
    rw [Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, pow_succ, mul_right_comm]
  rw [← Finset.prod_range_succ, Finset.prod_range_succ']
  simp only [pow_zero, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (h i).symm

/-- Telescoping each row yields an exact polynomial identity relating the initial
and terminal letters to all cells. -/
theorem diagramElementarySeries_terminal (q t : R) (D : YoungDiagram) (N : ℕ)
    (hN : D.colLen 0 ≤ N) :
    diagramElementarySeries q t D *
        finiteElementarySeries (fun i : Fin N => q ^ D.rowLen i * t ^ i.val) =
      Polynomial.compRingHom (Polynomial.C q * Polynomial.X) (diagramElementarySeries q t D) *
        finiteElementarySeries (fun i : Fin N => t ^ i.val) := by
  unfold diagramElementarySeries finiteElementarySeries
  rw [CoefficientField.prod_diagram_rows _ _ hN,
    Fin.prod_univ_eq_prod_range (fun i => 1 + Polynomial.C (q ^ D.rowLen i * t ^ i) * Polynomial.X),
    Fin.prod_univ_eq_prod_range (fun i => 1 + Polynomial.C (t ^ i) * Polynomial.X),
    map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_prod]
  exact diagramElementarySeries_row q (t ^ i) (D.rowLen i)

/-- Transposition exchanges the two parameters, without using any characteristic assumption. -/
theorem diagramElementarySeries_transpose (q t : R) (D : YoungDiagram) :
    diagramElementarySeries t q D.transpose = diagramElementarySeries q t D := by
  unfold diagramElementarySeries
  refine Finset.prod_bij' (fun c _ => c.swap) (fun c _ => c.swap) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    exact YoungDiagram.mem_transpose.mp hc
  · intro c hc
    exact YoungDiagram.mem_transpose.mpr (show c.swap.swap ∈ D by rw [Prod.swap_swap]; exact hc)
  · intro c _
    exact Prod.swap_swap c
  · intro c _
    exact Prod.swap_swap c
  · intro c _
    simp only [Prod.fst_swap, Prod.snd_swap, mul_comm (t ^ _)]

/-- Map the elementary diagram polynomial along any coefficient homomorphism. -/
theorem diagramElementarySeries_map {S : Type*} [CommRing S] (φ : R →+* S)
    (q t : R) (D : YoungDiagram) :
    (diagramElementarySeries q t D).map φ = diagramElementarySeries (φ q) (φ t) D := by
  unfold diagramElementarySeries
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro c _
  rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, map_mul, map_pow, map_pow]

/-- Evaluation at all cells of a diagram, defined by the elementary generators.
This definition works over an arbitrary commutative ring. -/
noncomputable def diagramEvaluation (q t : R) (D : YoungDiagram) :
    SymmetricFunction R →ₐ[R] R :=
  MvPolynomial.aeval fun i => (diagramElementarySeries q t D).coeff (i+1)

/-- Ordinary diagram evaluation commutes with any change of coefficients. -/
theorem diagramEvaluation_map {S : Type*} [CommRing S] (φ : R →+* S)
    (q t : R) (D : YoungDiagram) (f : SymmetricFunction R) :
    diagramEvaluation (φ q) (φ t) D (MvPolynomial.map φ f) =
      φ (diagramEvaluation q t D f) := by
  have h : (diagramEvaluation (φ q) (φ t) D).toRingHom.comp (MvPolynomial.map φ) =
      φ.comp (diagramEvaluation q t D).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [diagramEvaluation]
    · intro i
      rw [RingHom.comp_apply, MvPolynomial.map_X, RingHom.comp_apply]
      change diagramEvaluation _ _ _ (MvPolynomial.X i) = φ (diagramEvaluation _ _ _ (MvPolynomial.X i))
      rw [diagramEvaluation, diagramEvaluation, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        ← Polynomial.coeff_map, diagramElementarySeries_map]
  exact DFunLike.congr_fun h f

/-- Applying the transposed shape amounts to swapping q and t. -/
theorem diagramEvaluation_transpose (q t : R) (D : YoungDiagram) :
    diagramEvaluation t q D.transpose = diagramEvaluation q t D := by
  unfold diagramEvaluation
  rw [diagramElementarySeries_transpose]

namespace CoefficientField

/-- On the independent parameters the integral elementary evaluation agrees with
the scalar plethystic alphabet B defined via the coefficient Adams operations. -/
theorem diagramEvaluation_eq_diagramAlphabet (D : YoungDiagram) :
    diagramEvaluation q t D = diagramAlphabet D := by
  let s := D.cells
  let e := s.equivFin.symm
  let w : Fin s.card → RationalFunction := fun i => cellParameterWeight (e i).val
  let φ := (MvPolynomial.aeval w).comp
    ((MvPolynomial.symmetricSubalgebra (Fin s.card) RationalFunction).val.comp
      (specialize RationalFunction s.card))
  have hφ : diagramAlphabet D = φ := by
    apply power_algHom_ext
    intro k
    rw [diagramAlphabet_powerSum]
    change ∑ c ∈ s, cellParameterWeight c ^ (k : ℕ) =
      MvPolynomial.aeval w (specialize RationalFunction s.card (powerSum RationalFunction k)).val
    rw [specialize_powerSum, MvPolynomial.psum, map_sum]
    simp only [map_pow, MvPolynomial.aeval_X]
    rw [← Finset.sum_attach, Finset.attach_eq_univ]
    exact (e.sum_comp (fun c => cellParameterWeight c.val ^ (k : ℕ))).symm
  rw [hφ]
  ext i : 1
  rw [diagramEvaluation, MvPolynomial.aeval_X]
  change _ = MvPolynomial.aeval w
    (specialize RationalFunction s.card (elementary RationalFunction (i+1))).val
  rw [specialize_elementary]
  change _ = MvPolynomial.aeval w (MvPolynomial.esymm (Fin s.card) RationalFunction (i+1))
  rw [← finiteElementarySeries_coeff]
  apply congrArg (fun p : Polynomial RationalFunction => p.coeff (i+1))
  unfold diagramElementarySeries finiteElementarySeries
  rw [← Finset.prod_attach, Finset.attach_eq_univ]
  exact (e.prod_comp (fun c => 1 + Polynomial.C (cellParameterWeight c.val) * Polynomial.X)).symm

end CoefficientField

end LeanSF

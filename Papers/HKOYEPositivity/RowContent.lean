module

public import Papers.HKOYEPositivity.GeneralBlocks
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Content blocks for one-row integral Macdonald polynomials

We remove q raised to the row moment from the ordinary natural polynomial
witness of the q-hook quotient. This cancels all possible negative powers in
the content product *before* passing to the Laurent ring. No assumption on
the divisibility of a rational-function specialization is needed.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Certificate

/-- The hook denominator has constant term one and is coprime to the indeterminate. -/
theorem hook_coprime (D : YoungDiagram) :
    IsCoprime (Polynomial.X : Polynomial ℚ) (diagramHookProduct Polynomial.X D) := by
  let H := diagramHookProduct (Polynomial.X : Polynomial ℚ) D
  have hz : Polynomial.X ∣ 1 - H := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_one_zero,
      Polynomial.coeff_zero_eq_eval_zero]
    simp [H, diagramHookProduct, Polynomial.eval_prod]
  obtain ⟨u,hu⟩ := hz
  exact ⟨u, 1, by rw [one_mul, mul_comm u, ← hu, sub_add_cancel]⟩

/-- All powers of q required by the row moment divide the q-hook numerator
as a natural polynomial, with no subtraction of coefficients. -/
theorem hook_quotient_shift {n : ℕ} (μ : Nat.Partition n) (p : Polynomial ℕ)
    (hp : Polynomial.eval₂ (Nat.castRingHom RationalFunction) q p = tableauHookQuotient μ) :
    Polynomial.X ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) ∣ p := by
  let D := YoungDiagram.ofPartition μ
  let d := ∑ c ∈ D.cells, c.1
  let r := p.map (Nat.castRingHom ℚ)
  have he : r * diagramHookProduct (Polynomial.X : Polynomial ℚ) D =
      Polynomial.X ^ d * geometricCompleteDenominator (Polynomial ℚ) Polynomial.X n := by
    have hi : Function.Injective (Polynomial.aeval (R := ℚ) q) :=
      transcendental_iff_injective.mp (parameter_algebraicIndependent.transcendental 0)
    apply hi
    have hr : Polynomial.aeval q r = tableauHookQuotient μ := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      rw [Subsingleton.elim ((algebraMap ℚ RationalFunction).comp (Nat.castRingHom ℚ))
        (Nat.castRingHom RationalFunction)]
      exact hp
    rw [map_mul, hr, map_mul, map_pow, Polynomial.aeval_X]
    simp only [diagramHookProduct, geometricCompleteDenominator, map_prod, map_sub, map_one,
      map_pow, Polynomial.aeval_X]
    exact div_mul_cancel₀ _ (diagramHookProduct_q_ne_zero D)
  have hd : Polynomial.X ^ d ∣ r :=
    (hook_coprime D).pow_left.dvd_of_dvd_mul_right
      ⟨geometricCompleteDenominator (Polynomial ℚ) Polynomial.X n, he⟩
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  have hz := Polynomial.X_pow_dvd_iff.mp hd i hi
  simpa [r, Polynomial.coeff_map] using hz

/-- One block from each nonempty column. The starts are 0,1,2,… . -/
def contentBlock (j h : ℕ) : Block where
  b := 1
  c := j
  r := max 1 h
  b_pos := le_rfl
  c_lower := by omega
  r_pos := le_max_left _ _

/-- The ordered factors of the single-row coordinate are grouped by column. -/
def contentBlocks (D : YoungDiagram) : List Block :=
  (List.range (D.rowLen 0)).map fun j => contentBlock j (D.colLen j)

/-- Every column counted by the first row is nonempty. -/
theorem column_nonempty (D : YoungDiagram) {j : ℕ} (hj : j < D.rowLen 0) : 0 < D.colLen j :=
  YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)

/-- The sum of the column lengths is the size of the diagram. -/
theorem content_length {n : ℕ} (μ : Nat.Partition n) :
    totalLength (contentBlocks (YoungDiagram.ofPartition μ)) = n := by
  let D := YoungDiagram.ofPartition μ
  rw [totalLength, contentBlocks, List.map_map]
  have hs := (mem_partitionLists.mp (partitionRows_mem μ.conjugate)).1
  refine Eq.trans ?_ hs
  rw [partitionRows, partitionDiagram_conjugate, YoungDiagram.rowLens,
    YoungDiagram.colLen_transpose]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [YoungDiagram.rowLen_transpose]
  exact max_eq_right (show 1 ≤ D.colLen j from column_nonempty D (List.mem_range.mp hj))

/-- The independent signed contents are exactly the product of consecutive blocks. -/
theorem content_product (D : YoungDiagram) :
    (∏ c ∈ D.cells, (1 - monomial ((c.2 : ℤ)-c.1) 1)) = blockProduct (contentBlocks D) := by
  have hf : ∀ c ∈ D.cells, c.2 ∈ Finset.range (D.rowLen 0) := by
    intro c hc
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp
      (D.up_left_mem (Nat.zero_le _) (le_refl _) hc))
  rw [← Finset.prod_fiberwise_of_maps_to hf, blockProduct, contentBlocks, List.map_map,
    ← List.toFinset_range, List.prod_toFinset _ List.nodup_range]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  change (∏ c ∈ D.col j, (1 - monomial ((c.2 : ℤ)-c.1) 1)) =
    (contentBlock j (D.colLen j)).polynomial
  rw [YoungDiagram.col_eq_prod]
  have hm : 1 ≤ D.colLen j := column_nonempty D (List.mem_range.mp hj)
  simp only [Finset.prod_product, Finset.prod_singleton, Block.polynomial, contentBlock,
    max_eq_right hm]

/-- An integral representative of the content product times the row moment. -/
noncomputable def clearedContents (D : YoungDiagram) : Certificate.Poly :=
  ∏ c ∈ D.cells, (Polynomial.C (Polynomial.X ^ c.1) - Polynomial.X *
    Polynomial.C (Polynomial.X ^ c.2))

/-- The q powers supplying nonnegative integral exponents in the representative. -/
theorem realize_clearedContents (D : YoungDiagram) :
    realize (clearedContents D) = q ^ (∑ c ∈ D.cells, c.1) *
      ∏ c ∈ D.cells, (1 - q ^ ((c.2 : ℤ) - c.1) * t) := by
  rw [clearedContents, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro c _
  rw [map_sub, map_mul, realize_q, realize_q, realize_t, cell_content_factor]

/-- An ordinary q-power gives a Laurent monomial of the same degree. -/
theorem extend_q_power (i : ℕ) :
    extendCoeffs (Polynomial.C (Polynomial.X ^ i)) = monomial i 0 := by
  simp [extendCoeffs, intLaurent, monomial]
  rw [← map_pow, LaurentPolynomial.T_pow, mul_one]

/-- The nonnegative powers can be distributed to the individual cells. -/
theorem extend_clearedContents (D : YoungDiagram) :
    extendCoeffs (clearedContents D) =
      monomial (∑ c ∈ D.cells, c.1 : ℕ) 0 * blockProduct (contentBlocks D) := by
  have hp : (∏ c ∈ D.cells, monomial c.1 0) = monomial (∑ c ∈ D.cells, c.1 : ℕ) 0 := by
    generalize D.cells = S
    induction S using Finset.induction_on with
    | empty => simp [monomial]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul, Nat.cast_add]
  have ht : extendCoeffs Polynomial.X = monomial 0 1 := by simp [extendCoeffs, monomial]
  rw [clearedContents, map_prod, ← hp, ← content_product, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro c _
  rw [map_sub, map_mul, ht, extend_q_power, extend_q_power, mul_sub, mul_one,
    monomial_mul, monomial_mul, zero_add, add_sub_cancel, zero_add]

/-- Adding two expansions concatenates their lists. -/
theorem HasBlockExpansion.add {n : ℕ} {p r : Bivariate} (hp : HasBlockExpansion n p)
    (hr : HasBlockExpansion n r) : HasBlockExpansion n (p+r) := by
  obtain ⟨l,rfl⟩ := hp
  obtain ⟨k,rfl⟩ := hr
  exact ⟨l++k, by rw [List.map_append, List.sum_append]⟩

/-- Distribute a natural q-polynomial over a shifted product. -/
theorem expansion_times_natural {n : ℕ} (l : List Block) (hl : totalLength l = n)
    (a : ℤ) (p : Polynomial ℕ) :
    HasBlockExpansion n (extendCoeffs (Polynomial.C (p.map (Nat.castRingHom ℤ))) *
      (monomial a 0 * blockProduct l)) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [Polynomial.map_add, map_add, map_add, add_mul]
    exact hp.add hr
  | monomial i b =>
    by_cases hb : b = 0
    · simpa [hb] using zero_hasBlockExpansion n
    have h : extendCoeffs (Polynomial.C
          ((Polynomial.monomial i b).map (Nat.castRingHom ℤ))) =
        scalar b * monomial i 0 := by
      rw [Polynomial.map_monomial]
      have he := extend_atom (b : ℤ) i 0
      simpa [Expr.atom] using he
    rw [h, ← mul_assoc, mul_assoc (scalar _) (monomial _ _) (monomial _ _),
      monomial_mul, zero_add]
    refine ⟨[⟨↑b,Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb), (i : ℤ)+a, 0,l,hl⟩], ?_⟩
    simp [BlockTerm.polynomial, scalar]

/-- The last step of the earlier draft's row case, using only the natural polynomial
witness for the tableau generating function. -/
theorem BlockCase.row_of_tableau {n : ℕ} (μ : Nat.Partition n)
    (h : ∃ p : Polynomial ℕ,
      Polynomial.eval₂ (Nat.castRingHom RationalFunction) q p = tableauHookQuotient μ) :
    BlockCase (Nat.Partition.indiscrete n) μ := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨r,rfl⟩ := hook_quotient_shift μ p hp
  let D := YoungDiagram.ofPartition μ
  refine ⟨Polynomial.C (r.map (Nat.castRingHom ℤ)) * clearedContents D, ?_, ?_⟩
  · have he : realize (Polynomial.C (r.map (Nat.castRingHom ℤ))) =
        Polynomial.eval₂ (Nat.castRingHom RationalFunction) q r := by
      rw [realize, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_map, Subsingleton.elim
          ((Int.castRingHom RationalFunction).comp (Nat.castRingHom ℤ)) (Nat.castRingHom RationalFunction)]
    rw [map_mul, he, realize_clearedContents, macdonaldJ_singleRow_schur, ← hp,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, ← mul_assoc, mul_comm _ (q ^ _)]
  · rw [map_mul, extend_clearedContents]
    exact expansion_times_natural _ (content_length μ) _ _

end LeanSF.HKOYEPositivity

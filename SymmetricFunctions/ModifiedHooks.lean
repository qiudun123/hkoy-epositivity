module

public import SymmetricFunctions.ModifiedOneMinus
public import SymmetricFunctions.DiagramAlphabet
public import SymmetricFunctions.SchurHall
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.Roots
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Hook coordinates from evaluation on a virtual difference -/

@[expose] public section

namespace LeanSF

/-- A partition is a hook if it is nonempty and all rows after the first have length one. -/
def IsHookPartition {n : ℕ} (μ : Nat.Partition n) : Prop :=
  0 < partitionLength μ ∧ ∀ i : Fin (partitionLength μ), 0 < i.val → partitionRow μ i = 1


/-- The hook (n-r,1^r), with exactly r cells strictly below the corner. -/
def hookPartition (n r : ℕ) (hr : r < n) : Nat.Partition n where
  parts := (n-r) ::ₘ Multiset.replicate r 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with hi | hi
    · omega
    · rw [(Multiset.mem_replicate.mp hi).2]; exact Nat.one_pos
  parts_sum := by
    rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one, Nat.sub_add_cancel hr.le]

/-- The nonempty rows of the hook have lengths n-r followed by r ones. -/
theorem hookPartition_rows (n r : ℕ) (hr : r < n) :
    List.ofFn (partitionRow (hookPartition n r hr)) = (n-r) :: List.replicate r 1 := by
  rw [partitionRow_ofFn, YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  change ((n-r) ::ₘ Multiset.replicate r 1).sort (· ≥ ·) = _
  rw [Multiset.sort_cons]
  · congr 1
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, fun b hb => ?_⟩
    exact (Multiset.mem_replicate.mp ((Multiset.mem_sort _).mp hb)).2
  · intro b hb
    rw [(Multiset.mem_replicate.mp hb).2]
    omega

/-- Length of the explicit hook, including the one-row case. -/
theorem partitionLength_hookPartition (n r : ℕ) (hr : r < n) :
    partitionLength (hookPartition n r hr) = r+1 := by
  rw [partitionLength_eq_card]
  simp [hookPartition]

/-- The constructed partition has no cells in the second column beyond row one. -/
theorem hookPartition_isHook (n r : ℕ) (hr : r < n) : IsHookPartition (hookPartition n r hr) := by
  refine ⟨by rw [partitionLength_hookPartition]; omega, ?_⟩
  intro i hi
  let μ := hookPartition n r hr
  have hi' : i.val < (List.ofFn (partitionRow μ)).length := by rw [List.length_ofFn]; exact i.isLt
  have h : partitionRow μ i = (List.ofFn (partitionRow μ))[i.val] := (List.getElem_ofFn hi').symm
  change partitionRow μ i = 1
  rw [h]
  have hrow : List.ofFn (partitionRow μ) = (n-r) :: List.replicate r 1 :=
    hookPartition_rows n r hr
  simp only [hrow]
  obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp only [he, List.getElem_cons_succ, List.getElem_replicate]

/-- For a fixed degree a hook is determined by its length. -/
theorem IsHookPartition.eq_hookPartition {n r : ℕ} {μ : Nat.Partition n}
    (hμ : IsHookPartition μ) (hr : r < n) (hl : partitionLength μ = r+1) :
    μ = hookPartition n r hr := by
  let a := partitionRow μ (Fin.cast hl.symm 0)
  have hrows : List.ofFn (partitionRow μ) = a :: List.replicate r 1 := by
    rw [List.ofFn_congr hl, List.ofFn_succ]
    have h : (fun i : Fin r => partitionRow μ (Fin.cast hl.symm i.succ)) =
        fun _ : Fin r => 1 := funext fun i => hμ.2 _ (Nat.succ_pos _)
    rw [h, List.ofFn_const]
  have hs := partitionRow_sum μ
  rw [← List.sum_ofFn, hrows, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one] at hs
  apply Nat.Partition.ext
  rw [← partitionRow_multiset μ, ← partitionRow_multiset (hookPartition n r hr),
    hrows, hookPartition_rows, show a = n-r by omega]

namespace SymmetricFunction

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Every strictly positive Jacobi--Trudi index gives the same entry at 1-u. -/
theorem oneMinusLetter_completeInt_pos (u : R) {j : ℤ} (hj : 0 < j) :
    oneMinusLetter R u (completeInt R j) = 1 - u := by
  obtain ⟨r,hr⟩ : ∃ r : ℕ, j = ↑(r+1) := ⟨j.toNat-1, by omega⟩
  rw [hr, completeInt_natCast]
  exact oneAlphabet_difference_complete_succ R u r

/-- A diagram containing a two-by-two square has two identical rows after
specializing its Jacobi--Trudi determinant at 1-u. -/
theorem oneMinusLetter_schur_nonhook (u : R) {n : ℕ} (μ : Nat.Partition n)
    (hn : 0 < n) (hμ : ¬ IsHookPartition μ) :
    oneMinusLetter R u (schur R μ) = 0 := by
  have hlen := CoefficientField.partitionLength_pos_of_degree_pos μ hn
  have hbad : ¬ ∀ i : Fin (partitionLength μ), 0 < i.val → partitionRow μ i = 1 :=
    fun h => hμ ⟨hlen,h⟩
  push Not at hbad
  obtain ⟨i, hi, hn1⟩ := hbad
  let a : Fin (partitionLength μ) := ⟨0,hlen⟩
  let b : Fin (partitionLength μ) := ⟨1,by omega⟩
  have hb : 1 < partitionRow μ b :=
    lt_of_lt_of_le (by have := partitionRow_pos μ i; omega) (partitionRow_antitone μ
      (show b ≤ i by exact hi))
  have ha := partitionRow_pos μ a
  rw [schur, AlgHom.map_det]
  apply Matrix.det_zero_of_row_eq (show a ≠ b by exact fun h => Nat.zero_ne_one (congrArg Fin.val h))
  funext j
  change oneMinusLetter R u (completeInt R ((partitionRow μ a : ℤ) - 0 + (j : ℕ))) =
    oneMinusLetter R u (completeInt R ((partitionRow μ b : ℤ) - 1 + (j : ℕ)))
  rw [oneMinusLetter_completeInt_pos R u (by omega), oneMinusLetter_completeInt_pos R u (by omega)]

/-- For a hook, subtracting each column from the next leaves a lower
triangular matrix with diagonal 1-u, -u, ..., -u. -/
theorem oneMinusLetter_schur_hook (u : R) {n r : ℕ} (μ : Nat.Partition n)
    (hμ : IsHookPartition μ) (hr : partitionLength μ = r + 1) :
    oneMinusLetter R u (schur R μ) = (1 - u) * (-u) ^ r := by
  let e := finCongr hr.symm
  let A : Matrix (Fin (r+1)) (Fin (r+1)) R := fun i j =>
    oneMinusLetter R u (completeInt R ((partitionRow μ (e i) : ℤ) - i.val + j.val))
  let B : Matrix (Fin (r+1)) (Fin (r+1)) R :=
    fun i => Fin.cases (A i 0) (fun j => A i j.succ - A i j.castSucc)
  have hdet : A.det = B.det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1)
    · intro i
      simp [B]
    intro i j
    simp [B]
  have htop (i j : Fin (r+1)) (h : i ≤ j) : A i j = 1 - u := by
    apply oneMinusLetter_completeInt_pos
    have := partitionRow_pos μ (e i)
    omega
  have hlow : B.IsLowerTriangular := by
    intro i j hij
    cases j using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge (Fin.zero_le i) hij)
    | succ j =>
      simp only [B, Fin.cases_succ]
      rw [htop i j.succ (le_of_lt hij), htop i j.castSucc (show i.val ≤ j.val from Nat.le_of_lt_succ hij), sub_self]
  have hs (i : Fin r) : B i.succ i.succ = -u := by
    have hi : partitionRow μ (e i.succ) = 1 := hμ.2 (e i.succ) (by exact Nat.succ_pos _)
    have h : A i.succ i.castSucc = 1 := by
      dsimp only [A]
      rw [hi, show (↑(1 : ℕ) : ℤ) - ↑i.succ.val + ↑i.castSucc.val = 0 by
        change (↑(1 : ℕ) : ℤ) - ↑(i.val+1) + ↑i.val = 0
        omega]
      simp [completeInt]
    simp only [B, Fin.cases_succ, htop _ _ le_rfl, h]
    ring
  rw [schur, AlgHom.map_det, ← Matrix.det_submatrix_equiv_self e]
  change A.det = _
  rw [hdet, Matrix.det_of_isLowerTriangular B hlow, Fin.prod_univ_succ]
  simp only [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [B, Fin.cases_zero, htop _ _ le_rfl]

omit [Algebra ℚ R] in
/-- Coefficients of the product over an actual finite alphabet. -/
theorem coeff_prod_one_add_letter (s : Multiset R) (r : ℕ) :
    ((s.map (fun x => 1 + Polynomial.C x * Polynomial.X)).prod).coeff r = s.esymm r := by
  induction s using Multiset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Multiset.esymm_of_card_lt (by simp)]
      simp [Polynomial.coeff_one]
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, mul_assoc,
      Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases r with
    | zero => simp [ih]
    | succ r => rw [Polynomial.coeff_X_mul, ih, ih, AlphabetSeries.esymm_cons]

end SymmetricFunction

namespace CoefficientField

open SymmetricFunction

/-- Finite interpretation of the virtual spectral alphabet B-1 when the
diagram has a cell. The cardinality of the remaining alphabet can be zero. -/
theorem diagramPrimeAlphabet_coeff_product (D : YoungDiagram) (hD : 0 < D.card) (r : ℕ) :
    (∏ c ∈ D.cells.erase (0,0), (1 + Polynomial.C (cellParameterWeight c) *
      Polynomial.X)).coeff r = diagramPrimeAlphabet D (elementary RationalFunction r) := by
  let s := D.cells.erase (0,0)
  let e := s.equivFin.symm
  let w : Fin s.card → RationalFunction := fun i => cellParameterWeight (e i).val
  let φ := (MvPolynomial.aeval w).comp
    ((MvPolynomial.symmetricSubalgebra (Fin s.card) RationalFunction).val.comp
      (specialize RationalFunction s.card))
  have hφ : diagramPrimeAlphabet D = φ := by
    apply power_algHom_ext
    intro k
    rw [diagramPrimeAlphabet_powerSum_of_pos D hD]
    change ∑ c ∈ s, cellParameterWeight c ^ (k : ℕ) =
      MvPolynomial.aeval w (specialize RationalFunction s.card (powerSum RationalFunction k)).val
    rw [specialize_powerSum, MvPolynomial.psum, map_sum]
    simp only [map_pow, MvPolynomial.aeval_X]
    rw [← Finset.sum_attach, Finset.attach_eq_univ]
    exact (e.sum_comp (fun c => cellParameterWeight c.val ^ (k : ℕ))).symm
  rw [hφ]
  change _ = MvPolynomial.aeval w
    (specialize RationalFunction s.card (elementary RationalFunction r)).val
  rw [specialize_elementary]
  change _ = MvPolynomial.aeval w (MvPolynomial.esymm (Fin s.card) RationalFunction r)
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm,
    ← coeff_prod_one_add_letter, Multiset.map_map]
  change _ = (∏ i : Fin s.card, (1 + Polynomial.C (w i) * Polynomial.X)).coeff r
  rw [← Finset.prod_attach, Finset.attach_eq_univ]
  exact congrArg (fun p : Polynomial RationalFunction => p.coeff r)
    (e.prod_comp (fun c => 1 + Polynomial.C (cellParameterWeight c.val) * Polynomial.X)).symm

open scoped Classical in
/-- The generating polynomial of hook Schur coordinates is the product
over all cell weights except the initial one. -/
theorem modifiedMacdonald_hook_poly {n : ℕ} (μ : Nat.Partition n) (hn : 0 < n) :
    ∑ lam : Nat.Partition n, (if IsHookPartition lam then
      Polynomial.C (hallForm RationalFunction (modifiedMacdonald μ) (schur RationalFunction lam))
        * Polynomial.X ^ (partitionLength lam - 1) else 0)
    = ∏ c ∈ (YoungDiagram.ofPartition μ).cells.erase (0,0),
        (1 + Polynomial.C (cellParameterWeight c) * Polynomial.X) := by
  have hne : (1 + Polynomial.X : Polynomial RationalFunction) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (0 : RationalFunction)) h
    simp at this
  let : Infinite RationalFunction := Infinite.of_injective (Nat.cast : ℕ → RationalFunction) Nat.cast_injective
  apply mul_left_cancel₀ hne
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      Finset.mul_sum]
  trans oneMinusLetter RationalFunction (-x) (modifiedMacdonald μ)
  · have he : modifiedMacdonald μ = ∑ lam : Nat.Partition n,
        (hallForm RationalFunction (modifiedMacdonald μ) (schur RationalFunction lam)) •
          schur RationalFunction lam := by
      have h := congrArg (fun p : homogeneousSubmodule RationalFunction n => p.val)
        ((schurBasis RationalFunction n).sum_repr (modifiedMacdonaldBasis n μ))
      rw [Submodule.coe_sum] at h
      refine h.symm.trans (Finset.sum_congr rfl ?_)
      intro i _
      rw [Submodule.coe_smul_of_tower, ← hallForm_schur_eq_schurCoeff,
        (hallForm_isSymm RationalFunction).eq, schurBasis_apply]
      rfl
    conv => rhs; rw [he, map_sum]
    refine Finset.sum_congr rfl ?_
    intro lam _
    rw [map_smul, smul_eq_mul]
    by_cases h : IsHookPartition lam
    · have hp := h.1
      rw [ite_eq_left h, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, oneMinusLetter_schur_hook RationalFunction (-x) lam h
         (show partitionLength lam = partitionLength lam - 1 + 1 by omega), neg_neg, sub_neg_eq_add]
      ring
    · rw [ite_eq_right h, Polynomial.eval_zero, oneMinusLetter_schur_nonhook _ _ _ hn h, mul_zero, mul_zero]
  · have h0 := (diagramOrigin_mem_iff (YoungDiagram.ofPartition μ)).mpr
      (by rw [YoungDiagram.card_ofPartition]; exact hn)
    rw [oneMinusLetter_modifiedMacdonald, ← Finset.mul_prod_erase _ _ h0,
        cellParameterWeight_origin, mul_one, sub_neg_eq_add]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro c _
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, neg_mul, sub_neg_eq_add, mul_comm]

/-- The hook Kostka coefficient for the modified Macdonald function.
The cases of a single row and a single column are both included. -/
theorem modifiedMacdonald_hook_coefficient {n : ℕ} (μ : Nat.Partition n) (r : ℕ) (hr : r < n) :
    hallForm RationalFunction (modifiedMacdonald μ) (schur RationalFunction (hookPartition n r hr))
      = diagramPrimeAlphabet (YoungDiagram.ofPartition μ) (elementary RationalFunction r) := by
  classical
  have hp := congrArg (fun p : Polynomial RationalFunction => p.coeff r)
    (modifiedMacdonald_hook_poly μ (Nat.zero_le r |>.trans_lt hr))
  rw [diagramPrimeAlphabet_coeff_product _ (by rw [YoungDiagram.card_ofPartition]; omega),
      Polynomial.finsetSum_coeff] at hp
  rw [← hp, Finset.sum_eq_single (hookPartition n r hr)]
  · rw [ite_eq_left (hookPartition_isHook n r hr), Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, partitionLength_hookPartition]
    simp
  · intro lam _ hne
    by_cases h : IsHookPartition lam
    · have hlen : r ≠ partitionLength lam - 1 :=
        fun he => hne (h.eq_hookPartition hr (by have := h.1; omega))
      rw [ite_eq_left h, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hlen, mul_zero]
    · rw [ite_eq_right h, Polynomial.coeff_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The first nontrivial hook coordinate is the sum of non-origin weights. -/
theorem modifiedMacdonald_first_hook_coefficient {n : ℕ} (μ : Nat.Partition n) (hn : 1 < n) :
    hallForm RationalFunction (modifiedMacdonald μ) (schur RationalFunction (hookPartition n 1 hn))
      = partitionB μ - 1 := by
  rw [modifiedMacdonald_hook_coefficient, ← powerSum_one, diagramPrimeAlphabet_powerSum,
      partitionB, diagramB_eq_sum]
  simp

end CoefficientField

end LeanSF

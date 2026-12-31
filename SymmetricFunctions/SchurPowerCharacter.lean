module

public import SymmetricFunctions.PerpComplete
public import SymmetricFunctions.HallPerpIdentities
public import SymmetricFunctions.JacobiTrudi
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-! # Schur coefficients of power products

Act with Hall adjoints on the rows of Jacobi–Trudi, then evaluate the
resulting determinant at the empty alphabet. The recursion can be run
entirely in the integers, independently of the rational coefficient algebra.
-/

@[expose] public section

namespace LeanSF.SymmetricFunction.PowerCharacter

open Finset

variable (R : Type*) [CommRing R]

/-- The Jacobi–Trudi row with shift a has entries h_(a+j). -/
noncomputable def rows {d : ℕ} (a : Fin d → ℤ) :
    Matrix (Fin d) (Fin d) (SymmetricFunction R) :=
  fun i j => completeInt R (a i + j.val)

/-- Lower exactly one row by the part of the power product removed. -/
def lower {d : ℕ} (a : Fin d → ℤ) (r : ℕ) (i j : Fin d) : ℤ :=
  if j = i then a j - r else a j

/-- Equal shifts mean equal rows, while a shift at most −d gives a zero row. -/
def viable {d : ℕ} (a : Fin d → ℤ) : Bool :=
  (List.ofFn a).all (fun x => -(d : ℤ) < x) && decide (List.ofFn a).Nodup

/-- If all shifted rows hit degree zero in different columns, compute the
sign of that permutation by counting inversions. -/
def vacuum {d : ℕ} (a : Fin d → ℤ) : ℤ :=
  if (List.ofFn a).all (fun x => x ≤ 0) then
    (List.ofFn fun j => (List.ofFn fun i =>
      if i < j then (if a j < a i then (1 : ℤ) else -1) else 1).prod).prod
  else 0

/-- Integer recursion with pruning of identically vanishing determinants.
A zero part is excluded from power partitions. -/
def value {d : ℕ} (a : Fin d → ℤ) : List ℕ → ℤ
  | [] => if viable a then vacuum a else 0
  | r :: ρ => if viable a then (List.ofFn fun i => value (lower a r i) ρ).sum else 0

/-- The viability condition as two properties of a row function. -/
theorem viable_iff {d : ℕ} (a : Fin d → ℤ) :
    viable a = true ↔ (∀ i, -(d : ℤ) < a i) ∧ Function.Injective a := by
  simp [viable, List.nodup_ofFn, List.all_eq_true, List.mem_ofFn]

/-- The determinants omitted in the recursion vanish identically. -/
theorem det_zero {d : ℕ} (a : Fin d → ℤ) (h : ¬ viable a = true) :
    (rows R a).det = 0 := by
  rw [viable_iff] at h
  by_cases he : Function.Injective a
  · have ht : ¬ ∀ i, -(d : ℤ) < a i := fun ht => h ⟨ht, he⟩
    obtain ⟨i, hi⟩ := not_forall.mp ht
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    exact completeInt_of_neg R (show a i + (j.val : ℤ) < 0 by omega)
  · unfold Function.Injective at he
    push Not at he
    obtain ⟨i, j, hij, hn⟩ := he
    exact Matrix.det_zero_of_row_eq hn (by
      funext k
      change completeInt R (a i + k.val) = completeInt R (a j + k.val)
      rw [hij])

variable [Algebra ℚ R]

/-- A positive power adjoint acts as a derivation on products. -/
theorem perp_mul_rule (r : ℕ) (f g : SymmetricFunction R) :
    perp R (powerSumAux R (r+1)) (f * g) =
      perp R (powerSumAux R (r+1)) f * g + f * perp R (powerSumAux R (r+1)) g := by
  simp only [perp_powerSumAux_succ, LinearMap.smul_apply, powerDeriv_mul, smul_add,
    smul_mul_assoc, mul_smul_comm]

/-- Product rule for a full permutation term of a determinant. -/
theorem perp_prod {ι : Type*} [DecidableEq ι] (r : ℕ) (s : Finset ι)
    (f : ι → SymmetricFunction R) :
    perp R (powerSumAux R (r+1)) (∏ i ∈ s, f i) =
      ∑ j ∈ s, ∏ i ∈ s, if i = j then perp R (powerSumAux R (r+1)) (f i) else f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty, perp_powerSumAux_succ, LinearMap.smul_apply,
      powerDeriv_apply, map_one, Derivation.map_one_eq_zero, map_zero, smul_zero]
  | @insert a s ha ih =>
    rw [prod_insert ha, perp_mul_rule, ih, sum_insert ha, prod_insert ha,
      ite_eq_left rfl, Finset.mul_sum]
    congr 1
    · congr 1
      exact prod_congr rfl fun i hi => (ite_eq_right (ne_of_mem_of_not_mem hi ha)).symm
    · refine sum_congr rfl fun j hj => ?_
      rw [prod_insert ha, ite_eq_right (ne_of_mem_of_not_mem hj ha).symm]

/-- On a Jacobi–Trudi entry, the adjoint subtracts the part from the index. -/
theorem perp_entry (r : ℕ) (x : ℤ) :
    perp R (powerSumAux R (r+1)) (completeInt R x) =
      completeInt R (x - (↑(r+1 : ℕ) : ℤ)) := by
  by_cases hx : 0 ≤ x
  · rw [completeInt_of_nonneg _ hx, perp_powerSumAux_complete]
    split
    · rw [completeInt_of_nonneg _ (by omega)]
      congr 1
      omega
    · rw [completeInt_of_neg _ (by omega)]
  · rw [completeInt_of_neg _ (by omega), map_zero, completeInt_of_neg _ (by omega)]

/-- One adjoint lowers each possible row once, including rows whose new
entries may all vanish. -/
theorem perp_rows {d : ℕ} (r : ℕ) (a : Fin d → ℤ) :
    perp R (powerSumAux R (r+1)) (rows R a).det =
      ∑ i, (rows R (lower a (r+1) i)).det := by
  have exp (b : Fin d → ℤ) :
      (rows R b).det = ∑ σ : Equiv.Perm (Fin d),
        (σ.sign.val : ℤ) • ∏ i, completeInt R (b i + (σ i).val) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  simp only [exp, map_sum, map_zsmul, perp_prod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => ?_
  congr 1
  apply prod_congr rfl
  intro j _
  rw [lower]
  split
  · rw [perp_entry, sub_add_eq_add_sub]
  · rfl

/-- The constant-coefficient homomorphism in the power generators. -/
noncomputable def origin : SymmetricFunction R →+* R :=
  MvPolynomial.constantCoeff.comp (powerSumAlgEquiv R).symm.toRingHom

/-- The only complete function with nonzero constant term is h₀. -/
theorem origin_entry (x : ℤ) :
    origin R (completeInt R x) = if x = 0 then 1 else 0 := by
  by_cases hn : x < 0
  · rw [completeInt_of_neg _ hn, map_zero, ite_eq_right hn.ne]
  lift x to ℕ using le_of_not_gt hn
  rw [completeInt_natCast]
  change (completeInPowerCoordinates R x).coeff 0 = _
  rw [completeInPowerCoordinates_coeff]
  simp [eq_comm]

/-- The sign computed by the nested list products is the sign of the
unique supporting permutation of the constant matrix. -/
theorem vacuum_sign {d : ℕ} (a : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    (hσ : ∀ i, a i = -((σ i).val : ℤ)) :
    vacuum a = σ.sign.val := by
  have h : (List.ofFn a).all (fun x => x ≤ 0) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq, List.mem_ofFn]
    rintro x ⟨i, rfl⟩
    rw [hσ]
    omega
  rw [vacuum, ite_eq_left h, Equiv.Perm.sign_eq_prod_prod_Iio]
  simp only [List.prod_ofFn, Units.coe_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [show Iio j = univ.filter (fun i => i < j) by ext; simp, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  simp only [hσ, neg_lt_neg_iff, Int.ofNat_lt, show (σ i).val < (σ j).val ↔ σ i < σ j from Iff.rfl]
  split_ifs <;> rfl

/-- A viable determinant specializes to either a signed permutation
matrix or a matrix with a zero row. -/
theorem origin_rows {d : ℕ} (a : Fin d → ℤ) (h : viable a = true) :
    origin R (rows R a).det = (vacuum a : R) := by
  rw [RingHom.map_det]
  obtain ⟨hb, hi⟩ := (viable_iff a).mp h
  by_cases hx : ∀ i, a i ≤ 0
  · let f : Fin d → Fin d := fun i => ⟨(-a i).toNat, by have := hb i; have := hx i; omega⟩
    have hf (i : Fin d) : a i = -((f i).val : ℤ) := by
      have := hx i
      simp only [f]
      omega
    have hinj : Function.Injective f := by
      intro i j he
      exact hi ((hf i).trans (by rw [he, ← hf j]))
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    have hm : (origin R).mapMatrix (rows R a) =
        (1 : Matrix (Fin d) (Fin d) R).submatrix σ id := by
      ext i j
      change origin R (completeInt R (a i + j.val)) = (1 : Matrix (Fin d) (Fin d) R) (f i) j
      rw [origin_entry, hf, Matrix.one_apply]
      have he : (-((f i).val : ℤ) + j.val = 0) ↔ f i = j := by
        rw [Fin.ext_iff]
        omega
      simp only [he]
    rw [hm, Matrix.det_permute, Matrix.det_one, mul_one, vacuum_sign a σ hf]
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    have hz : vacuum a = 0 := by
      rw [vacuum, ite_eq_right]
      simp only [List.all_eq_true, decide_eq_true_eq, List.mem_ofFn]
      exact fun h => hi (h _ ⟨i, rfl⟩)
    rw [hz, Int.cast_zero]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    change origin R (completeInt R (a i + j.val)) = 0
    rw [origin_entry, ite_eq_right (by omega)]

/-- The integer recursion computes the Hall pairing with the full power
product. No partition assumption is needed on the shifted rows. -/
theorem hall_rows {d : ℕ} (ρ : List ℕ) (hρ : ∀ r ∈ ρ, 0 < r) (a : Fin d → ℤ) :
    hallForm R (ρ.map (powerSumAux R)).prod (rows R a).det = (value a ρ : R) := by
  induction ρ generalizing a with
  | nil =>
    rw [List.map_nil, List.prod_nil, value]
    split
    next h =>
      rw [(hallForm_isSymm R).eq, hallForm_right_one]
      exact origin_rows R a h
    next h => rw [det_zero R a h, map_zero, Int.cast_zero]
  | cons r ρ ih =>
    cases r with
    | zero => exact (Nat.lt_irrefl 0 (hρ 0 List.mem_cons_self)).elim
    | succ r =>
      rw [value]
      split
      next =>
        rw [List.map_cons, List.prod_cons, perp_adjoint, perp_rows, map_sum,
          List.sum_ofFn, Int.cast_sum]
        exact sum_congr rfl fun i _ =>
          ih (fun j hj => hρ j (List.mem_cons_of_mem _ hj)) _
      next h => rw [det_zero R a h, map_zero, Int.cast_zero]

/-- Character indexed by a cycle type and a list of Schur row lengths. -/
def character (ρ μ : List ℕ) : ℤ :=
  value (fun i : Fin μ.length => (μ.get i : ℤ) - i.val) ρ

/-- The recursion does not depend on the proof of the row count. -/
theorem character_of_rows {d : ℕ} (ρ μ : List ℕ) (f : Fin d → ℕ)
    (h : μ.length = d) (hf : ∀ i : Fin d, μ[i.val]? = some (f i)) :
    character ρ μ = value (fun i => (f i : ℤ) - i.val) ρ := by
  subst d
  unfold character
  congr 1
  funext i
  have he := hf i
  rw [List.getElem?_eq_getElem i.isLt] at he
  rw [List.get_eq_getElem, Option.some.inj he]

/-- Exact Hall pairing of power and Schur products, in every rational
coefficient algebra. In particular the same integer table works over the
two-parameter rational function field. -/
theorem hall_power_schur {n : ℕ} (ρ μ : Nat.Partition n) :
    hallForm R (powerProduct R ρ) (schur R μ) =
      (character (YoungDiagram.ofPartition ρ).rowLens
        (YoungDiagram.ofPartition μ).rowLens : R) := by
  rw [← partitionRow_ofFn, ← partitionRow_ofFn μ]
  have hm : ∀ i : Fin (partitionLength μ), (List.ofFn (partitionRow μ))[i.val]? =
      some (partitionRow μ i) := by
    intro i
    rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  rw [character_of_rows _ _ _ List.length_ofFn hm, powerProduct, ← partitionRow_multiset ρ]
  exact hall_rows R _ (fun i hi =>
      ρ.parts_pos (by rw [← partitionRow_multiset]; exact Multiset.mem_coe.mpr hi))
    (fun i => (partitionRow μ i : ℤ) - i.val)

end LeanSF.SymmetricFunction.PowerCharacter

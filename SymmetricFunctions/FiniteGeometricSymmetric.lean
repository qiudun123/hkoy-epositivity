module

public import SymmetricFunctions.AlphabetSeries
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## FiniteAlphabetSums -/

section

/-! Finite symmetric sums: actual alphabet scaling and deletion of any letter. -/

@[expose] public section

namespace LeanSF.AlphabetSeries

variable {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]

noncomputable def elementarySum (a : α → R) (k : ℕ) : R :=
  (Finset.univ.val.map a).esymm k

@[simp] theorem elementarySum_zero (a : α → R) : elementarySum a 0 = 1 := by
  simp [elementarySum]

theorem elementarySum_reindex (e : α ≃ β) (a : β → R) (k : ℕ) :
    elementarySum (a ∘ e) k = elementarySum a k := by
  have h := congrArg (fun s : Multiset β => (s.map a).esymm k)
    (Multiset.map_univ_val_equiv e)
  simpa only [elementarySum, Multiset.map_map] using h

theorem completeSum_mul (r : R) (a : α → R) (k : ℕ) :
    completeSum (fun i => r * a i) k = r ^ k * completeSum a k := by
  classical
  simp only [completeSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hs : s.val.card = k := s.prop
  simpa only [Multiset.map_map, Multiset.card_map, hs, smul_eq_mul,
    Function.comp_def] using (Multiset.smul_prod (s.val.map a) r).symm

theorem elementarySum_mul (r : R) (a : α → R) (k : ℕ) :
    elementarySum (fun i => r * a i) k = r ^ k * elementarySum a k := by
  simpa only [elementarySum, Multiset.map_map, Function.comp_def, smul_eq_mul] using
    (Multiset.pow_smul_esymm r k (Finset.univ.val.map a)).symm

theorem completeSum_fin_insert {n : ℕ} (a : Fin (n + 1) → R) (p : Fin (n + 1))
    (k : ℕ) :
    completeSum a (k + 1) = a p * completeSum a k +
      completeSum (fun i => a (p.succAbove i)) (k + 1) := by
  have h := completeSum_option_succ (a ∘ (finSuccEquiv' p).symm) k
  rw [completeSum_reindex, completeSum_reindex] at h
  simpa only [Function.comp_def, finSuccEquiv'_symm_none,
    finSuccEquiv'_symm_some] using h

theorem elementarySum_fin_insert {n : ℕ} (a : Fin (n + 1) → R) (p : Fin (n + 1))
    (k : ℕ) :
    elementarySum a (k + 1) = elementarySum (fun i => a (p.succAbove i)) (k + 1) +
      a p * elementarySum (fun i => a (p.succAbove i)) k := by
  classical
  unfold elementarySum
  rw [Fin.univ_succAbove n p]
  simp only [Finset.cons_val, Finset.map_val, Multiset.map_cons, Multiset.map_map]
  change (a p ::ₘ (Finset.univ.val.map (fun i => a (p.succAbove i)))).esymm (k + 1) = _
  exact esymm_cons _ _ _

theorem completeSum_fin_succ {n : ℕ} (a : Fin (n + 1) → R) (k : ℕ) :
    completeSum a (k + 1) = a 0 * completeSum a k +
      completeSum (fun i : Fin n => a i.succ) (k + 1) := by
  simpa only [Fin.succAbove_zero] using completeSum_fin_insert a 0 k

theorem completeSum_fin_last {n : ℕ} (a : Fin (n + 1) → R) (k : ℕ) :
    completeSum a (k + 1) = a (Fin.last n) * completeSum a k +
      completeSum (fun i : Fin n => a i.castSucc) (k + 1) := by
  simpa only [Fin.succAbove_last] using completeSum_fin_insert a (Fin.last n) k

theorem elementarySum_fin_succ {n : ℕ} (a : Fin (n + 1) → R) (k : ℕ) :
    elementarySum a (k + 1) = elementarySum (fun i : Fin n => a i.succ) (k + 1) +
      a 0 * elementarySum (fun i : Fin n => a i.succ) k := by
  simpa only [Fin.succAbove_zero] using elementarySum_fin_insert a 0 k

theorem elementarySum_fin_last {n : ℕ} (a : Fin (n + 1) → R) (k : ℕ) :
    elementarySum a (k + 1) = elementarySum (fun i : Fin n => a i.castSucc) (k + 1) +
      a (Fin.last n) * elementarySum (fun i : Fin n => a i.castSucc) k := by
  simpa only [Fin.succAbove_last] using elementarySum_fin_insert a (Fin.last n) k

theorem elementarySum_of_card_lt (a : α → R) (k : ℕ) (h : Fintype.card α < k) :
    elementarySum a k = 0 := by
  apply Multiset.esymm_of_card_lt
  simpa using h

@[simp] theorem completeSum_fin_zero_succ (a : Fin 0 → R) (k : ℕ) :
    completeSum a (k + 1) = 0 := by
  simp [completeSum]

@[simp] theorem elementarySum_fin_zero_succ (a : Fin 0 → R) (k : ℕ) :
    elementarySum a (k + 1) = 0 := by
  exact elementarySum_of_card_lt a _ (by simp)

end LeanSF.AlphabetSeries

end

/-! ## FiniteGeometricSymmetric -/

section

/-! Actual h/e values on a finite geometric alphabet, with both endpoint recurrences. -/

@[expose] public section

namespace LeanSF.FiniteGeometric

open AlphabetSeries

variable {R : Type*} [CommSemiring R]

noncomputable def complete (q : R) (rho degree : ℕ) : R :=
  completeSum (fun i : Fin rho => q ^ i.val) degree

noncomputable def elementary (q : R) (rho degree : ℕ) : R :=
  elementarySum (fun i : Fin rho => q ^ i.val) degree

noncomputable def phi (q : R) (negative : Bool) (rho degree : ℕ) : R :=
  if negative then complete q rho degree else elementary q rho degree

def qInteger (q : R) (rho : ℕ) : R := ∑ i ∈ Finset.range rho, q ^ i

@[simp] theorem complete_zero_degree (q : R) (rho : ℕ) : complete q rho 0 = 1 := by
  exact completeSum_zero _

@[simp] theorem elementary_zero_degree (q : R) (rho : ℕ) : elementary q rho 0 = 1 := by
  exact elementarySum_zero _

@[simp] theorem phi_zero_degree (q : R) (negative : Bool) (rho : ℕ) :
    phi q negative rho 0 = 1 := by
  cases negative <;> simp [phi]

@[simp] theorem complete_zero_alphabet_succ (q : R) (k : ℕ) :
    complete q 0 (k + 1) = 0 := by
  exact completeSum_fin_zero_succ _ _

@[simp] theorem elementary_zero_alphabet_succ (q : R) (k : ℕ) :
    elementary q 0 (k + 1) = 0 := by
  exact elementarySum_fin_zero_succ _ _

@[simp] theorem phi_zero_alphabet_succ (q : R) (negative : Bool) (k : ℕ) :
    phi q negative 0 (k + 1) = 0 := by
  cases negative <;> simp [phi]

theorem elementary_of_rho_lt (q : R) {rho degree : ℕ} (h : rho < degree) :
    elementary q rho degree = 0 := by
  exact elementarySum_of_card_lt _ _ (by simpa using h)

theorem complete_step_last (q : R) (rho k : ℕ) :
    complete q (rho + 1) (k + 1) = complete q rho (k + 1) +
      q ^ rho * complete q (rho + 1) k := by
  simpa only [complete, Fin.val_last, Fin.val_castSucc] using
    (completeSum_fin_last (fun i : Fin (rho + 1) => q ^ i.val) k).trans (add_comm _ _)

theorem elementary_step_last (q : R) (rho k : ℕ) :
    elementary q (rho + 1) (k + 1) = elementary q rho (k + 1) +
      q ^ rho * elementary q rho k := by
  simpa only [elementary, Fin.val_last, Fin.val_castSucc] using
    elementarySum_fin_last (fun i : Fin (rho + 1) => q ^ i.val) k

theorem complete_step_first (q : R) (rho k : ℕ) :
    complete q (rho + 1) (k + 1) = q ^ (k + 1) * complete q rho (k + 1) +
      complete q (rho + 1) k := by
  have h := completeSum_fin_succ (fun i : Fin (rho + 1) => q ^ i.val) k
  simpa only [complete, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    pow_succ', completeSum_mul] using h.trans (add_comm _ _)

theorem elementary_step_first (q : R) (rho k : ℕ) :
    elementary q (rho + 1) (k + 1) = q ^ (k + 1) * elementary q rho (k + 1) +
      q ^ k * elementary q rho k := by
  simpa only [elementary, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    pow_succ', elementarySum_mul] using
    elementarySum_fin_succ (fun i : Fin (rho + 1) => q ^ i.val) k

theorem phi_step_last (q : R) (negative : Bool) (rho k : ℕ) :
    phi q negative (rho + 1) (k + 1) = phi q negative rho (k + 1) +
      q ^ rho * phi q negative (rho + if negative then 1 else 0) k := by
  cases negative with
  | false => simpa [phi] using elementary_step_last q rho k
  | true => simpa [phi] using complete_step_last q rho k

theorem phi_step_first (q : R) (negative : Bool) (rho k : ℕ) :
    phi q negative (rho + 1) (k + 1) = q ^ (k + 1) * phi q negative rho (k + 1) +
      q ^ (if negative then 0 else k) * phi q negative (rho + if negative then 1 else 0) k := by
  cases negative with
  | false => simpa [phi] using elementary_step_first q rho k
  | true => simpa [phi] using complete_step_first q rho k

@[simp] theorem qInteger_zero (q : R) : qInteger q 0 = 0 := by
  simp [qInteger]

theorem qInteger_succ (q : R) (rho : ℕ) : qInteger q (rho + 1) = qInteger q rho + q ^ rho := by
  exact Finset.sum_range_succ _ _

theorem qInteger_succ_shift (q : R) (rho : ℕ) :
    qInteger q (rho + 1) = q * qInteger q rho + 1 := by
  rw [qInteger, Finset.sum_range_succ']
  simp only [pow_succ', pow_zero, ← Finset.mul_sum, qInteger]

section Differences

variable {A : Type*} [CommRing A]

theorem phi_sub_last (q : A) (negative : Bool) (rho k : ℕ) :
    phi q negative (rho + 1) (k + 1) - phi q negative rho (k + 1) =
      q ^ rho * phi q negative (rho + if negative then 1 else 0) k := by
  rw [phi_step_last, add_sub_cancel_left]

theorem phi_sub_first (q : A) (negative : Bool) (rho k : ℕ) :
    phi q negative (rho + 1) (k + 1) - q ^ (k + 1) * phi q negative rho (k + 1) =
      q ^ (if negative then 0 else k) * phi q negative (rho + if negative then 1 else 0) k := by
  rw [phi_step_first, add_sub_cancel_left]

theorem qInteger_sub (q : A) (rho : ℕ) : qInteger q (rho + 1) - qInteger q rho = q ^ rho := by
  rw [qInteger_succ, add_sub_cancel_left]

theorem qInteger_sub_mul (q : A) (rho : ℕ) :
    qInteger q (rho + 1) - q * qInteger q rho = 1 := by
  rw [qInteger_succ_shift, add_sub_cancel_left]

end Differences

end LeanSF.FiniteGeometric

end

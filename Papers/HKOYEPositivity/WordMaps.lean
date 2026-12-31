module

public import Papers.HKOYEPositivity.WordLeading

/-! # Polynomial interpretations of the word operations

Deleting a site sets its variable to zero and renumbers all later
variables. Raising all exponents multiplies by the full product.
The rotation sends the first variable to t times the last variable.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open MvPolynomial

variable {K R : Type*} [Field K] [CommSemiring R] [Algebra K R]

theorem aeval_mon (x : ℕ → R) (w : List ℕ) :
    aeval x (mon w : MvPolynomial ℕ K) = ∏ i ∈ Finset.range w.length, x i ^ w.toFinsupp i := by
  have hs : w.toFinsupp.support ⊆ Finset.range w.length := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge (fun he => (Finsupp.mem_support_iff.mp hi)
      (List.toFinsupp_apply_le _ _ he)))
  rw [mon, monomial_eq, map_mul, map_one, map_one, one_mul,
    Finsupp.prod_of_support_subset _ hs _ (by simp), map_prod]
  simp only [map_pow, aeval_X]

theorem aeval_mon_cons (x : ℕ → R) (a : ℕ) (L : List ℕ) :
    aeval x (mon (a :: L) : MvPolynomial ℕ K) =
      x 0 ^ a * aeval (fun j => x (j+1)) (mon L : MvPolynomial ℕ K) := by
  rw [aeval_mon, aeval_mon, List.length_cons, Finset.prod_range_succ',
    List.toFinsupp_apply_lt _ 0 (by simp), List.getElem_cons_zero, mul_comm]
  congr 1

theorem aeval_mon_append (x : ℕ → R) (U V : List ℕ) :
    aeval x (mon (U ++ V) : MvPolynomial ℕ K) =
      aeval x (mon U : MvPolynomial ℕ K) *
      aeval (fun j => x (U.length+j)) (mon V : MvPolynomial ℕ K) := by
  rw [aeval_mon, aeval_mon, aeval_mon, List.length_append, Finset.prod_range_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [List.toFinsupp_apply, List.getD_append _ _ _ _ (Finset.mem_range.mp hi)]
  · apply Finset.prod_congr rfl
    intro i _
    simp only [List.toFinsupp_apply, List.getD_append_right _ _ _ _ (Nat.le_add_right U.length i),
      Nat.add_sub_cancel_left]

/-- The alphabet with its ith variable set to zero and all later
variables renumbered, using zero-based indices. -/
noncomputable def deletedVar (i j : ℕ) : MvPolynomial ℕ K :=
  if j < i then X j else if j = i then 0 else X (j-1)

theorem aeval_deleted_mon (L V : List ℕ) (b : ℕ) :
    aeval (deletedVar (K := K) L.length) (mon (L ++ b :: V) : MvPolynomial ℕ K) =
      if b = 0 then mon (L ++ V) else 0 := by
  have hx : (deletedVar L.length L.length : MvPolynomial ℕ K) = 0 := by simp [deletedVar]
  have hl : aeval (deletedVar (K := K) L.length) (mon L : MvPolynomial ℕ K) =
      aeval (X : ℕ → MvPolynomial ℕ K) (mon L : MvPolynomial ℕ K) := by
    rw [aeval_mon, aeval_mon]
    exact Finset.prod_congr rfl fun j hj => by rw [deletedVar, ite_eq_left (Finset.mem_range.mp hj)]
  have hr : (fun j => (deletedVar L.length (L.length + (j+1)) : MvPolynomial ℕ K)) =
      fun j => X (L.length+j) := by
    funext j
    rw [deletedVar, ite_eq_right (by omega), ite_eq_right (by omega),
      show L.length + (j+1) - 1 = L.length+j by omega]
  rw [aeval_mon_append, aeval_mon_cons, Nat.add_zero, hx, hl, hr]
  by_cases hb : b = 0
  · rw [ite_eq_left hb, hb, pow_zero, one_mul, ← aeval_mon_append, aeval_X_left]
    rfl
  · rw [ite_eq_right hb, zero_pow hb, zero_mul, mul_zero]

theorem mon_eq_prod (w : List ℕ) :
    (mon w : MvPolynomial ℕ K) = ∏ i ∈ Finset.range w.length, X i ^ w.toFinsupp i := by
  have h := aeval_mon (K := K) (X : ℕ → MvPolynomial ℕ K) w
  rw [aeval_X_left] at h
  exact h

theorem mon_raise (w : List ℕ) :
    (mon (w.map Nat.succ) : MvPolynomial ℕ K) =
      (∏ i ∈ Finset.range w.length, X i) * mon w := by
  rw [mon_eq_prod, mon_eq_prod, List.length_map, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [List.toFinsupp_apply_lt _ _ (by simp [Finset.mem_range.mp hi]),
    List.toFinsupp_apply_lt _ _ (Finset.mem_range.mp hi), List.getElem_map, pow_succ']

/-- Cyclic substitution on an alphabet of size i+1. -/
noncomputable def rotatedVar (t : K) (i : ℕ) : ℕ → MvPolynomial ℕ K
  | 0 => C t * X i
  | j+1 => X j

theorem aeval_rotated_mon (t : K) (a : ℕ) (U : List ℕ) :
    aeval (rotatedVar t U.length) (mon (a :: U) : MvPolynomial ℕ K) =
      t ^ a • mon (U ++ [a]) := by
  have he : (fun j => rotatedVar t U.length (j+1)) = X := rfl
  rw [aeval_mon_cons, he, rotatedVar, aeval_X_left, AlgHom.id_apply, mul_pow, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_pow]
  have hv := aeval_mon_append (K := K) (X : ℕ → MvPolynomial ℕ K) U [a]
  rw [aeval_mon_cons, aeval_mon _ [], List.length_nil, Finset.range_zero, Finset.prod_empty,
    Nat.add_zero, mul_one, aeval_X_left, AlgHom.id_apply, AlgHom.id_apply] at hv
  rw [hv, mul_assoc, mul_comm (_ ^ a) (mon U)]

theorem delete_realize {p : Space K} {i : ℕ} (hi : ∀ w ∈ p.support, i < w.length) :
    aeval (deletedVar (K := K) i) (realize p) = realize (delete i p) := by
  apply on_support p ((aeval (deletedVar (K := K) i)).toLinearMap.comp realize)
    (realize.comp (delete i))
  intro w hw
  obtain ⟨L,a,V,hl,rfl⟩ := split_word (hi w hw)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, realize_Z, ← hl,
    delete_Z, aeval_deleted_mon]
  split <;> simp [realize_Z]

theorem raise_realize {p : Space K} {s : ℕ} (hs : ∀ w ∈ p.support, List.length w = s) :
    (∏ i ∈ Finset.range s, X i) * realize p = realize (ASEP.raise p) := by
  apply on_support p ((LinearMap.mulLeft K (∏ i ∈ Finset.range s, X i)).comp realize)
    (realize.comp ASEP.raise)
  intro w hw
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, raise_Z,
    realize_Z, realize_Z, mon_raise, hs w hw]

theorem cycle_realize (t : K) {p : Space K} {i : ℕ} (hi : ∀ w ∈ p.support, w.length = i+1) :
    aeval (rotatedVar t i) (realize p) = realize (cycle t p) := by
  apply on_support p ((aeval (rotatedVar t i)).toLinearMap.comp realize) (realize.comp (cycle t))
  intro w hw
  have he := hi w hw
  cases w with
  | nil => simp at he
  | cons a L =>
    rw [List.length_cons, Nat.succ.injEq] at he
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, realize_Z,
       cycle_Z, map_smul, realize_Z, ← he, aeval_rotated_mon]

variable {q t : K} {A : WordBasis K}

/-- Set one variable to zero, with both outcomes of the deletion lemma. -/
theorem Laws.polynomial_delete (ha : Laws q t A) (L V : List ℕ) (b : ℕ) :
    aeval (deletedVar (K := K) L.length) (realize (A (L ++ b :: V))) =
      if b = 0 then realize (A (L ++ V)) else 0 := by
  have hi : ∀ w ∈ (A (L ++ b :: V)).support, L.length < w.length := by
    intro w hw
    rw [(ha.homogeneous _ _ hw).1]
    simp
  rw [delete_realize hi, ha.delete]
  split <;> simp

/-- Simultaneously decrease all positive letters by one. -/
theorem Laws.polynomial_lower (ha : Laws q t A) {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    realize (A w) = (∏ i ∈ Finset.range w.length, X i) * realize (A (w.map Nat.pred)) := by
  have hl : ∀ v ∈ (A (w.map Nat.pred)).support, v.length = w.length :=
    fun v hv => (ha.homogeneous _ _ hv).1.trans (List.length_map ..)
  rw [raise_realize hl, ha.raise, succ_pred_word (fun h => (hw 0 h).false)]

/-- Proposition 2.3(c) with the original substitution of variables. -/
theorem Laws.polynomial_cycle (ha : Laws q t A) (L : List ℕ) (a : ℕ) :
    aeval (rotatedVar t L.length) (realize (A (a :: L))) =
      t ^ a • realize (A (L ++ [a])) := by
  have hl : ∀ w ∈ (A (a :: L)).support, w.length = L.length+1 :=
    fun _ hw => (ha.homogeneous _ _ hw).1
  rw [cycle_realize t hl, ha.cycle, map_smul]


end LeanSF.HKOYEPositivity.ASEP

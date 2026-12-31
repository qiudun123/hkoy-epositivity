module

public import Papers.HKOYEPositivity.WordPolynomial

/-! # Substitutions on finite word polynomials

The cyclic substitution sends the first variable to t times the last
one. On a symmetric polynomial it is exactly a shift of the last
variable. The coefficient ring homomorphism is left explicit so that
both swaps of parameters and inversion can be applied later.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open MvPolynomial

variable {s : ℕ} {K L : Type*} [Field K] [Field L]

/-- Polynomial evaluation with a coefficient homomorphism. -/
noncomputable def value (ρ : K →+* L) (x : Fin s → L) (p : Space K) : L :=
  eval₂Hom ρ x (decode s p)

theorem value_add (ρ : K →+* L) (x : Fin s → L) (p r : Space K) :
    value ρ x (p+r) = value ρ x p + value ρ x r := by simp [value]

theorem value_sub (ρ : K →+* L) (x : Fin s → L) (p r : Space K) :
    value ρ x (p-r) = value ρ x p - value ρ x r := by simp [value]

theorem value_smul (ρ : K →+* L) (x : Fin s → L) (a : K) (p : Space K) :
    value ρ x (a • p) = ρ a * value ρ x p := by
  rw [value, map_smul, eval₂Hom_smul, smul_eq_mul, value]

theorem value_Z (ρ : K →+* L) (x : Fin s → L) (w : List ℕ) :
    value ρ x (Z w) = ∏ i : Fin s, x i ^ w.toFinsupp i.val := by
  rw [value, decode_Z]
  change MvPolynomial.eval₂ ρ x (monomial (exponent s w) 1) = _
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

/-- Multiply the variable at j by t. -/
def shift (t : L) (x : Fin s → L) (j : Fin s) : Fin s → L := Function.update x j (t * x j)

theorem shift_perm (t : L) (x : Fin s → L) (e : Equiv.Perm (Fin s)) (j : Fin s) :
    shift t (x ∘ e) j = shift t x (e j) ∘ e := by
  ext i
  by_cases h : i = j
  · simp [shift,h]
  · simp [shift,h]

theorem value_cycle_Z (ρ : K →+* L) (t : K) (x : Fin (s+1) → L) (a : ℕ)
    (R : List ℕ) (hl : R.length = s) :
    value ρ x (ASEP.cycle t (Z (a :: R))) =
      value ρ (shift (ρ t) x (Fin.last s) ∘ (Fin.last s).cycleRange.symm) (Z (a :: R)) := by
  subst s
  rw [cycle_Z, value_smul, map_pow, value_Z, value_Z, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have hr : (R ++ [a]).toFinsupp R.length = a := by
    rw [List.toFinsupp_apply_lt _ _ (by simp), List.getElem_append_right le_rfl]
    simp
  have he : (∏ j : Fin R.length,
      (shift (ρ t) x (Fin.last R.length) ∘ (Fin.last R.length).cycleRange.symm) j.succ ^
        (a :: R).toFinsupp j.succ.val) =
      ∏ i : Fin R.length, x i.castSucc ^ (R ++ [a]).toFinsupp i.castSucc.val := by
    apply Finset.prod_congr rfl
    intro i _
    rw [Function.comp_apply, Fin.cycleRange_symm_succ, Fin.succAbove_last, shift,
      Function.update_of_ne (Fin.castSucc_ne_last i), Fin.val_succ, Fin.val_castSucc,
      List.toFinsupp_apply_lt _ _ (by simp), List.toFinsupp_apply_lt _ _ (by simp),
      List.getElem_cons_succ, List.getElem_append_left i.isLt]
  rw [he, Fin.val_last, hr, Function.comp_apply, Fin.cycleRange_symm_zero, shift,
    Function.update_self, Fin.val_zero, List.toFinsupp_apply_lt _ _ (by simp),
    List.getElem_cons_zero, mul_pow, mul_comm (∏ i : Fin R.length, _), mul_assoc]

theorem value_cycle (ρ : K →+* L) (t : K) (x : Fin (s+1) → L) {p : Space K}
    (hp : ∀ w ∈ p.support, List.length w = s+1) :
    value ρ x (ASEP.cycle t p) =
      value ρ (shift (ρ t) x (Fin.last s) ∘ (Fin.last s).cycleRange.symm) p := by
  rw [← monomial_sum p, value, value, map_sum, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [map_smul, map_smul, map_smul (decode (s+1)), eval₂Hom_smul, eval₂Hom_smul]
  congr 1
  have hl := hp _ hw
  cases w with
  | nil => simp at hl
  | cons a R => exact value_cycle_Z ρ t x a R (Nat.succ.inj hl)

theorem value_symmetric (ρ : K →+* L) (x : Fin s → L) {p : Space K}
    (hs : ∀ e : Equiv.Perm (Fin s), MvPolynomial.rename e (decode s p) = decode s p)
    (e : Equiv.Perm (Fin s)) :
    value ρ (x ∘ e) p = value ρ x p := by
  rw [value, ← eval₂Hom_rename, hs, value]

theorem value_cycle_symmetric (ρ : K →+* L) (t : K) (x : Fin (s+1) → L) {p : Space K}
    (hp : ∀ w ∈ p.support, List.length w = s+1)
    (hs : ∀ e : Equiv.Perm (Fin (s+1)), MvPolynomial.rename e (decode (s+1) p) = decode (s+1) p) :
    value ρ x (ASEP.cycle t p) = value ρ (shift (ρ t) x (Fin.last s)) p := by
  rw [value_cycle _ _ _ hp, value_symmetric _ _ hs]

theorem value_shift_perm (ρ : K →+* L) (t : K) {p : Space K}
    (hs : ∀ e : Equiv.Perm (Fin s), MvPolynomial.rename e (decode s p) = decode s p)
    (x : Fin s → L) (e : Equiv.Perm (Fin s)) :
    (fun j => value ρ (shift (ρ t) (x ∘ e) j) p) =
      (fun j => value ρ (shift (ρ t) x j) p) ∘ e := by
  funext i
  rw [Function.comp_apply, shift_perm, value_symmetric _ _ hs]


end LeanSF.HKOYEPositivity.ASEP

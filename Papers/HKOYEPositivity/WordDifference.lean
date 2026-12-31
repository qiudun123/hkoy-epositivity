module

public import Papers.HKOYEPositivity.WordEvaluation
public import Papers.HKOYEPositivity.WordStability
public import Papers.HKOYEPositivity.WordWeights

/-! # Difference action on symmetric finite vectors

The algebraic sweep starting with the cyclic substitution evaluates
to the actual finite difference operator. The underlying coefficient
homomorphism is arbitrary, subject to the field hypotheses.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open MvPolynomial

variable {K L : Type*} [Field K] [Field L] {n s i : ℕ} {q t : K} {p : Space K}
    {A : WordBasis K}

theorem value_realize (ρ : K →+* L) (u : ℕ → L) (hp : InBlock n s p) :
    eval₂Hom ρ u (realize p) = value ρ (u ∘ (Fin.val : Fin s → ℕ)) p := by
  rw [← rename_decode hp.length, eval₂Hom_rename]
  rfl

theorem Laws.value_exchange (ha : Laws q t A) (ρ : K →+* L) {x : Fin s → L}
    (hx : Function.Injective x) (hp : InBlock n s p) (hi : i+1 < s) :
    let a : Fin s := ⟨i,by omega⟩
    let b : Fin s := ⟨i+1,hi⟩
    value ρ x (exchange q i p) = ρ q * value ρ x p -
      swapFactor (ρ q) (x a) (x b) * (value ρ x p - value ρ (x ∘ Equiv.swap a b) p) := by
  let a : Fin s := ⟨i, by omega⟩
  let b : Fin s := ⟨i+1,hi⟩
  let u : ℕ → L := fun j => if h : j < s then x ⟨j,h⟩ else 0
  have hu : u ∘ (Fin.val : Fin s → ℕ) = x := by
    funext j
    simp [u]
  have hu' : u i = x a := congrFun hu a
  have hv' : u (i+1) = x b := congrFun hu b
  have hs : (u ∘ Equiv.swap i (i+1)) ∘ (Fin.val : Fin s → ℕ) = x ∘ Equiv.swap a b := by
    funext j
    by_cases h : j = a
    · subst j
      simp [a,b,hv']
    by_cases h' : j = b
    · subst j
      simp [a,b,hu']
    have hj : j.val ≠ i := fun e => h (Fin.ext e)
    have hj' : j.val ≠ i+1 := fun e => h' (Fin.ext e)
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj hj',
      Equiv.swap_apply_of_ne_of_ne h h']
    exact congrFun hu j
  have he := congrArg (eval₂Hom ρ u) (T_cleared q i (realize p))
  simp only [← ha.exchange_realize hp hi, map_mul, map_sub, eval₂Hom_X', eval₂Hom_smul,
    eval₂Hom_rename, value_realize ρ _ (ha.exchange_inBlock hp hi), value_realize ρ _ hp, hu, hs,
    hu', hv', smul_eq_mul] at he
  have hab : x a - x b ≠ 0 := sub_ne_zero.mpr
    (hx.ne (fun e => Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg Fin.val e)))
  apply mul_left_cancel₀ hab
  rw [he, mul_sub (x a - x b), swapFactor, ← mul_assoc (x a - x b) (_ / _),
    mul_div_cancel₀ _ hab]

theorem Laws.value_sweepSum (ha : Laws q t A) (ρ : K →+* L)
    (hp : InBlock n s p)
    (hs : ∀ e : Equiv.Perm (Fin s), MvPolynomial.rename e (decode s p) = decode s p)
    {x : Fin s → L} (hx : Function.Injective x) :
    value ρ x (sweepSum q 0 s (ASEP.cycle t p)) =
      shiftSum (ρ q) Finset.univ x (fun j => value ρ (shift (ρ t) x j) p) := by
  rw [← suffix_zero]
  apply shiftSum_recursion (ρ q) (fun u j => value ρ (shift (ρ t) u j) p)
    (fun i k u => value ρ u (sweepSum q i k (ASEP.cycle t p)))
    (value_shift_perm ρ t hs) _ _ _ 0 s (zero_add s) x hx
  · intro i u
    simp [sweepSum, value]
  · intro i h u
    subst s
    rw [sweepSum, LinearMap.add_apply, sweep, LinearMap.id_apply, sweepSum, LinearMap.zero_apply,
      add_zero, value_cycle_symmetric _ _ _ hp.length hs]
    rfl
  · intro i k h u hu
    have h₁ := ha.sweepSum_inBlock (hp.cycle t) (show (i+1)+(k+1) ≤ s by omega)
    have h₂ := ha.sweepSum_inBlock (hp.cycle t) (show (i+2)+k ≤ s by omega)
    rw [sweepSum_step, value_add, ha.value_exchange ρ hu (h₁.sub h₂) (by omega), value_sub,
      value_sub]

/-- Equality in the normalization used by the library's finite spectral action. -/
theorem Laws.value_difference (ha : Laws q t A) (hq : q ≠ 0) (ρ : K →+* L)
    (hp : InBlock n s p)
    (hs : ∀ e : Equiv.Perm (Fin s), MvPolynomial.rename e (decode s p) = decode s p)
    {x : Fin s → L} (hx : Function.Injective x) :
    value ρ x ((q * (q⁻¹)^s) • sweepSum q 0 s (ASEP.cycle t p)) =
      ∑ j, FiniteKernel.differenceWeight Finset.univ x (ρ q)⁻¹ j *
        value ρ (shift (ρ t) x j) p := by
  rw [value_smul, map_mul, map_pow, map_inv₀, ha.value_sweepSum ρ hp hs hx,
    ← shiftSum_differenceWeight ((map_ne_zero ρ).mpr hq), Finset.card_univ, Fintype.card_fin]


end LeanSF.HKOYEPositivity.ASEP

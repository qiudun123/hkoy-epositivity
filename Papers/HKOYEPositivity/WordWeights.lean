module

public import SymmetricFunctions.Core.Macdonald
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Rational weights of a finite Hecke sweep

The partial sum on a suffix has the same two-step recursion as the
operator on words. All denominators concern distinct independent
variables. The comparison to the library difference operator uses
the inverse of the Hecke parameter.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

variable {ι K : Type*} [DecidableEq ι] [Field K]

/-- Coefficient of the swapped term in the rational Hecke operator. -/
def swapFactor (q a b : K) : K := (q*a-b)/(a-b)

/-- Partial Macdonald sum with arbitrary shifted values y. -/
def shiftSum (q : K) (S : Finset ι) (x y : ι → K) : K :=
  ∑ i ∈ S, (∏ j ∈ S.erase i, swapFactor q (x i) (x j)) * y i

theorem swapFactor_add (q : K) {a b : K} (h : a ≠ b) :
    swapFactor q a b + swapFactor q b a = 1+q := by
  unfold swapFactor
  have hab := sub_ne_zero.mpr h
  have hba := sub_ne_zero.mpr h.symm
  field_simp
  ring

theorem swapFactor_three (q : K) {a b c : K} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    swapFactor q c a * swapFactor q c b =
      (1 + q - swapFactor q a b) * swapFactor q c b +
      swapFactor q a b * swapFactor q c a - q := by
  unfold swapFactor
  have h₁ := sub_ne_zero.mpr hab
  have h₂ := sub_ne_zero.mpr hca
  have h₃ := sub_ne_zero.mpr hcb
  field_simp
  ring

theorem shiftSum_insert (q : K) {S : Finset ι} {a : ι} (ha : a ∉ S) (x y : ι → K) :
    shiftSum q (insert a S) x y = (∏ j ∈ S, swapFactor q (x a) (x j)) * y a +
      ∑ i ∈ S, swapFactor q (x i) (x a) * (∏ j ∈ S.erase i, swapFactor q (x i) (x j)) * y i := by
  rw [shiftSum, Finset.sum_insert ha, Finset.erase_insert ha]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hne : a ≠ i := fun e => ha (e ▸ hi)
  rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]

theorem shiftSum_pair (q : K) {S : Finset ι} {a b : ι} (ha : a ∉ S) (hb : b ∉ S)
    (hne : a ≠ b) (x y : ι → K) :
    shiftSum q (insert a (insert b S)) x y =
      swapFactor q (x a) (x b) * (∏ j ∈ S, swapFactor q (x a) (x j)) * y a +
      (swapFactor q (x b) (x a) * (∏ j ∈ S, swapFactor q (x b) (x j)) * y b +
      ∑ i ∈ S, swapFactor q (x i) (x a) *
        (swapFactor q (x i) (x b) * (∏ j ∈ S.erase i, swapFactor q (x i) (x j))) * y i) := by
  rw [shiftSum_insert q (by simp [ha,hne]), Finset.prod_insert hb, Finset.sum_insert hb,
    Finset.erase_insert hb]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : b ≠ i := fun e => hb (e ▸ hi)
  rw [Finset.erase_insert_of_ne hi', Finset.prod_insert (by simp [hb])]

theorem shiftSum_step (q : K) {S : Finset ι} {a b : ι} (ha : a ∉ S) (hb : b ∉ S)
    (hne : a ≠ b) {x : ι → K} (hx : Function.Injective x) (y : ι → K) :
    shiftSum q (insert a (insert b S)) x y =
      shiftSum q (insert b S) x y + (q * (shiftSum q (insert b S) x y - shiftSum q S x y) -
      swapFactor q (x a) (x b) * (shiftSum q (insert b S) x y - shiftSum q (insert a S) x y)) := by
  have hba := swapFactor_add q (hx.ne hne)
  have h : ∑ i ∈ S, swapFactor q (x i) (x a) *
      (swapFactor q (x i) (x b) * (∏ j ∈ S.erase i, swapFactor q (x i) (x j))) * y i =
      (1+q-swapFactor q (x a) (x b)) *
        (∑ i ∈ S, swapFactor q (x i) (x b) * (∏ j ∈ S.erase i, swapFactor q (x i) (x j)) * y i) +
      swapFactor q (x a) (x b) *
        (∑ i ∈ S, swapFactor q (x i) (x a) * (∏ j ∈ S.erase i, swapFactor q (x i) (x j)) * y i) -
      q * shiftSum q S x y := by
    rw [shiftSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := fun e => ha (e ▸ hi)
    have hib : i ≠ b := fun e => hb (e ▸ hi)
    rw [← mul_assoc, swapFactor_three q (hx.ne hne) (hx.ne hia) (hx.ne hib)]
    ring
  rw [shiftSum_pair q ha hb hne, shiftSum_insert q ha, shiftSum_insert q hb, h]
  rw [show swapFactor q (x b) (x a) = 1+q-swapFactor q (x a) (x b) by
    rw [← hba, add_sub_cancel_left]]
  ring

theorem shiftSum_congr (q : K) (S : Finset ι) {x x' y y' : ι → K}
    (hx : ∀ i ∈ S, x i = x' i) (hy : ∀ i ∈ S, y i = y' i) :
    shiftSum q S x y = shiftSum q S x' y' := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hx i hi, hy i hi]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [hx j (Finset.mem_of_mem_erase hj)]

theorem shiftSum_swap (q : K) {S : Finset ι} {a b : ι} (ha : a ∉ S) (hb : b ∉ S)
    (x y : ι → K) :
    shiftSum q (insert b S) (x ∘ Equiv.swap a b) (y ∘ Equiv.swap a b) =
      shiftSum q (insert a S) x y := by
  have he (i : ι) (hi : i ∈ S) : Equiv.swap a b i = i :=
    Equiv.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hi)) (fun e => hb (e ▸ hi))
  rw [shiftSum_insert q hb, shiftSum_insert q ha]
  simp only [Function.comp_apply, Equiv.swap_apply_right]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [he j hj]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [he i hi]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by rw [he j (Finset.mem_of_mem_erase hj)]

theorem shiftSum_untouched (q : K) {S : Finset ι} {a b : ι}
    (ha : a ∉ S) (hb : b ∉ S) (x y : ι → K) :
    shiftSum q S (x ∘ Equiv.swap a b) (y ∘ Equiv.swap a b) = shiftSum q S x y := by
  have he (i : ι) (hi : i ∈ S) : Equiv.swap a b i = i :=
    Equiv.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hi)) (fun e => hb (e ▸ hi))
  exact shiftSum_congr q S (fun i hi => congrArg x (he i hi)) (fun i hi => congrArg y (he i hi))

theorem shiftSum_differenceWeight {q : K} (hq : q ≠ 0) (S : Finset ι) (x y : ι → K) :
    q * (q⁻¹)^S.card * shiftSum q S x y =
      ∑ i ∈ S, FiniteKernel.differenceWeight S x q⁻¹ i * y i := by
  rw [shiftSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : S.card = (S.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
  rw [hc, pow_succ', mul_inv_cancel_left₀ hq, ← mul_assoc,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [swapFactor, ← mul_div_assoc, mul_sub, inv_mul_cancel_left₀ hq]

/-- The suffix beginning at the site with zero-based index i. -/
def suffix (s i : ℕ) : Finset (Fin s) := Finset.univ.filter (fun j => i ≤ j.val)

theorem suffix_zero (s : ℕ) : suffix s 0 = Finset.univ := by simp [suffix]

theorem suffix_end (s : ℕ) : suffix s s = ∅ := by
  ext j
  simp [suffix, j.isLt.not_ge]

theorem suffix_insert {s i : ℕ} (hi : i < s) :
    suffix s i = insert ⟨i,hi⟩ (suffix s (i+1)) := by
  ext j
  simp only [suffix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

theorem suffix_notMem {s i : ℕ} {j : Fin s} (h : j.val < i) : j ∉ suffix s i := by
  simp [suffix, h.not_ge]

/-- Recover the full sum from a two-step Hecke recursion on the suffix.
The second argument of F is the suffix length. -/
theorem shiftSum_recursion {s : ℕ} (q : K) (Y : (Fin s → K) → Fin s → K)
    (F : ℕ → ℕ → (Fin s → K) → K)
    (hY : ∀ x e, Y (x ∘ (e : Equiv.Perm (Fin s))) = Y x ∘ e)
    (hzero : ∀ i x, F i 0 x = 0)
    (hone : ∀ i (h : i+1 = s) x, F i 1 x = Y x ⟨i,by omega⟩)
    (hstep : ∀ i k (h : i+(k+2) = s) x, Function.Injective x →
      let a : Fin s := ⟨i,by omega⟩
      let b : Fin s := ⟨i+1,by omega⟩
      let u := x ∘ Equiv.swap a b
      F i (k+2) x = F (i+1) (k+1) x + (q * (F (i+1) (k+1) x - F (i+2) k x) -
        swapFactor q (x a) (x b) *
          ((F (i+1) (k+1) x - F (i+2) k x) - (F (i+1) (k+1) u - F (i+2) k u))))
    (i k : ℕ) (h : i+k = s) (x : Fin s → K) (hx : Function.Injective x) :
    F i k x = shiftSum q (suffix s i) x (Y x) := by
  induction k using Nat.twoStepInduction generalizing i x with
  | zero =>
    rw [Nat.add_zero] at h
    rw [h, hzero, suffix_end, shiftSum, Finset.sum_empty]
  | one =>
    rw [hone i h, suffix_insert (by omega), h, suffix_end]
    simp [shiftSum]
  | more k ih₀ ih₁ =>
    let a : Fin s := ⟨i, by omega⟩
    let b : Fin s := ⟨i+1, by omega⟩
    have hab : a ≠ b := fun e => Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg Fin.val e)
    have ha : a ∉ suffix s (i+2) := suffix_notMem (by simp [a])
    have hb : b ∉ suffix s (i+2) := suffix_notMem (by simp [b])
    have hu := hx.comp (Equiv.swap a b).injective
    rw [hstep i k h x hx]
    rw [ih₁ (i+1) (by omega) x hx, ih₀ (i+2) (by omega) x hx,
      ih₁ (i+1) (by omega) _ hu, ih₀ (i+2) (by omega) _ hu,
      hY, suffix_insert (show i < s by omega), suffix_insert (show i+1 < s by omega),
      shiftSum_swap q ha hb, shiftSum_untouched q ha hb, sub_sub_sub_cancel_right,
      shiftSum_step q ha hb hab hx]


end LeanSF.HKOYEPositivity.ASEP

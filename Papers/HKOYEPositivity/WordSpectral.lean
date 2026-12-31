module

public import Papers.HKOYEPositivity.WordDual
import Mathlib.Tactic.Ring

/-! # The sum of cyclic Hecke sweeps in word coordinates

Pass the last shift through the adjacent generators, from right to left.
For invariant input the coefficient at any word acquires a scalar.
We compute that scalar in decreasing order by proving two permutation
identities for the recursion. Equal letters require no division by
a multiplicity.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

variable {K : Type*} [Field K] {q t : K} {A : WordBasis K}

/-- Weight of one marked letter after passing through the suffix. -/
def sweepWeight (q t : K) (a : ℕ) : List ℕ → K
  | [] => t ^ a
  | b :: R => if a < b then sweepWeight q t a R + (q-1) * sweepWeight q t b R
    else q * sweepWeight q t a R

/-- Sum of all cyclic sweeps. -/
def spectrum (q t : K) : List ℕ → K
  | [] => 0
  | a :: R => sweepWeight q t a R + spectrum q t R

theorem sweepWeight_perm (q t : K) {u v : List ℕ} (hp : u.Perm v) (a : ℕ) :
    sweepWeight q t a u = sweepWeight q t a v := by
  induction hp generalizing a with
  | nil => rfl
  | cons b _ ih => rw [sweepWeight, sweepWeight, ih a, ih b]
  | swap b c R =>
    by_cases he : b = c
    · rw [he]
    simp only [sweepWeight]
    split_ifs <;> first | omega | ring
  | trans _ _ h₁ h₂ => exact (h₁ a).trans (h₂ a)

theorem spectrum_perm (q t : K) {u v : List ℕ} (hp : u.Perm v) :
    spectrum q t u = spectrum q t v := by
  induction hp with
  | nil => rfl
  | cons b hp ih => rw [spectrum, spectrum, sweepWeight_perm q t hp b, ih]
  | swap b c R =>
    by_cases he : b = c
    · rw [he]
    simp only [spectrum, sweepWeight]
    split_ifs <;> first | omega | ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem sweepWeight_max (q t : K) (a : ℕ) (R : List ℕ) (ha : ∀ b ∈ R, a ≥ b) :
    sweepWeight q t a R = q ^ R.length * t ^ a := by
  induction R with
  | nil => simp [sweepWeight]
  | cons b R ih =>
    rw [sweepWeight, ite_eq_right (not_lt.mpr (ha b (by simp))), ih
      (fun c hc => ha c (List.mem_cons_of_mem b hc)), List.length_cons, pow_succ]
    ring

/-- Normalize the decreasing-order formula for comparison with the
finite difference operator. -/
theorem spectrum_descending (t : K) (hq : q ≠ 0) {w : List ℕ}
    (h : w.Pairwise (· ≥ ·)) :
    q * (q⁻¹)^w.length * spectrum q t w =
      ∑ i ∈ Finset.range w.length, (q⁻¹)^i * t ^ w[i]?.getD 0 := by
  induction w with
  | nil => simp [spectrum]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.pairwise_cons.mp h
    rw [spectrum, sweepWeight_max _ _ _ _ ha, List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      pow_zero, one_mul, pow_succ', mul_assoc, ← Finset.mul_sum]
    rw [← ih hw, mul_left_comm q q⁻¹, mul_assoc q ((q⁻¹)^w.length), inv_mul_cancel_left₀ hq,
      inv_mul_cancel_left₀ hq, mul_add, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq),
      one_mul, add_comm]

/-- Invariance among rearrangements of the given length. -/
def Invariant (A : WordBasis K) (s : ℕ) (p : Space K) : Prop :=
  ∀ {v w : List ℕ}, v.length = s → v.Perm w → A.coord v p = A.coord w p

theorem Laws.invariant (ha : Laws q t A) (hq : q ≠ 0) {s : ℕ} {p : Space K}
    (he : ∀ i : ℕ, i+1 < s → exchange q i p = q • p) : Invariant A s p := by
  suffices h : ∀ (L : List ℕ) {v w : List ℕ}, (L ++ v).length = s → v.Perm w →
      A.coord (L ++ v) p = A.coord (L ++ w) p from fun _ _ hl hp => h [] hl hp
  intro L v w hl hp
  induction hp generalizing L with
  | nil => rfl
  | cons a hp ih => simpa using ih (L ++ [a]) (by simpa using hl)
  | swap b a R =>
    have h := DFunLike.congr_fun (ha.exchange_coord L R a b) p
    rw [LinearMap.comp_apply, he L.length (by rw [← hl]; simp), map_smul, smul_eq_mul] at h
    split at h
    · rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
      linear_combination h
    · rw [LinearMap.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hq h
  | trans hp _ ih₁ ih₂ =>
    exact (ih₁ L hl).trans (ih₂ L (by simp only [List.length_append, ← hp.length_eq] at hl ⊢; exact hl))

/-- Move one shift across k adjacent sites starting at the right. -/
noncomputable def sweep (q : K) (i : ℕ) : ℕ → Module.End K (Space K)
  | 0 => LinearMap.id
  | k+1 => (exchange q i).comp (sweep q (i+1) k)

/-- Sum of the partial sweeps on a consecutive suffix of length k. -/
noncomputable def sweepSum (q : K) (i : ℕ) : ℕ → Module.End K (Space K)
  | 0 => 0
  | k+1 => sweep q i k + sweepSum q (i+1) k

theorem sweepSum_step (q : K) (i k : ℕ) (p : Space K) :
    sweepSum q i (k+2) p = sweepSum q (i+1) (k+1) p +
      exchange q i (sweepSum q (i+1) (k+1) p - sweepSum q (i+2) k p) := by
  rw [sweepSum, sweep, LinearMap.add_apply, LinearMap.comp_apply, add_comm,
    sweepSum, LinearMap.add_apply, add_sub_cancel_right]

variable {p : Space K} {s : ℕ}

theorem Laws.sweep_coord (ha : Laws q t A) (hi : Invariant A s p)
    (L : List ℕ) (a : ℕ) (R : List ℕ) (hl : (L ++ a :: R).length = s) :
    A.coord (L ++ a :: R) (sweep q L.length R.length (ASEP.cycle t p)) =
      sweepWeight q t a R * A.coord (L ++ a :: R) p := by
  induction R generalizing L a with
  | nil =>
    have h := DFunLike.congr_fun (ha.cycle_coord L a) p
    rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul,
      ← hi hl (show (L ++ [a]).Perm (a :: L) from by simp)] at h
    exact h
  | cons b R ih =>
    have hswap := (List.Perm.swap b a R).append_left L
    have h₁ := ih (L ++ [b]) a (by simpa using hswap.length_eq.symm.trans hl)
    have h₂ := ih (L ++ [a]) b (by simpa using hl)
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append,
      List.nil_append] at h₁ h₂
    rw [← hi hl hswap] at h₁
    rw [List.length_cons, sweep, LinearMap.comp_apply,
      ← LinearMap.comp_apply, ha.exchange_coord, sweepWeight]
    split
    · rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h₁, h₂]
      ring
    · rw [LinearMap.smul_apply, smul_eq_mul, h₁, mul_assoc]

theorem Laws.sweepSum_coord (ha : Laws q t A) (hi : Invariant A s p)
    (L R : List ℕ) (hl : (L ++ R).length = s) :
    A.coord (L ++ R) (sweepSum q L.length R.length (ASEP.cycle t p)) =
      spectrum q t R * A.coord (L ++ R) p := by
  induction R generalizing L with
  | nil => simp [sweepSum, spectrum]
  | cons a R ih =>
    have h := ih (L ++ [a]) (by simpa using hl)
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append,
      List.nil_append] at h
    rw [List.length_cons, sweepSum, LinearMap.add_apply, map_add,
      ha.sweep_coord hi _ _ _ hl, h, spectrum, add_mul]

/-- Scalar equation for the first Macdonald difference operator. -/
theorem Laws.spectrum_coord (ha : Laws q t A) (hi : Invariant A s p)
    {w : List ℕ} (hw : w.length = s) :
    A.coord w (sweepSum q 0 s (ASEP.cycle t p)) = spectrum q t w * A.coord w p := by
  have he := ha.sweepSum_coord hi [] w hw
  simpa only [List.nil_append, List.length_nil, hw] using he


end LeanSF.HKOYEPositivity.ASEP

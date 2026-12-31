module

public import Papers.HKOYEPositivity.QueuePair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Exchange of the two lower sites of one queue row

At the larger of the two lower labels a target and a skip interchange.
A hole has no target, so the corresponding coefficient is different.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

variable {K : Type*} [Field K] {q : K} {P : Context K} {m b c u v : ℕ}

/-- A pair of columns with its strict vertical constraints. -/
noncomputable def pair (P : Context K) (m b c v u : ℕ) : K :=
  if v < b ∧ u < c then ∏ r ∈ levels m, site P b c v u r else 0

noncomputable def headFactor (P : Context K) (m b v : ℕ) : K :=
  if b ≤ m+1 then P (b-1) (if v+1 = b then 0 else 2) 3 else 1

theorem pair_split (P : Context K) (m : ℕ) (hc : c < b) (hu : u < c) (hv : v < b) :
    pair P m b c v u = headFactor P m b v * rest P m b c v u := by
  rw [pair, ite_eq_left ⟨hv,hu⟩, headFactor, rest]
  split
  · rename_i hm
    have he : b-1 ∈ levels m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.mul_prod_erase _ _ he]
    simp [site, code, show ¬ b ≤ b-1 by omega, show b-1+1 = b by omega,
      show c ≤ b-1 by omega, show v = b-1 ↔ v+1 = b by omega]
  · rename_i hm
    have he : b-1 ∉ levels m := by simp [levels]; omega
    rw [Finset.erase_eq_of_notMem he, one_mul]

theorem Local.pair_reverse (h : Local q P) (hc : c < b) (hu : u < c)
    (hv : v < b) (hm : v ≤ m) :
    (if b ≤ m+1 then 1 else q) * pair P m c b u v =
      (if v+1 = b then 1 else q) * headFactor P m b v * revRest P m b c v u := by
  rw [pair, ite_eq_left (And.intro hu hv), headFactor, revRest]
  by_cases he : b ≤ m+1
  · have hi : b-1 ∈ levels m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [ite_eq_left he, ite_eq_left he, one_mul, ← Finset.mul_prod_erase _ (site P c b u v) hi]
    congr 1
    simp only [site, code, show ¬ b ≤ b-1 by omega, show b-1+1 = b by omega,
      show c ≤ b-1 by omega, show v = b-1 ↔ v+1 = b by omega, ↓reduceIte]
    split <;> simp [h.blank,h.target]
  · have hi : b-1 ∉ levels m := by simp [levels]; omega
    rw [Finset.erase_eq_of_notMem hi, ite_eq_right he, ite_eq_right he,
      ite_eq_right (by omega : v+1 ≠ b), mul_one]

theorem Local.pair_equal (h : Local q P) (m b u v : ℕ) :
    pair P m b b u v = pair P m b b v u := by
  simp only [pair, and_comm]
  split
  · exact Finset.prod_congr rfl fun r _ => h.equal_lower r b u v
  · rfl

/-- The exchange coefficient when the requested pair is weakly descending. -/
theorem Local.pair_ge (h : Local q P) (hc : c < b) (hm : v ≤ m) (huv : v ≤ u) :
    (if b ≤ m+1 then 1 else q) * pair P m c b u v = q * pair P m b c v u := by
  by_cases hu : u < c
  · have hv : v < b := by omega
    rw [h.pair_reverse hc hu hv hm, pair_split _ _ hc hu hv, h.rest_reverse hc hu (.inr huv),
      ite_eq_right (by omega : v+1 ≠ b), mul_assoc]
  · simp [pair, hu]

/-- The remaining exchange coefficient includes the contribution of a matched pair. -/
theorem Local.pair_lt (h : Local q P) (hc : c < b) (hm : v ≤ m) (huv : u < v) :
    (if b ≤ m+1 then 1 else q) * pair P m c b u v =
      pair P m b c v u + (q-1)*pair P m b c u v := by
  by_cases hu : u < c
  · by_cases hv : v < b
    · rw [h.pair_reverse hc hu hv hm, pair_split _ _ hc hu hv]
      by_cases ha : v < c
      · rw [pair_split _ _ hc ha (show u < b by omega),
          show headFactor P m b u = headFactor P m b v by
            simp [headFactor, show u+1 ≠ b by omega, show v+1 ≠ b by omega],
          ite_eq_right (by omega : v+1 ≠ b), h.rest_inside hc huv ha hm]
        ring
      · rw [show pair P m b c u v = 0 by simp [pair,ha], mul_zero, add_zero]
        by_cases he : v+1 = b
        · rw [ite_eq_left he, one_mul, h.rest_reverse hc hu (.inl he)]
        · rw [ite_eq_right he, h.rest_cross hc hu (by omega) (by omega) hm]
          ring
    · simp [pair,hv,show ¬ v < c by omega]
  · simp [pair,hu,show ¬ v < c by omega]

/-- Restore the zero used for a vacant lower site in the paper. -/
def lower (m b : ℕ) : ℕ := if b = 0 then m+2 else b

noncomputable def entry (P : Context K) (m b c u v : ℕ) : K :=
  pair P m (lower m b) (lower m c) u v

theorem Local.exchange (h : Local q P) (hq : q ≠ 0) (hc : c < b) (hb : b ≤ m+1)
    (hu : u ≤ m) (hv : v ≤ m) :
    entry P m c b u v =
      (if u < v then entry P m b c v u + (q-1)*entry P m b c u v
       else q * entry P m b c v u) +
      (if c = 0 then (1-q)*entry P m b c u v else 0) := by
  have hb' : b ≠ 0 := by omega
  by_cases hz : c = 0
  · subst c
    simp only [entry, lower, hb', ↓reduceIte]
    have he : b < m+2 := by omega
    have sw := fun {x y : ℕ} (hx : x ≤ m) (hxy : x ≤ y) => h.pair_ge he hx hxy
    by_cases huv : u < v
    · have e := sw hu huv.le
      simp only [show ¬ m+2 ≤ m+1 by omega, ↓reduceIte] at e
      rw [ite_eq_left huv]
      rw [← mul_left_cancel₀ hq e]
      ring
    · rw [ite_eq_right huv]
      have e := sw hv (le_of_not_gt huv)
      simp only [show ¬ m+2 ≤ m+1 by omega, ↓reduceIte] at e
      by_cases hlt : v < u
      · have a := h.pair_lt he hu hlt
        simp only [show ¬ m+2 ≤ m+1 by omega, ↓reduceIte] at a
        rw [← mul_left_cancel₀ hq e] at a
        linear_combination -a
      · have eq : u = v := by omega
        subst v
        rw [← mul_left_cancel₀ hq e]
        ring
  · simp only [entry, lower, hb', hz, ↓reduceIte, add_zero]
    by_cases huv : u < v
    · simpa [hb,huv] using h.pair_lt hc hv huv
    · simpa [hb,huv] using h.pair_ge hc hv (le_of_not_gt huv)

end LeanSF.HKOYEPositivity.MLQ

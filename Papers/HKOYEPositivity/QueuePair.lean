module

public import Papers.HKOYEPositivity.QueueEnumeration
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-! # Two neighboring columns, resolved by label

The lower label b is encoded as m+2 for a hole. An upper label u is
decreased by one. Admissibility in this convention is u < b. At label r,
a vertical match removes both sites. A smaller lower ball remains free.
A larger lower ball has already been taken.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

/-- The local letter after processing higher labels and forced matches. -/
def code (r b u : ℕ) : Fin 4 :=
  if b ≤ r then 3
  else if b = r+1 then (if u = r then 0 else 2)
  else if u = r then 1 else 0

variable {K : Type*} [Field K] {q : K}

/-- Context of a pair of columns in every label strip. -/
abbrev Context (K : Type*) := ℕ → Fin 4 → Fin 4 → K

/-- Exactly the four local identities required in a fixed context. -/
structure Local (q : K) (P : Context K) : Prop where
  blank : ∀ r a, P r 0 a = P r a 0
  source : ∀ r, P r 1 3 = q * P r 3 1
  target : ∀ r, P r 3 2 = q * P r 2 3
  matchBall : ∀ r, P r 1 2 = q * P r 2 1 + (1-q) * P r 0 0

variable {P : Context K} {m b c v u r : ℕ}

def levels (m : ℕ) := Finset.Icc 1 m

noncomputable def site (P : Context K) (b c v u r : ℕ) : K :=
  P r (code r b v) (code r c u)

/-- Product over all labels except the larger of the lower labels. -/
noncomputable def rest (P : Context K) (m b c v u : ℕ) : K :=
  ∏ r ∈ (levels m).erase (b-1), site P b c v u r

noncomputable def revRest (P : Context K) (m b c v u : ℕ) : K :=
  ∏ r ∈ (levels m).erase (b-1), site P c b u v r

theorem Local.equal_lower (h : Local q P) (r b u v : ℕ) :
    site P b b u v r = site P b b v u r := by
  unfold site code
  by_cases a : b ≤ r
  · simp [a]
  by_cases d : b = r+1 <;> by_cases e : u = r <;> by_cases f : v = r <;>
    simp [a,d,e,f,h.blank]

theorem Local.reverse_off (h : Local q P) (hr : r ≠ b-1) (hc : c < b)
    (hv : v + 1 = b ∨ r ≠ v) :
    site P b c v u r = site P c b u v r := by
  by_cases hb : b ≤ r
  · simp [site, code, hb, show c ≤ r by omega]
  have hn : code r b v = 0 := by
    simp [code, hb, show b ≠ r+1 by omega, show v ≠ r by omega]
  rw [site, site, hn, h.blank]

theorem Local.compare_off (h : Local q P) (hc : c < b)
    (hu : u < v) (hv : v < c) (hne : r ≠ v) :
    site P b c v u r = site P b c u v r := by
  by_cases hr' : r = u
  · subst r
    simp [site, code, show ¬ b ≤ u by omega, show b ≠ u+1 by omega,
      show ¬ c ≤ u by omega, show c ≠ u+1 by omega, hu.ne', h.blank]
  simp [site, code, Ne.symm hr', Ne.symm hne]

theorem Local.rest_reverse (h : Local q P) (hc : c < b) (hu : u < c)
    (hv : v + 1 = b ∨ v ≤ u) :
    rest P m b c v u = revRest P m b c v u := by
  apply Finset.prod_congr rfl
  intro r hr
  have hne := (Finset.mem_erase.mp hr).1
  by_cases hr' : r = v
  · subst r
    have h1 : ¬ c ≤ v := by omega
    have h2 : ¬ b ≤ v := by omega
    have h3 : b ≠ v+1 := by omega
    by_cases hv' : u = v
    · by_cases hc' : c = v+1 <;> simp [site, code, h1, h2, h3, hv', hc', h.blank]
    · simp [site, code, h1, h2, h3, hv', show c ≠ v+1 by omega, h.blank]
  · exact h.reverse_off hne hc (.inr hr')

theorem Local.rest_cross (h : Local q P) (hc : c < b) (hu : u < c)
    (hv : c ≤ v) (hb : v+1 < b) (hm : v ≤ m) :
    rest P m b c v u = q * revRest P m b c v u := by
  have he : v ∈ (levels m).erase (b-1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega,hm⟩⟩
  have ho : ∏ r ∈ ((levels m).erase (b-1)).erase v, site P b c v u r =
      ∏ r ∈ ((levels m).erase (b-1)).erase v, site P c b u v r := by
    apply Finset.prod_congr rfl
    intro r hr
    obtain ⟨hrv,hr⟩ := Finset.mem_erase.mp hr
    exact h.reverse_off (Finset.mem_erase.mp hr).1 hc (.inr hrv)
  rw [rest, revRest, ← Finset.mul_prod_erase _ _ he, ← Finset.mul_prod_erase _ (site P c b u v) he,
    ho, ← mul_assoc]
  simp only [site, code, hv, show ¬ b ≤ v by omega, show b ≠ v+1 by omega,
    ↓reduceIte, h.source]

theorem Local.rest_inside (h : Local q P) (hc : c < b) (hu : u < v)
    (hv : v < c) (hm : v ≤ m) :
    rest P m b c v u = q * revRest P m b c v u + (1-q) * rest P m b c u v := by
  have he : v ∈ (levels m).erase (b-1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega,hm⟩⟩
  let s := ((levels m).erase (b-1)).erase v
  have ho : ∏ r ∈ s, site P b c v u r = ∏ r ∈ s, site P c b u v r := by
    apply Finset.prod_congr rfl
    intro r hr
    obtain ⟨hrv,hr⟩ := Finset.mem_erase.mp hr
    exact h.reverse_off (Finset.mem_erase.mp hr).1 hc (.inr hrv)
  have ha : ∏ r ∈ s, site P b c v u r = ∏ r ∈ s, site P b c u v r := by
    apply Finset.prod_congr rfl
    intro r hr
    exact h.compare_off hc hu hv (Finset.mem_erase.mp hr).1
  have hl : site P b c v u v = q * site P c b u v v + (1-q) * site P b c u v v := by
    by_cases e : c = v+1
    · simp only [site, code, show ¬ b ≤ v by omega, show b ≠ v+1 by omega,
        show ¬ c ≤ v by omega, ite_eq_left e, hu.ne, ↓reduceIte, h.matchBall]
    · simp only [site, code, show ¬ b ≤ v by omega, show b ≠ v+1 by omega,
        show ¬ c ≤ v by omega, e, hu.ne, ↓reduceIte, h.blank]
      ring
  rw [rest, revRest, rest, ← Finset.mul_prod_erase _ _ he,
    ← Finset.mul_prod_erase _ (site P c b u v) he,
    ← Finset.mul_prod_erase _ (site P b c u v) he, ← ho, ← ha, hl]
  ring
end LeanSF.HKOYEPositivity.MLQ

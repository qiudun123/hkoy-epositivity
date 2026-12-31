module

public import Papers.HKOYEPositivity.FixedBlocks

/-! # Supplementary block bounds and size statistics from an earlier draft

Count the nonzero entries of the actual checked table. For each stored entry
a nonzero evaluation witnesses nonvanishing. For the 193 residual sums the
reported rational weights are read before distributing the common multiplier.
-/

public section

namespace LeanSF.HKOYEPositivity.Certificate.Statistics

open Separation

/-- Row size, extended by zeros. -/
@[expose] def part (μ : Shape) (i : ℕ) : ℕ :=
  μ[i]?.getD 0

/-- The largest drop in row size across b steps. -/
@[expose] def dropWidth (μ : Shape) (b : ℕ) : ℕ :=
  (((List.range μ.length).map fun i => part μ i - part μ (i+b)).max?).getD 0

/-- The three bounds on block parameters, with zero-based part indexing. -/
@[expose] def InRange (μ : Shape) (B : Block) : Prop :=
  B.b ≤ μ.length ∧ B.c ≤ (dropWidth μ B.b : ℤ) - 1 ∧
    B.c - (B.r : ℤ) + 1 ≥ 1 - (part μ (B.b-1) : ℤ)

/-- Check the inequalities for a single block. -/
@[expose] def inRange (μ : Shape) (B : Block) : Bool :=
  decide (B.b ≤ μ.length ∧ B.c ≤ (dropWidth μ B.b : ℤ) - 1 ∧
    B.c - (B.r : ℤ) + 1 ≥ 1 - (part μ (B.b-1) : ℤ))

/-- Check all blocks, including the common factors. -/
@[expose] def entryRange (μ : Shape) (E : Entry) : Bool :=
  E.common.all (inRange μ) && E.terms.all fun r => r.extra.all (inRange μ)

/-- The checked bounds hold on every factor of every cross term. -/
theorem entryRange_sound {μ : Shape} {E : Entry} (h : entryRange μ E = true)
    (r : Residual) (hr : r ∈ E.terms) (B : Block) (hb : B ∈ E.common ++ r.extra) :
    InRange μ B := by
  simp only [entryRange, Bool.and_eq_true, List.all_eq_true, inRange, decide_eq_true_eq] at h
  exact (List.mem_append.mp hb).elim (h.1 B) (h.2 r hr B)

/-- A denominator-cleared coefficient embeds into the Laurent ring by
multiplying its recovered rational form by the denominator. -/
theorem cleared {r : Row} (hd : 0 < r.denominator) (ν : Shape) :
    scalar r.denominator * r.laurent ν = extendCoeffs (r.coeff ν) := by
  have hn : (r.denominator : ℚ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [Row.laurent, Entry.laurent, ← mul_assoc, ← scalar_mul, mul_inv_cancel₀ hn]
  simp [scalar, Row.coeff]

/-- For stored entries, an integer evaluation away from every specialized
zero verifies nonvanishing. Missing entries are checked as zero by definition. -/
@[expose] noncomputable def test (n : ℕ) (p : Shape × Shape) : Bool :=
  let r := (tableByDegree n).row p.1
  let E := r.entry p.2
  decide (0 < r.denominator) && entryRange p.1 E &&
    (!stored n p || decide (E.expr.value 4 40 ≠ 0))

/-- The support count agrees with the mathematical nonzero-coefficient count. -/
theorem nonzero_iff {n : ℕ} {μ ν : Shape} (h : test n (μ,ν) = true) :
    stored n (μ,ν) = true ↔ ((tableByDegree n).row μ).laurent ν ≠ 0 := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  constructor
  · intro hs he
    have hv := h.2.resolve_left (by simp [hs])
    apply value_ne hv
    apply extend_injective
    rw [map_zero]
    exact (cleared h.1.1 ν).symm.trans (by rw [he, mul_zero])
  · intro hn
    cases he : ((tableByDegree n).row μ).entries.lookup ν with
    | some a => simp [stored, he]
    | none =>
      apply False.elim
      apply hn
      rw [Row.laurent, Entry.laurent]
      change _ * extendCoeffs (((tableByDegree n).row μ).coeff ν) = _
      rw [Row.coeff_missing he, map_zero, mul_zero]

/-- Pair lists do not repeat any source or target shape combination. -/
theorem nodup_pairs (n : ℕ) : (pairs n).Nodup :=
  (partitionLists_nodup n).product (partitionLists_nodup n)

/-- Denominator of a rational coefficient after cancellation. -/
@[expose] def reduced (D z : ℕ) : ℕ :=
  D / Nat.gcd D z

/-- The integer computation really gives the reduced rational denominator. -/
theorem reduced_eq {D : ℕ} (hd : 0 < D) (z : ℕ) :
    reduced D z = ((z : ℚ) / D).den := by
  have h := Rat.den_divInt (↑z) (↑D)
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast,
    ite_eq_right (show (D : ℤ) ≠ 0 by omega)] at h
  exact h.symm

/-- Selected row and column, retaining the degree. -/
abbrev Key := ℕ × Shape × Shape

/-- All nonzero pairs in degrees two through nine. -/
@[expose] def selected : List Key :=
  [2,3,4,5,6,7,8,9].flatMap fun n =>
    ((pairs n).filter (stored n)).map fun p => (n,p)

/-- The corresponding cleared coefficient data. -/
@[expose] def entry (k : Key) : Entry :=
  ((tableByDegree k.1).row k.2.1).entry k.2.2

/-- A direct decomposition has all factors in the common product. -/
@[expose] def direct (k : Key) : Bool :=
  decide (totalLength (entry k).common = k.1)

/-- Pairs requiring a nonempty residual product. -/
@[expose] def residuals : List Key :=
  selected.filter fun k => !direct k

/-- Denominators before distributing the nonnegative common multiplier. -/
@[expose] def denominators : List ℕ :=
  residuals.flatMap fun k =>
    (entry k).terms.map fun r =>
      reduced ((tableByDegree k.1).row k.2.1).denominator r.weight

/-- All residual product lengths. -/
@[expose] def residualLengths : List ℕ :=
  residuals.flatMap fun k => (entry k).terms.map fun r => totalLength r.extra

/-- Range bounds, denominator positivity and exact nonzero support
for every one of the ordered pairs under consideration. -/
theorem tests {n : ℕ} (hn : n ≤ 9) : (pairs n).all (test n) = true := by
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The two classes partition the nonzero entries in degrees two through nine. -/
theorem split_counts :
    selected.length = 900 ∧ (selected.filter direct).length = 707 ∧
      residuals.length = 193 := by
  decide +kernel

/-- Each reported maximum is attained, and each is an upper bound. -/
theorem maxima :
    residualLengths.max? = some 6 ∧
    (residuals.map (fun k => (entry k).terms.length)).max? = some 71 ∧
    denominators.max? = some 50370909 := by
  decide +kernel

/-- An entry is present exactly when its actual Laurent value is nonzero. -/
theorem stored_exact {n : ℕ} (hn : n ≤ 9) {μ ν : Shape} (hp : (μ,ν) ∈ pairs n) :
    stored n (μ,ν) = true ↔ ((tableByDegree n).row μ).laurent ν ≠ 0 :=
  nonzero_iff (List.all_eq_true.mp (tests hn) _ hp)

/-- Every block in every displayed term obeys all three inequalities. -/
theorem range_of_mem {n : ℕ} (hn : n ≤ 9) {μ ν : Shape} (hp : (μ,ν) ∈ pairs n)
    {r : Residual} (hr : r ∈ (entry (n,μ,ν)).terms)
    {B : Block} (hb : B ∈ (entry (n,μ,ν)).common ++ r.extra) :
    InRange μ B := by
  have h := List.all_eq_true.mp (tests hn) _ hp
  simp only [test, Bool.and_eq_true] at h
  exact entryRange_sound h.1.2 r hr B hb

/-- The selected keys are precisely the nonzero ordered pairs of the requested degrees. -/
theorem selected_iff {n : ℕ} {μ ν : Shape} :
    (n,μ,ν) ∈ selected ↔
      2 ≤ n ∧ n ≤ 9 ∧ (μ,ν) ∈ pairs n ∧ ((tableByDegree n).row μ).laurent ν ≠ 0 := by
  have hd : n ∈ [2,3,4,5,6,7,8,9] ↔ 2 ≤ n ∧ n ≤ 9 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [selected, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨p, hp, he⟩ := List.mem_map.mp h
    cases he
    obtain ⟨hm, hs⟩ := List.mem_filter.mp hp
    obtain ⟨h₂, h₉⟩ := hd.mp hi
    exact ⟨h₂, h₉, hm, (stored_exact h₉ hm).mp hs⟩
  · rintro ⟨h₂,h₉,hp,hs⟩
    exact ⟨n,hd.mpr ⟨h₂,h₉⟩,List.mem_map.mpr
      ⟨(μ,ν),List.mem_filter.mpr ⟨hp,(stored_exact h₉ hp).mpr hs⟩,rfl⟩⟩

/-- No repeated key is counted among the 900 coefficients. -/
theorem selected_nodup : selected.Nodup := by
  have hd : [2,3,4,5,6,7,8,9].Nodup := by decide
  apply List.nodup_flatMap.mpr
  constructor
  · intro n _
    exact ((nodup_pairs n).filter _).map (fun _ _ h => (Prod.mk.inj h).2)
  · refine hd.imp ?_
    intro i j hij p hi hj
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hi
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hj
    exact hij (Prod.mk.inj (ha.trans hb.symm)).1

/-- Only the earlier draft's two degree-six examples have nonempty residuals through degree six. -/
theorem small_residuals :
    residuals.filter (fun k => k.1 ≤ 6) =
      [(6,[4,2],[2,2,1,1]), (6,[4,2],[2,2,2])] := by
  decide +kernel

/-- All residual rational coefficients have denominator at most the reported maximum. -/
theorem denominator_le {k : Key} (hk : k ∈ residuals) {r : Residual}
    (hr : r ∈ (entry k).terms) :
    ((r.weight : ℚ) / ((tableByDegree k.1).row k.2.1).denominator).den ≤ 50370909 := by
  have hs := (List.mem_filter.mp hk).1
  obtain ⟨n, μ, ν⟩ := k
  obtain ⟨_, hn, hp, _⟩ := selected_iff.mp hs
  have hd := List.all_eq_true.mp (tests hn) _ hp
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hd
  rw [← reduced_eq hd.1.1]
  exact (List.max?_eq_some_iff.mp maxima.2.2).2 _
    (List.mem_flatMap.mpr ⟨_, hk, List.mem_map.mpr ⟨_,hr,rfl⟩⟩)

/-- Every residual sum has at most 71 terms. -/
theorem size_le {k : Key} (hk : k ∈ residuals) : (entry k).terms.length ≤ 71 :=
  (List.max?_eq_some_iff.mp maxima.2.1).2 _ (List.mem_map.mpr ⟨_, hk, rfl⟩)

/-- The sum of lengths outside the common factors is at most six. -/
theorem residual_length_le {k : Key} (hk : k ∈ residuals) {r : Residual}
    (hr : r ∈ (entry k).terms) : totalLength r.extra ≤ 6 :=
  (List.max?_eq_some_iff.mp maxima.1).2 _
    (List.mem_flatMap.mpr ⟨_, hk, List.mem_map.mpr ⟨_,hr,rfl⟩⟩)

end LeanSF.HKOYEPositivity.Certificate.Statistics

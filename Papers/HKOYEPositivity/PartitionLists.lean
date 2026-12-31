module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.List.Nodup

/-! Ordered finite enumeration of all partition shapes. Parts in a word
decrease weakly; words are generated with their first part increasing. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

/-- The ordered parts without padding. -/
def partitionRows {n : ℕ} (μ : Nat.Partition n) : List ℕ :=
  (YoungDiagram.ofPartition μ).rowLens

/-- Enumerate the positive weakly decreasing words of total n with each
part at most cap. At most fuel parts may be used. -/
def boundedPartitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | fuel + 1, cap, n =>
    if n = 0 then [[]]
    else (List.range (min cap n)).flatMap fun i =>
      (boundedPartitions fuel (i + 1) (n - (i + 1))).map (List.cons (i + 1))

/-- All partitions in increasing lexicographic order. In degree zero the
unique representative is the empty word. -/
def partitionLists (n : ℕ) : List (List ℕ) := boundedPartitions n n n

theorem boundedPartitions_nodup (fuel cap n : ℕ) : (boundedPartitions fuel cap n).Nodup := by
  induction fuel generalizing cap n with
  | zero =>
    rw [boundedPartitions]
    split <;> simp
  | succ fuel ih =>
    rw [boundedPartitions]
    split
    · simp
    · apply List.nodup_flatMap.mpr
      refine ⟨fun i _ => (ih _ _).map (fun _ _ h => (List.cons.inj h).2),
        List.nodup_range.imp ?_⟩
      intro i j hne w hi hj
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
      obtain ⟨_, _, h⟩ := List.mem_map.mp hj
      exact hne (Nat.succ.inj (List.cons.inj h).1.symm)

theorem partitionLists_nodup (n : ℕ) : (partitionLists n).Nodup := boundedPartitions_nodup ..

theorem zero_sum_word {B : List ℕ} (hb : ∀ b ∈ B, 0 < b) (hs : B.sum = 0) : B = [] := by
  by_contra hn
  obtain ⟨b, h⟩ := List.exists_mem_of_ne_nil _ hn
  exact (hb b h).not_ge ((List.le_sum_of_mem h).trans_eq hs)

theorem mem_boundedPartitions {fuel cap n : ℕ} (hf : n ≤ fuel) {B : List ℕ} :
    B ∈ boundedPartitions fuel cap n ↔
      B.sum = n ∧ (∀ b ∈ B, 0 < b) ∧ B.Pairwise (· ≥ ·) ∧ (∀ b ∈ B, b ≤ cap) := by
  induction fuel generalizing cap n B with
  | zero =>
    have h : n = 0 := by omega
    subst n
    rw [boundedPartitions, ite_eq_left rfl, List.mem_singleton]
    exact ⟨fun he => by simp [he], fun h => zero_sum_word h.2.1 h.1⟩
  | succ fuel ih =>
    rw [boundedPartitions]
    split
    next hn =>
      subst n
      rw [List.mem_singleton]
      exact ⟨fun he => by simp [he], fun h => zero_sum_word h.2.1 h.1⟩
    next hn =>
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨i, hi, hw⟩
        obtain ⟨W, hw', rfl⟩ := List.mem_map.mp hw
        rw [List.mem_range, lt_min_iff] at hi
        obtain ⟨hs, hp, hd, hb⟩ := (ih (by omega) (B := W)).mp hw'
        refine ⟨by rw [List.sum_cons]; omega, ?_, List.pairwise_cons.mpr ⟨hb, hd⟩, ?_⟩
        · intro b he
          rcases List.mem_cons.mp he with rfl | h
          · omega
          · exact hp b h
        · intro b he
          rcases List.mem_cons.mp he with rfl | h
          · omega
          · exact (hb b h).trans (by omega)
      · rintro ⟨hs, hp, hd, hb⟩
        cases B with
        | nil => exact absurd hs.symm hn
        | cons b W =>
          have h₁ := hp b List.mem_cons_self
          have h₂ := hb b List.mem_cons_self
          obtain ⟨hle, htail⟩ := List.pairwise_cons.mp hd
          rw [List.sum_cons] at hs
          refine ⟨b - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨W, ?_, ?_⟩⟩
          · rw [Nat.sub_add_cancel h₁]
            exact (ih (by omega)).mpr ⟨by omega, fun a ha => hp a (List.mem_cons_of_mem _ ha),
              htail, hle⟩
          · rw [Nat.sub_add_cancel h₁]

theorem mem_partitionLists {n : ℕ} {B : List ℕ} :
    B ∈ partitionLists n ↔ B.sum = n ∧ (∀ b ∈ B, 0 < b) ∧ B.Pairwise (· ≥ ·) := by
  rw [partitionLists, mem_boundedPartitions le_rfl]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.1, h.2.1, h.2.2, fun _ he => (List.le_sum_of_mem he).trans_eq h.1⟩⟩

theorem partitionRows_mem {n : ℕ} (μ : Nat.Partition n) :
    partitionRows μ ∈ partitionLists n := by
  rw [mem_partitionLists, partitionRows]
  exact ⟨by rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition], YoungDiagram.pos_of_mem_rowLens _,
    (YoungDiagram.rowLens_sorted _).pairwise⟩

theorem partitionRows_injective {n : ℕ} :
    Function.Injective (partitionRows (n := n)) := by
  intro μ ν h
  apply Nat.Partition.ext
  have hh := congrArg (fun B : List ℕ => (B : Multiset ℕ)) h
  simpa only [partitionRows, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
    using hh

theorem exists_partitionRows {n : ℕ} {B : List ℕ} (hb : B ∈ partitionLists n) :
    ∃ μ : Nat.Partition n, partitionRows μ = B := by
  obtain ⟨hs, hp, hd⟩ := mem_partitionLists.mp hb
  let D := YoungDiagram.ofRowLens B hd.sortedGE
  have hr : D.rowLens = B := YoungDiagram.rowLens_ofRowLens_eq_self hp
  have hc : D.card = n := by rw [← YoungDiagram.sum_rowLens_eq_card, hr, hs]
  exact ⟨D.toPartition hc, by rw [partitionRows, YoungDiagram.ofPartition_toPartition, hr]⟩

theorem sum_partitionLists {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List ℕ → M) :
    (∑ μ : Nat.Partition n, f (partitionRows μ)) = ((partitionLists n).map f).sum := by
  rw [← List.sum_toFinset _ (partitionLists_nodup n)]
  refine Finset.sum_bij (fun μ _ => partitionRows μ) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun μ _ => List.mem_toFinset.mpr (partitionRows_mem μ)
  · exact fun _ _ _ _ h => partitionRows_injective h
  · intro B h
    obtain ⟨μ, he⟩ := exists_partitionRows (List.mem_toFinset.mp h)
    exact ⟨μ, Finset.mem_univ _, he⟩

end LeanSF.HKOYEPositivity

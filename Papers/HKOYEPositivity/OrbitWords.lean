module

public import Papers.HKOYEPositivity.Enumeration
public import Papers.HKOYEPositivity.PartitionLists

/-! Distinct padded rearrangements of a partition and their initial arrays.
The upper bound for a prefix is the remaining budget for the entire word. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

/-- All length-s words with total at most n, in increasing lexicographic order.
Reducing the budget after each letter avoids enumerating the full Cartesian box. -/
def wordBox (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | s + 1 => (List.range (n + 1)).flatMap fun a => (wordBox (n - a) s).map (List.cons a)

theorem wordBox_nodup (n s : ℕ) : (wordBox n s).Nodup := by
  induction s generalizing n with
  | zero => simp [wordBox]
  | succ s ih =>
    rw [wordBox]
    apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => (ih _).map (fun _ _ h => (List.cons.inj h).2),
      List.nodup_range.imp ?_⟩
    intro a b hne w ha hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, h⟩ := List.mem_map.mp hb
    exact hne (List.cons.inj h).1.symm

theorem mem_wordBox {w : List ℕ} {n s : ℕ} :
    w ∈ wordBox n s ↔ w.length = s ∧ w.sum ≤ n := by
  induction s generalizing n w with
  | zero =>
    cases w <;> simp [wordBox]
  | succ s ih =>
    rw [wordBox, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hw⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      rw [ih] at hu
      rw [List.mem_range] at ha
      rw [List.length_cons, List.sum_cons]
      omega
    · cases w with
      | nil => simp
      | cons a u =>
        rw [List.length_cons, List.sum_cons]
        rintro ⟨hl, hs⟩
        exact ⟨a, List.mem_range.mpr (by omega),
          List.mem_map.mpr ⟨u, ih.mpr ⟨by omega, by omega⟩, rfl⟩⟩

/-- A finite word extended by zeros outside its length. -/
def wordRow (w : List ℕ) (j : ℕ) : ℕ := w[j]?.getD 0

/-- The orbit of a partition in s positions. -/
def orbitWords {n : ℕ} (s : ℕ) (ν : Nat.Partition n) : List (List ℕ) :=
  (wordBox n s).filter (fun w => w.sum = n ∧ (w : Multiset ℕ).filter (· ≠ 0) = ν.parts)

theorem mem_orbitWords {n s : ℕ} {ν : Nat.Partition n} {w : List ℕ} :
    w ∈ orbitWords s ν ↔ w.length = s ∧ w.sum = n ∧
      (w : Multiset ℕ).filter (· ≠ 0) = ν.parts := by
  rw [orbitWords, List.mem_filter, mem_wordBox, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1.le⟩, h.2⟩⟩

theorem orbitWords_nodup {n : ℕ} (s : ℕ) (ν : Nat.Partition n) :
    (orbitWords s ν).Nodup := (wordBox_nodup _ _).filter _

theorem partitionRows_multiset {n : ℕ} (ν : Nat.Partition n) :
    (partitionRows ν : Multiset ℕ) = ν.parts := by
  rw [partitionRows, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

theorem mem_orbitWords_perm {n s : ℕ} {ν : Nat.Partition n} {w : List ℕ} :
    w ∈ orbitWords s ν ↔ ν.parts.card ≤ s ∧
      w.Perm (partitionRows ν ++ List.replicate (s - ν.parts.card) 0) := by
  rw [mem_orbitWords, ← Multiset.coe_eq_coe, ← Multiset.coe_add, partitionRows_multiset,
    Multiset.coe_replicate]
  constructor
  · rintro ⟨hl, _, hp⟩
    have he := Multiset.filter_add_not (· = 0) (w : Multiset ℕ)
    rw [Multiset.filter_eq', hp] at he
    have hc := congrArg Multiset.card he
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.coe_card, hl] at hc
    refine ⟨by omega, ?_⟩
    rw [add_comm, show s - ν.parts.card = Multiset.count 0 (w : Multiset ℕ) by omega]
    exact he.symm
  · rintro ⟨hle, he⟩
    have hc := congrArg Multiset.card he
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.coe_card] at hc
    have hs := congrArg Multiset.sum he
    rw [Multiset.sum_coe, Multiset.sum_add, ν.parts_sum] at hs
    have hp : ν.parts.filter (· ≠ 0) = ν.parts :=
      Multiset.filter_eq_self.mpr fun _ h => (ν.parts_pos h).ne'
    refine ⟨by omega, by simpa using hs, ?_⟩
    rw [he, Multiset.filter_add, hp]
    simp
    exact fun _ h => Multiset.eq_of_mem_replicate h

theorem orbitWords_eq_nil {n s : ℕ} {ν : Nat.Partition n} (hl : s < ν.parts.card) :
    orbitWords s ν = [] := by
  by_contra hn
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hn
  exact hl.not_ge (mem_orbitWords_perm.mp hw).1

theorem initialColumns_zip {D : YoungDiagram} {w : List ℕ} (hl : w.length = D.rowLen 0) :
    initialColumns D (wordRow w) = w.zip D.transpose.rowLens := by
  apply List.ext_getElem
  · rw [initialColumns, List.length_map, List.length_range, List.length_zip,
      YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose, hl, min_self]
  · intro i h₁ h₂
    have hi : i < w.length := by
      rw [List.length_zip] at h₂
      exact (lt_min_iff.mp h₂).1
    simp only [initialColumns, List.getElem_map, List.getElem_range, wordRow,
      List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_zip, YoungDiagram.get_rowLens,
      YoungDiagram.rowLen_transpose]

theorem balanced_orbit {n : ℕ} {μ ν : Nat.Partition n} {w : List ℕ}
    (hw : w ∈ orbitWords ((YoungDiagram.ofPartition μ).rowLen 0) ν) :
    Balanced (initialColumns (YoungDiagram.ofPartition μ) (wordRow w)) := by
  obtain ⟨hl, hs, _⟩ := mem_orbitWords.mp hw
  have hn : w.length = (YoungDiagram.ofPartition μ).transpose.rowLens.length := by
    rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose, hl]
  rw [initialColumns_zip hl, Balanced, topWeight, bottomWeight, List.map_fst_zip hn.le,
    List.map_snd_zip hn.ge, hs, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_transpose,
    YoungDiagram.card_ofPartition]

end LeanSF.HKOYEPositivity

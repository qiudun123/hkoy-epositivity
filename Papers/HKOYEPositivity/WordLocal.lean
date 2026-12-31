module

public import Papers.HKOYEPositivity.WordDual
public import Papers.HKOYEPositivity.OrbitWords

/-! # Transposing the Hecke action on a bounded set of upper rows

No basis or invertibility assumption enters the identity. The
exchange relations are needed only on words of total at most m.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open MvPolynomial

/-- Swap adjacent letters at i and i+1, leaving a shorter word unchanged. -/
def swapAt (i : ℕ) (w : List ℕ) : List ℕ :=
  match w.drop i with
  | a :: b :: R => w.take i ++ b :: a :: R
  | _ => w

theorem swapAt_apply (L R : List ℕ) (a b : ℕ) :
    swapAt L.length (L ++ a :: b :: R) = L ++ b :: a :: R := by
  rw [swapAt, List.drop_left, List.take_left]

theorem swapAt_short {i : ℕ} {w : List ℕ} (h : ¬ i+1 < w.length) : swapAt i w = w := by
  rw [swapAt]
  split
  · rename_i a b R he
    have hl := congrArg List.length he
    rw [List.length_drop, List.length_cons, List.length_cons] at hl
    omega
  · rfl

theorem swapAt_perm (i : ℕ) (w : List ℕ) : (swapAt i w).Perm w := by
  by_cases h : i+1 < w.length
  · obtain ⟨L,a,b,R,hl,rfl⟩ := split_adjacent h
    rw [← hl, swapAt_apply]
    exact (List.Perm.swap a b R).append_left L
  · rw [swapAt_short h]

theorem swapAt_twice (i : ℕ) (w : List ℕ) : swapAt i (swapAt i w) = w := by
  by_cases h : i+1 < w.length
  · obtain ⟨L,a,b,R,hl,rfl⟩ := split_adjacent h
    rw [← hl, swapAt_apply, swapAt_apply]
  · rw [swapAt_short h, swapAt_short h]

theorem swapAt_mem {m s : ℕ} {w : List ℕ} (i : ℕ) (hw : w ∈ (wordBox m s).toFinset) :
    swapAt i w ∈ (wordBox m s).toFinset := by
  rw [List.mem_toFinset, mem_wordBox, (swapAt_perm i w).length_eq, (swapAt_perm i w).sum_eq]
  exact mem_wordBox.mp (List.mem_toFinset.mp hw)

theorem sum_swapAt {M : Type*} [AddCommMonoid M] (m s i : ℕ) (f : List ℕ → M) :
    ∑ w ∈ (wordBox m s).toFinset, f w = ∑ w ∈ (wordBox m s).toFinset, f (swapAt i w) :=
  Finset.sum_bij' (fun w _ => swapAt i w) (fun w _ => swapAt i w)
    (fun _ h => swapAt_mem i h) (fun _ h => swapAt_mem i h)
    (fun w _ => swapAt_twice i w) (fun w _ => swapAt_twice i w)
    (fun w _ => by rw [swapAt_twice])

variable {K : Type*} [Field K] {q : K} {m s i : ℕ} {F : List ℕ → Space K}

/-- The two independent upper-row exchange relations, with a total bound. -/
structure RowExchange (q : K) (m : ℕ) (F : List ℕ → Space K) : Prop where
  descending : ∀ (L R : List ℕ) (a b : ℕ), (L ++ a :: b :: R).sum ≤ m → b < a →
    T q L.length (realize (F (L ++ a :: b :: R))) = realize (F (L ++ b :: a :: R))
  equal : ∀ (L R : List ℕ) (a : ℕ), (L ++ a :: a :: R).sum ≤ m →
    T q L.length (realize (F (L ++ a :: a :: R))) = q • realize (F (L ++ a :: a :: R))

theorem RowExchange.ascending (h : RowExchange q m F) (L R : List ℕ) (a b : ℕ)
    (hm : (L ++ a :: b :: R).sum ≤ m) (hab : a < b) :
    T q L.length (realize (F (L ++ a :: b :: R))) =
      (q-1) • realize (F (L ++ a :: b :: R)) + q • realize (F (L ++ b :: a :: R)) := by
  have hm' : (L ++ b :: a :: R).sum ≤ m := by simpa [add_left_comm b a] using hm
  rw [← h.descending L R b a hm' hab, quadratic]

/-- Diagonal and off-diagonal weights in a column of the two-site matrix. -/
def diagonal (q : K) (i : ℕ) (w : List ℕ) : K :=
  match w.drop i with
  | a :: b :: _ => if a < b then q-1 else 0
  | _ => 0

def crossing (q : K) (i : ℕ) (w : List ℕ) : K :=
  match w.drop i with
  | a :: b :: _ => if b < a then 1 else q
  | _ => 0

theorem RowExchange.act (h : RowExchange q m F) {w : List ℕ}
    (hm : w.sum ≤ m) (hi : i+1 < w.length) :
    T q i (realize (F w)) = diagonal q i w • realize (F w) +
      crossing q i w • realize (F (swapAt i w)) := by
  obtain ⟨L,a,b,R,hl,rfl⟩ := split_adjacent hi
  rw [← hl, diagonal, crossing, List.drop_left, swapAt_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [h.ascending _ _ _ _ hm hab, hab, hab.not_gt]
  · simp [h.equal _ _ _ hm]
  · simp [h.descending _ _ _ _ hm hba, hba, hba.not_gt]

/-- Coefficients of the adjoint action on a row weight. -/
def adjointRow (q : K) (i : ℕ) (c : List ℕ → K) (w : List ℕ) : K :=
  diagonal q i w * c w + crossing q i (swapAt i w) * c (swapAt i w)

theorem adjointRow_apply (q : K) (L R : List ℕ) (u v : ℕ) (c : List ℕ → K) :
    adjointRow q L.length c (L ++ u :: v :: R) =
      if u < v then c (L ++ v :: u :: R) + (q-1) * c (L ++ u :: v :: R)
      else q * c (L ++ v :: u :: R) := by
  rw [adjointRow, diagonal, crossing, swapAt_apply, List.drop_left, List.drop_left]
  by_cases h : u < v <;> simp [h, add_comm]

/-- A weighted sum over every upper row of the given total bound. -/
noncomputable def weightedRows (m s : ℕ) (c : List ℕ → K) (F : List ℕ → Space K) :
    MvPolynomial ℕ K :=
  ∑ w ∈ (wordBox m s).toFinset, c w • realize (F w)

/-- Transpose the two-site action by reindexing its off-diagonal part. -/
theorem RowExchange.transpose (h : RowExchange q m F) (hi : i+1 < s) (c : List ℕ → K) :
    T q i (weightedRows m s c F) = weightedRows m s (adjointRow q i c) F := by
  rw [weightedRows, map_sum]
  have he : (∑ w ∈ (wordBox m s).toFinset, T q i (c w • realize (F w))) =
      ∑ w ∈ (wordBox m s).toFinset, ((diagonal q i w * c w) • realize (F w) +
        (crossing q i w * c w) • realize (F (swapAt i w))) := by
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨hl,hm⟩ := mem_wordBox.mp (List.mem_toFinset.mp hw)
    rw [map_smul, h.act hm (hi.trans_eq hl.symm), smul_add, smul_smul, smul_smul,
      mul_comm (c w), mul_comm (c w)]
  rw [he, Finset.sum_add_distrib, sum_swapAt m s i
    (fun w => (crossing q i w * c w) • realize (F (swapAt i w))), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by rw [swapAt_twice, ← add_smul, adjointRow]


end LeanSF.HKOYEPositivity.ASEP

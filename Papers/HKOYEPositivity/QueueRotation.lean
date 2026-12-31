module

public import Papers.HKOYEPositivity.QueueHomogeneous
import Mathlib.Tactic.Ring

/-! # Rotation of the entire queue polynomial -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP

variable {K : Type*} [Field K] {q t : K}

theorem cycle_stack (t : K) (a : ℕ) (L : List ℕ) {f : Space K}
    (hf : ∀ w ∈ f.support, w.length = L.length + 1) :
    cycle t (installRow (a :: L) f) =
      t^(occupied a) • installRow (L ++ [a]) (cycle t f) := by
  apply on_support f ((cycle t).comp (installRow (a :: L)))
    (t^(occupied a) • ((installRow (L ++ [a])).comp (cycle t)))
  intro w hw
  have hl := hf w hw
  cases w with
  | nil => simp at hl
  | cons x w =>
    have he : L.length = w.length := (Nat.succ.inj hl).symm
    have hs : stack (L ++ [a]) (w ++ [x]) = stack L w ++ [occupied a + x] :=
      List.zipWith_append he
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, installRow_Z, cycle_Z,
      map_smul, smul_smul, hs]
    change cycle t (Z ((occupied a + x) :: stack L w)) = _
    rw [cycle_Z, pow_add]

theorem rotate_box {m s : ℕ} {w : List ℕ} (hw : w ∈ (wordBox m s).toFinset) (n : ℕ) :
    w.rotate n ∈ (wordBox m s).toFinset := by
  rw [List.mem_toFinset, mem_wordBox] at hw ⊢
  rwa [List.length_rotate, (List.rotate_perm w n).sum_eq]

theorem queue_cycle_step (h : Admissible q t) {a : ℕ} {L : List ℕ}
    (hb : 0 < (a :: L).sum)
    (ih : ∀ u : ℕ, ∀ V : List ℕ, (u :: V).sum < (a :: L).sum →
      cycle t (queues q t (u :: V)) = t^u • queues q t (V ++ [u])) :
    cycle t (queues q t (a :: L)) = t^a • queues q t (L ++ [a]) := by
  have he : (L ++ [a]).sum = (a :: L).sum := by simp [add_comm]
  have hn : (L ++ [a]).length = (a :: L).length := by simp
  rw [queues_step q t hb, queues_step q t (he.symm ▸ hb), step, step, he, hn,
    map_sum, Finset.smul_sum]
  apply Finset.sum_nbij' (fun w => w.rotate 1) (fun w => w.rotate L.length)
    (fun _ hw => rotate_box hw _) (fun _ hw => rotate_box hw _)
  · intro w hw
    have hl := (mem_wordBox.mp (List.mem_toFinset.mp hw)).1
    rw [List.rotate_rotate, add_comm, ← List.length_cons (a := a), ← hl, List.rotate_length]
  · intro w hw
    have hl := (mem_wordBox.mp (List.mem_toFinset.mp hw)).1
    rw [List.rotate_rotate, ← List.length_cons (a := a), ← hl, List.rotate_length]
  intro w hw
  obtain ⟨hl,hs⟩ := mem_wordBox.mp (List.mem_toFinset.mp hw)
  cases w with
  | nil => simp at hl
  | cons u V =>
    have hs' := ih u V (by omega)
    have hx : L.length = V.length := (Nat.succ.inj hl).symm
    have hl' : ∀ x ∈ (queues q t (u :: V)).support, x.length = L.length + 1 :=
      fun x hx => (queues_homogeneous q t _ x hx).1.trans hl
    rw [List.rotate_cons_succ, List.rotate_zero, List.zip_cons_cons, List.zip_append hx,
      List.zip_cons_cons, List.zip_nil_left, map_smul, cycle_stack t a L hl', hs', map_smul,
      smul_smul, smul_smul, smul_smul]
    have hi := transfer_rotate h (L.zip V) (b := a) (u := u) (m := (a :: L).sum-1)
      (by simp only [List.sum_cons] at *; omega) (by simp only [List.sum_cons] at *; omega)
    have ha : t^a = t^(occupied a) * t^(a-1) := by
      rw [← pow_add, show occupied a + (a-1) = a by unfold occupied; split <;> omega]
    congr 1
    rw [ha]
    linear_combination t^(occupied a) * hi

theorem queues_cycle (h : Admissible q t) (a : ℕ) (L : List ℕ) :
    cycle t (queues q t (a :: L)) = t^a • queues q t (L ++ [a]) := by
  by_cases hb : (a :: L).sum = 0
  · rw [queues_zero _ _ hb, cycle_Z, queues_zero _ _ (by simpa [add_comm] using hb)]
  exact queue_cycle_step h (Nat.pos_of_ne_zero hb) fun u V _ => queues_cycle h u V
termination_by (a :: L).sum

end LeanSF.HKOYEPositivity.MLQ

module

public import Papers.HKOYEPositivity.QueueExchange
import Mathlib.Tactic.Ring

/-! # A complete row of a multiline queue

Columns contain the lower label first, followed by the decremented upper
label. The strict inequality at every occupied lower site accounts for
all forced vertical matches before the free matches of that label.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

abbrev Layer := List (ℕ × ℕ)

/-- At the time a ball is processed, a nonempty column below it either
gives a vertical match or has already been taken by a larger label. -/
def Allowed (m : ℕ) (w : Layer) : Prop := ∀ p ∈ w, p.2 < lower m p.1

def strip (m r : ℕ) (w : Layer) : Strip :=
  w.map fun p => code r (lower m p.1) p.2

theorem strip_append (m r : ℕ) (u v : Layer) :
    strip m r (u ++ v) = strip m r u ++ strip m r v := List.map_append

theorem strip_cons (m r b a : ℕ) (w : Layer) :
    strip m r ((b,a) :: w) = code r (lower m b) a :: strip m r w := rfl

variable {K : Type*} [Field K] {q t : K}

/-- The matching weight of two specified adjacent rows. -/
noncomputable def transfer (q t : K) (m : ℕ) (w : Layer) : K := by
  classical
  exact if Allowed m w then ∏ r ∈ levels m, trace q (t^r) (strip m r w) else 0

noncomputable def environment (q t : K) (m : ℕ) (L R : Layer) : Context K :=
  fun r a b => trace q (t^r) (strip m r L ++ a :: b :: strip m r R)

theorem environment_local (hq : q ≠ 0) (t : K) (m : ℕ) (L R : Layer) :
    Local q (environment q t m L R) where
  blank := by
    intro r a
    unfold environment
    have h := trace_blank q (t^r) (strip m r L ++ [a]) (strip m r R)
    simp only [List.append_assoc, List.singleton_append] at h
    rw [trace_blank, h]
  source := fun _ => trace_xh _ _ _ _
  target := fun _ => trace_hy hq _ _ _
  matchBall := by
    intro r
    unfold environment
    rw [trace_xy hq, trace_blank, trace_blank]

theorem transfer_pair (q t : K) (m : ℕ) (L R : Layer) (b c u v : ℕ) :
    transfer q t m (L ++ (b,u) :: (c,v) :: R) =
      if ∀ p ∈ L ++ R, p.2 < lower m p.1 then entry (environment q t m L R) m b c u v else 0 := by
  classical
  have he : Allowed m (L ++ (b,u) :: (c,v) :: R) ↔
      (∀ p ∈ L ++ R, p.2 < lower m p.1) ∧ (u < lower m b ∧ v < lower m c) := by
    simp only [Allowed, List.forall_mem_append, List.forall_mem_cons]
    tauto
  simp only [transfer, he, entry, pair, strip_append, strip_cons, site, environment]
  split_ifs <;> first | rfl | tauto

theorem transfer_exchange (hq : q ≠ 0) (t : K) (m : ℕ) (L R : Layer)
    {b c u v : ℕ} (hc : c < b) (hb : b ≤ m+1) (hu : u ≤ m) (hv : v ≤ m) :
    transfer q t m (L ++ (c,u) :: (b,v) :: R) =
      (if u < v then transfer q t m (L ++ (b,v) :: (c,u) :: R) +
        (q-1)*transfer q t m (L ++ (b,u) :: (c,v) :: R)
       else q * transfer q t m (L ++ (b,v) :: (c,u) :: R)) +
      (if c = 0 then (1-q)*transfer q t m (L ++ (b,u) :: (c,v) :: R) else 0) := by
  simp only [transfer_pair]
  split
  · exact (environment_local hq t m L R).exchange hq hc hb hu hv
  · simp

theorem transfer_equal (hq : q ≠ 0) (t : K) (m : ℕ) (L R : Layer) (b u v : ℕ) :
    transfer q t m (L ++ (b,u) :: (b,v) :: R) =
      transfer q t m (L ++ (b,v) :: (b,u) :: R) := by
  rw [transfer_pair, transfer_pair]
  split
  · exact (environment_local hq t m L R).pair_equal m _ _ _
  · rfl

end LeanSF.HKOYEPositivity.MLQ

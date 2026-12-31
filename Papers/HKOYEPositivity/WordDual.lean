module

public import Papers.HKOYEPositivity.WordHecke

/-! # Duality of the four coefficient rules

Check identities of linear functionals on the ASEP basis. Evaluation
on a single monomial then yields the required inverse coefficients.
The proof does not require that the words have distinct entries.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open Module

variable {K : Type*} [Field K] {q t : K} {A : WordBasis K}

/-- Split before the site with zero-based index i. -/
theorem split_word {i : ℕ} {w : List ℕ} (hi : i < w.length) :
    ∃ L a R, L.length = i ∧ w = L ++ a :: R := by
  have hd := List.take_append_drop i w
  have hl := List.length_drop (i := i) (l := w)
  cases h : w.drop i with
  | nil =>
    rw [h, List.length_nil] at hl
    omega
  | cons a R =>
    rw [h] at hd
    exact ⟨w.take i, a, R, by rw [List.length_take, min_eq_left hi.le], hd.symm⟩

theorem concat_eq {L R U V : List ℕ} (h : U.length = L.length) :
    U ++ V = L ++ R ↔ U = L ∧ V = R :=
  ⟨fun he => List.append_inj he h, fun ⟨hu,hv⟩ => by rw [hu,hv]⟩

theorem Laws.delete_short (ha : Laws q t A) {i : ℕ} {w : List ℕ}
    (hw : w.length ≤ i) : ASEP.delete i (A w) = 0 := by
  apply on_support (A w) (ASEP.delete i) 0
  exact fun v hv => ASEP.delete_short ((ha.homogeneous w v hv).1.trans_le hw)

theorem Laws.delete_coord (ha : Laws q t A) (L R : List ℕ) :
    (A.coord (L ++ R)).comp (ASEP.delete L.length) = A.coord (L ++ 0 :: R) := by
  apply A.ext
  intro w
  rw [LinearMap.comp_apply]
  by_cases hs : w.length ≤ L.length
  · have hne : w ≠ L ++ 0 :: R := by
      intro h
      simp only [h, List.length_append, List.length_cons] at hs
      omega
    rw [ha.delete_short hs, map_zero, coord_self, ite_eq_right hne]
  obtain ⟨U,a,V,hu,rfl⟩ := split_word (lt_of_not_ge hs)
  rw [← hu, ha.delete]
  cases a with
  | zero => simp only [ite_true, coord_self, concat_eq hu, List.cons.injEq, true_and]
  | succ a => simp [concat_eq hu]

theorem Laws.raise_coord (ha : Laws q t A) (w : List ℕ) :
    (A.coord (w.map Nat.succ)).comp ASEP.raise = A.coord w := by
  apply A.ext
  intro v
  simp only [LinearMap.comp_apply, ha.raise, coord_self,
    (List.map_injective_iff.mpr Nat.succ_injective).eq_iff]

theorem append_single_eq (U L : List ℕ) (a h : ℕ) :
    U ++ [a] = L ++ [h] ↔ a = h ∧ U = L := by
  constructor
  · intro he
    have hl := congrArg List.length he
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
    exact ⟨List.singleton_inj.mp (List.append_inj he hl).2, (List.append_inj he hl).1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem Laws.cycle_coord (ha : Laws q t A) (L : List ℕ) (h : ℕ) :
    (A.coord (L ++ [h])).comp (ASEP.cycle t) = t ^ h • A.coord (h :: L) := by
  apply A.ext
  rintro (_ | ⟨b,U⟩)
  · have hz : ASEP.cycle t (A []) = A [] := by
      rw [ha.empty, ASEP.cycle, linear_Z]
    rw [LinearMap.comp_apply, hz, LinearMap.smul_apply, coord_self, coord_self]
    simp
  · simp only [LinearMap.comp_apply, ha.cycle, map_smul, LinearMap.smul_apply,
      coord_self, append_single_eq, List.cons.injEq]
    split
    · next he => rw [he.1]
    · simp

theorem Laws.exchange_at (ha : Laws q t A) (L R : List ℕ) (a b : ℕ) :
    exchange q L.length (A (L ++ a :: b :: R)) =
      if b < a then A (L ++ b :: a :: R)
      else if a = b then q • A (L ++ a :: b :: R)
      else (q-1) • A (L ++ a :: b :: R) + q • A (L ++ b :: a :: R) := by
  have hl : L.length + 1 < (L ++ a :: b :: R).length := by simp
  have hs (x y : ℕ) : ∀ v ∈ (A (L ++ x :: y :: R)).support,
      v.length = (L ++ a :: b :: R).length :=
    fun v hv => (ha.homogeneous _ _ hv).1.trans (by simp)
  rw [exchange_long q hl (hs a b)]
  split
  · next h => rw [ha.descending L R a b h, recover_realize (hs b a)]
  split
  · next h =>
    subst b
    rw [ha.equal, map_smul, recover_realize (hs a a)]
  · next h =>
    rw [ha.ascending L R a b (by omega), map_add, map_smul, map_smul,
      recover_realize (hs a b), recover_realize (hs b a)]

theorem split_adjacent {i : ℕ} {w : List ℕ} (hi : i + 1 < w.length) :
    ∃ (L : List ℕ) (a b : ℕ) (R : List ℕ), L.length = i ∧ w = L ++ a :: b :: R := by
  obtain ⟨L,a,V,hl,rfl⟩ := split_word (Nat.lt_trans (Nat.lt_succ_self _) hi)
  cases V with
  | nil => simp [hl] at hi
  | cons b R => exact ⟨L,a,b,R,hl,rfl⟩

/-- The transpose of the two-site Hecke matrix.  The equal-height case
is a single diagonal coefficient, even though both indices coincide. -/
theorem Laws.exchange_coord (ha : Laws q t A) (L R : List ℕ) (h B : ℕ) :
    (A.coord (L ++ h :: B :: R)).comp (exchange q L.length) =
      if h < B then A.coord (L ++ B :: h :: R) + (q-1) • A.coord (L ++ h :: B :: R)
      else q • A.coord (L ++ B :: h :: R) := by
  apply A.ext
  intro w
  by_cases hs : w.length ≤ L.length+1
  · have hne (x y : ℕ) : w ≠ L ++ x :: y :: R := by
      intro he
      simp only [he, List.length_append, List.length_cons] at hs
      omega
    have hz : exchange q L.length (A w) = 0 :=
      exchange_short q fun v hv => (ha.homogeneous w v hv).1.trans_le hs
    rw [LinearMap.comp_apply, hz, map_zero]
    split <;> simp [hne]
  obtain ⟨U,a,b,V,hu,rfl⟩ := split_adjacent (lt_of_not_ge hs)
  rw [LinearMap.comp_apply, ← hu, ha.exchange_at]
  split_ifs <;>
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, coord_self,
      concat_eq hu, List.cons.injEq, smul_eq_mul] <;> grind

/-- For a zero top followed by another zero, the inverse coefficients
are unchanged by exchanging their heights. -/
theorem Laws.zero_adjacent (ha : Laws q t A) (hq : q ≠ 0)
    (U V L R : List ℕ) (hl : U.length = L.length) (h B : ℕ) :
    A.coord (L ++ h :: B :: R) (Z (U ++ 0 :: 0 :: V)) =
      A.coord (L ++ B :: h :: R) (Z (U ++ 0 :: 0 :: V)) := by
  have he := DFunLike.congr_fun (ha.exchange_coord L R h B) (Z (U ++ 0 :: 0 :: V))
  rw [LinearMap.comp_apply, ← hl, exchange_zero, map_smul, smul_eq_mul] at he
  split at he
  · rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at he
    linear_combination he
  · rw [LinearMap.smul_apply, smul_eq_mul] at he
    exact mul_left_cancel₀ hq he

/-- The positive top case of the neighbor identity with the original
two contexts still expressed as separate words. -/
theorem Laws.positive_adjacent (ha : Laws q t A)
    (U V L R : List ℕ) (hl : U.length = L.length) (h b B : ℕ) (hb : 0 < b) :
    A.coord (L ++ h :: B :: R) (Z (U ++ 0 :: b :: V)) =
      q ^ (if B ≤ h then 1 else 0 : ℕ) *
        A.coord (L ++ B :: h :: R) (Z (U ++ b :: 0 :: V)) +
      (q-1) * (if h < B then A.coord (L ++ h :: B :: R) (Z (U ++ b :: 0 :: V)) else 0) +
      (q-1) * ((List.range (b-1)).map (fun k =>
        A.coord (L ++ h :: B :: R) (Z (U ++ (k+1) :: (b-(k+1)) :: V)))).sum := by
  have he := DFunLike.congr_fun (ha.exchange_coord L R h B) (Z (U ++ b :: 0 :: V))
  rw [LinearMap.comp_apply, ← hl, exchange_pos _ _ _ _ hb, map_add, map_smul, smul_eq_mul,
    map_list_sum, List.map_map] at he
  by_cases hh : h < B
  · rw [ite_eq_left hh, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at he
    rw [ite_eq_left hh, ite_eq_right (not_le.mpr hh), pow_zero, one_mul]
    simp only [Function.comp_def] at he
    linear_combination he
  · rw [ite_eq_right hh, LinearMap.smul_apply, smul_eq_mul] at he
    rw [ite_eq_right hh, ite_eq_left (not_lt.mp hh), pow_one, mul_zero, add_zero]
    simp only [Function.comp_def] at he
    linear_combination he

theorem Laws.coeff_delete (ha : Laws q t A) (L R : Columns) (b : ℕ) :
    coeff A (L ++ (b,0) :: R) = if b = 0 then coeff A (L ++ R) else 0 := by
  have he := DFunLike.congr_fun (ha.delete_coord (L.map Prod.snd) (R.map Prod.snd))
    (Z ((L.map Prod.fst) ++ b :: R.map Prod.fst))
  rw [LinearMap.comp_apply, show (L.map Prod.snd).length = (L.map Prod.fst).length by simp,
    delete_Z] at he
  simp only [coeff, List.map_append, List.map_cons]
  rw [← he]
  split <;> simp

theorem Laws.coeff_lower (ha : Laws q t A) (W : Columns)
    (hp : ∀ w ∈ W, 0 < w.1 ∧ 0 < w.2) : coeff A W = coeff A (lowerColumns W) := by
  have hx : ((lowerColumns W).map Prod.fst).map Nat.succ = W.map Prod.fst := by
    rw [lowerColumns, List.map_map, List.map_map]
    exact List.map_congr_left fun w hw => Nat.sub_add_cancel (hp w hw).1
  have hy : ((lowerColumns W).map Prod.snd).map Nat.succ = W.map Prod.snd := by
    rw [lowerColumns, List.map_map, List.map_map]
    exact List.map_congr_left fun w hw => Nat.sub_add_cancel (hp w hw).2
  have he := DFunLike.congr_fun (ha.raise_coord ((lowerColumns W).map Prod.snd))
    (Z ((lowerColumns W).map Prod.fst))
  rw [LinearMap.comp_apply, raise_Z, hx, hy] at he
  exact he

theorem Laws.coeff_rotate (ha : Laws q t A) (L : Columns) (a h : ℕ) :
    t ^ a * coeff A (L ++ [(a,h)]) = t ^ h * coeff A ((a,h) :: L) := by
  have he := DFunLike.congr_fun (ha.cycle_coord (L.map Prod.snd) h)
    (Z (a :: L.map Prod.fst))
  rw [LinearMap.comp_apply, cycle_Z, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul] at he
  simpa only [coeff, List.map_append, List.map_cons, List.map_nil] using he

/-- Lemma 3.2 obtained from the polynomial identities in Section 2.4. -/
theorem Laws.rules (ha : Laws q t A) (hq : q ≠ 0) : CoeffRules q t (coeff A) where
  empty := by
    simp only [coeff, List.map_nil, ← ha.empty, coord_self, ite_true]
  erase := fun L R _ => (ha.coeff_delete L R 0).trans (ite_eq_left rfl)
  obstruction := by
    intro W _ x hx hw
    obtain ⟨L,R,rfl⟩ := List.append_of_mem hw
    rw [ha.coeff_delete, ite_eq_right hx.ne']
  lower := fun W _ _ hp => ha.coeff_lower W hp
  rotate := fun L a h _ => ha.coeff_rotate L a h
  swapZero := by
    intro L R h B _
    simp only [coeff, List.map_append, List.map_cons]
    exact ha.zero_adjacent hq _ _ _ _ (by simp) h B
  swapPos := by
    intro L R h b B hb _
    simp only [coeff, List.map_append, List.map_cons]
    exact ha.positive_adjacent _ _ _ _ (by simp) h b B hb

end LeanSF.HKOYEPositivity.ASEP

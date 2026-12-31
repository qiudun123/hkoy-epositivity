module

public import Papers.HKOYEPositivity.PathCount
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.Antidiag.Prod

/-! Eliminate one selected zero by summing over the top entries of all
eligible targets. The extended nonnegative reals let us reindex positive
sums freely. Successful paths require equal row sums. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity.PathCount

open scoped ENNReal

/-- At heights up to h the top is strictly positive. Taller columns
allow top zero as well. -/
def fill (h b k : ℕ) : ℕ × ℕ := (if b ≤ h then k + 1 else k, b)

/-- Sum over top rows with cutoff h and fixed bottom word B. -/
noncomputable def rows (h : ℕ) : List ℕ → (Columns → ℝ≥0∞) → ℝ≥0∞
  | [], F => F []
  | b :: B, F => ∑' k : ℕ, rows h B (fun W => F (fill h b k :: W))

theorem rows_add (h : ℕ) (B : List ℕ) (F G : Columns → ℝ≥0∞) :
    rows h B (fun W => F W + G W) = rows h B F + rows h B G := by
  induction B generalizing F G with
  | nil => rfl
  | cons b B ih => simp only [rows, ih, ENNReal.tsum_add]

theorem rows_mul (h : ℕ) (B : List ℕ) (c : ℝ≥0∞) (F : Columns → ℝ≥0∞) :
    rows h B (fun W => c * F W) = c * rows h B F := by
  induction B generalizing F with
  | nil => rfl
  | cons b B ih => simp only [rows, ih, ENNReal.tsum_mul_left]

theorem rows_tsum (h : ℕ) (B : List ℕ) (F : Columns → ℕ → ℝ≥0∞) :
    rows h B (fun W => ∑' k, F W k) = ∑' k, rows h B (fun W => F W k) := by
  induction B generalizing F with
  | nil => rfl
  | cons b B ih =>
    simp only [rows, ih]
    exact ENNReal.tsum_comm

theorem rows_congr (h : ℕ) (B : List ℕ) {F G : Columns → ℝ≥0∞}
    (he : ∀ W, W.map Prod.snd = B → (∀ w ∈ W, w.2 ≤ h → 0 < w.1) → F W = G W) :
    rows h B F = rows h B G := by
  induction B generalizing F G with
  | nil => exact he [] rfl (by simp)
  | cons b B ih =>
    rw [rows, rows]
    apply tsum_congr
    intro k
    apply ih
    intro W hw hp
    apply he
    · exact congrArg (b :: ·) hw
    · intro w hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp +contextual [fill]
      · exact hp _ hm

theorem diagonal_tsum (G : ℕ → ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑ x ∈ Finset.range n, G x (n - (x + 1))) = ∑' x, ∑' y, G x y := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_sub_add_right,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ G]
  rw [← ENNReal.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
    (fun p : ℕ × ℕ => G p.1 p.2), ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  rw [tsum_fintype, ← Finset.sum_finset_coe]
  rfl

/-- Summing over the old target top and all its letters is exactly the same
as summing over the two new tops. The exchange accounts for the zero
remainder at heights strictly above the cutoff. -/
theorem target_tsum (h b : ℕ) (R : Columns) :
    (∑' k : ℕ, (target total h (fill h b k) R : ℝ≥0∞)) =
      ∑' x : ℕ, ∑' y : ℕ, (total ((x + 1,h) :: fill h b y :: R) : ℝ≥0∞) := by
  rw [← diagonal_tsum]
  apply tsum_congr
  intro k
  rw [target, Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  by_cases hb : b ≤ h
  · simp only [fill, hb, not_lt.mpr hb, ite_true, ite_false, Nat.add_sub_cancel, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show k + 1 - (i + 1) = k - (i + 1) + 1 by omega]
  · simp only [fill, hb, lt_of_not_ge hb, ite_true, ite_false, Function.comp_apply]

/-- The scan in which only columns of the last argument can be selected;
U remains in the array but cannot be selected. -/
def picking (h : ℕ) (U : Columns) : Columns → ℕ
  | [] => 0
  | v :: W => target total h v (W ++ U) + picking h (v :: U) W

theorem picking_eq (h : ℕ) (U W : Columns) :
    picking h U W =
      (W.map (fun v => target total h v ((W ++ U).erase v))).sum := by
  induction W generalizing U with
  | nil => rfl
  | cons w W ih =>
    rw [picking, ih, List.map_cons, List.sum_cons, List.cons_append, List.erase_cons_head]
    congr 2
    apply List.map_congr_left
    intro v _
    exact target_perm total_symmetric _ _ (List.perm_middle.erase _)

theorem scan_zeros (h z : ℕ) (W : Columns) :
    scan total h (W ++ List.replicate z (0,h)) =
      picking h (List.replicate z (0,h)) W := by
  rw [scan, List.map_append, List.sum_append, picking_eq]
  have hz (v : ℕ × ℕ) (hv : v ∈ List.replicate z (0,h)) :
      target total h v ((W ++ List.replicate z (0,h)).erase v) = 0 := by
    have he := (List.mem_replicate.mp hv).2
    subst v
    simp [target]
  rw [List.map_congr_left hz]
  simp

theorem rows_pick_head (h b : ℕ) (B : List ℕ) (U : Columns) :
    (∑' k : ℕ, rows h B (fun W => (target total h (fill h b k) (W ++ U) : ℝ≥0∞))) =
      ∑' x : ℕ, rows h (b :: B) (fun W => (total ((x + 1,h) :: (W ++ U)) : ℝ≥0∞)) := by
  rw [← rows_tsum]
  simp_rw [target_tsum, rows_tsum, rows, List.cons_append]

theorem rows_pick_tail (h b : ℕ) (B : List ℕ) (U : Columns) :
    (∑' k : ℕ, ∑' x : ℕ, rows h B
      (fun W => (total ((x + 1,h) :: (W ++ fill h b k :: U)) : ℝ≥0∞))) =
      ∑' x : ℕ, rows h (b :: B) (fun W => (total ((x + 1,h) :: (W ++ U)) : ℝ≥0∞)) := by
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  rw [rows]
  apply tsum_congr
  intro k
  apply rows_congr
  intro W _ _
  exact congrArg Nat.cast (total_symmetric (List.Perm.cons _ List.perm_middle))

theorem rows_picking (h : ℕ) (B : List ℕ) (U : Columns) :
    rows h B (fun W => (picking h U W : ℝ≥0∞)) =
      (B.length : ℝ≥0∞) *
        ∑' x : ℕ, rows h B (fun W => (total ((x + 1,h) :: (W ++ U)) : ℝ≥0∞)) := by
  induction B generalizing U with
  | nil => simp [rows, picking]
  | cons b B ih =>
    rw [rows]
    simp only [picking, Nat.cast_add, rows_add, ih, ENNReal.tsum_add,
      ENNReal.tsum_mul_left, rows_pick_head, rows_pick_tail, List.length_cons, Nat.cast_one]
    rw [add_mul, one_mul, add_comm]

/-- Fix z places of height h with zero top, and allow the remaining top
entries according to the cutoff. -/
noncomputable def fixed (h : ℕ) (B : List ℕ) (z : ℕ) : ℝ≥0∞ :=
  rows h B (fun W => (total (W ++ List.replicate z (0,h)) : ℝ≥0∞))

theorem fixed_succ (h : ℕ) (B : List ℕ) (z : ℕ)
    (hh : 0 < h) (hb : ∀ b ∈ B, 0 < b) :
    fixed h B (z + 1) = B.length * fixed h (h :: B) z := by
  unfold fixed
  rw [List.replicate_succ]
  refine Eq.trans ?_ (Eq.trans (rows_picking h B (List.replicate z (0,h))) ?_)
  · apply rows_congr
    intro W hw hp
    have hm : moving [] h (W ++ List.replicate z (0,h)) := by
      rw [moving_iff, List.nil_append]
      refine ⟨?_, ?_, by simp⟩
      · intro w hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hh
        rcases List.mem_append.mp hv with hv | hv
        · exact hb _ (hw ▸ List.mem_map_of_mem hv)
        · rw [(List.mem_replicate.mp hv).2]
          exact hh
      · intro w hv hz
        rcases List.mem_cons.mp hv with rfl | hv
        · exact le_rfl
        rcases List.mem_append.mp hv with hv | hv
        · exact le_of_not_gt (fun lt => (hp w hv lt.le).ne' hz)
        · rw [(List.mem_replicate.mp hv).2]
    rw [total_symmetric List.perm_middle, total_front hm, scan_zeros]
  · simp [rows, fill]

/-- Unweighted mass of all top words for a fixed cutoff and bottom word. -/
noncomputable def mass (h : ℕ) (B : List ℕ) : ℝ≥0∞ := rows h B (fun W => total W)

theorem fixed_factor (h : ℕ) (B : List ℕ) (z : ℕ)
    (hh : 0 < h) (hb : ∀ b ∈ B, 0 < b) :
    fixed h B z = ((B.length + z - 1).descFactorial z : ℝ≥0∞) *
      mass h (List.replicate z h ++ B) := by
  induction z generalizing B with
  | zero => simp [fixed, mass]
  | succ z ih =>
    have hp : ∀ b ∈ h :: B, 0 < b := by
      intro b hmem
      rcases List.mem_cons.mp hmem with rfl | he
      · exact hh
      · exact hb _ he
    rw [fixed_succ _ _ _ hh hb, ih _ hp, List.length_cons, List.replicate_succ',
      List.append_assoc, List.singleton_append, Nat.descFactorial_succ, Nat.cast_mul, mul_assoc]
    rw [show B.length + (z + 1) - 1 - z = B.length by omega,
      show B.length + 1 + z - 1 = B.length + (z + 1) - 1 by omega]

/-- Sum over r still unrestricted places of height h, together with z places
already fixed to have zero top. -/
noncomputable def staged (h : ℕ) (B : List ℕ) (z r : ℕ) : ℝ≥0∞ :=
  rows 0 (List.replicate r h) (fun U =>
    rows h B (fun W => total (U ++ W ++ List.replicate z (0,h))))

theorem staged_succ (h : ℕ) (B : List ℕ) (z r : ℕ) (hh : 0 < h) :
    staged h B z (r + 1) = staged h B (z + 1) r + staged h (h :: B) z r := by
  unfold staged
  rw [List.replicate_succ, rows, tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · apply rows_congr
    intro U _ _
    apply rows_congr
    intro W _ _
    simp only [fill, not_le.mpr hh, ite_false, List.cons_append, List.replicate_succ]
    exact congrArg Nat.cast (total_symmetric List.perm_middle.symm)
  · rw [← rows_tsum]
    apply rows_congr
    intro U _ _
    rw [rows]
    apply tsum_congr
    intro k
    apply rows_congr
    intro W _ _
    simp only [fill, not_le.mpr hh, ite_false, le_refl, ite_true, List.cons_append,
      List.append_assoc]
    exact congrArg Nat.cast (total_symmetric List.perm_middle.symm)

/-- Pascal recursion summing the falling factorials for every subset of r
available places at a height. The integer s is the current row length. -/
def choices (s z : ℕ) : ℕ → ℕ
  | 0 => (s - 1).descFactorial z
  | r + 1 => choices s (z + 1) r + choices s z r

theorem staged_factor (h : ℕ) (B : List ℕ) (z r : ℕ)
    (hh : 0 < h) (hb : ∀ b ∈ B, 0 < b) :
    staged h B z r = (choices (B.length + z + r) z r : ℝ≥0∞) *
      mass h (List.replicate (z + r) h ++ B) := by
  induction r generalizing z B with
  | zero =>
    simpa only [staged, List.replicate_zero, rows, List.nil_append, choices, Nat.add_zero, fixed] using
      fixed_factor h B z hh hb
  | succ r ih =>
    have hp : ∀ b ∈ h :: B, 0 < b := by
      intro b hmem
      rcases List.mem_cons.mp hmem with rfl | he
      · exact hh
      · exact hb _ he
    rw [staged_succ _ _ _ _ hh, ih B _ hb, ih (h :: B) _ hp, List.length_cons,
      choices, Nat.cast_add, add_mul]
    have he : List.replicate (z + (r + 1)) h ++ B =
        List.replicate (z + r) h ++ h :: B := by
      rw [← Nat.add_assoc, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [show B.length + (z + 1) + r = B.length + z + (r + 1) by omega,
      show B.length + 1 + z + r = B.length + z + (r + 1) by omega,
      show z + 1 + r = z + (r + 1) by omega, he]

theorem rows_append (h : ℕ) (A B : List ℕ) (F : Columns → ℝ≥0∞) :
    rows h (A ++ B) F = rows h A (fun U => rows h B (fun W => F (U ++ W))) := by
  induction A generalizing F with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, rows, ih]

theorem rows_cutoff (h k : ℕ) (B : List ℕ) (F : Columns → ℝ≥0∞)
    (he : ∀ b ∈ B, b ≤ h ↔ b ≤ k) : rows h B F = rows k B F := by
  induction B generalizing F with
  | nil => rfl
  | cons b B ih =>
    rw [rows, rows]
    apply tsum_congr
    intro x
    have hx : fill h b x = fill k b x := by simp only [fill, he b List.mem_cons_self]
    rw [hx]
    exact ih _ fun c hc => he c (List.mem_cons_of_mem _ hc)

theorem mass_perm (h : ℕ) {A B : List ℕ} (p : A.Perm B) : mass h A = mass h B := by
  have aux (F : Columns → ℝ≥0∞) (hs : ∀ {W V : Columns}, W.Perm V → F W = F V) :
      rows h A F = rows h B F := by
    induction p generalizing F with
    | nil => rfl
    | cons a p ih =>
      rw [rows, rows]
      apply tsum_congr
      intro k
      exact ih _ (fun p => hs (p.cons _))
    | swap a b B =>
      simp only [rows]
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro x
      apply tsum_congr
      intro y
      apply rows_congr
      intro W _ _
      exact hs (List.Perm.swap _ _ _)
    | trans _ _ ih₁ ih₂ => exact (ih₁ F hs).trans (ih₂ F hs)
  exact aux _ (fun p => congrArg Nat.cast (total_symmetric p))

theorem mass_block (h m : ℕ) (B : List ℕ)
    (hb : ∀ b ∈ B, 0 < b) (hn : h + 1 ∉ B) :
    mass h (List.replicate m (h + 1) ++ B) =
      (choices (B.length + m) 0 m : ℝ≥0∞) * mass (h + 1) (List.replicate m (h + 1) ++ B) := by
  have hs := staged_factor (h + 1) B 0 m (Nat.succ_pos _) hb
  simp only [Nat.zero_add, Nat.add_zero, staged, List.replicate_zero, List.append_nil] at hs
  rw [← hs, mass, rows_append]
  rw [rows_cutoff h 0 (List.replicate m (h+1)) _ (by
    intro b he
    rw [(List.mem_replicate.mp he).2]
    omega)]
  apply rows_congr
  intro W _ _
  exact rows_cutoff h (h + 1) B _ fun b he => by
    have hne : b ≠ h + 1 := fun h' => hn (h' ▸ he)
    omega

theorem mass_raise (h : ℕ) (B : List ℕ) (hb : ∀ b ∈ B, 0 < b) :
    mass h B =
      (choices B.length 0 (B.count (h + 1)) : ℝ≥0∞) * mass (h + 1) B := by
  have hp := List.filter_append_perm (fun b : ℕ => decide (b = h + 1)) B
  rw [List.filter_eq] at hp
  have hl := hp.length_eq
  rw [List.length_append, List.length_replicate, add_comm] at hl
  rw [← mass_perm h hp, ← mass_perm (h + 1) hp, ← hl]
  apply mass_block
  · intro b he
    exact hb _ (List.mem_filter.mp he).1
  · simp

/-- Product of the height factors in the current row. -/
def rowFactor (n : ℕ) (B : List ℕ) : ℕ :=
  ((List.range n).map (fun h => choices B.length 0 (B.count (h + 1)))).prod

theorem mass_factors (n : ℕ) (B : List ℕ) (hb : ∀ b ∈ B, 0 < b) :
    mass 0 B = (rowFactor n B : ℝ≥0∞) * mass n B := by
  induction n with
  | zero => simp [rowFactor]
  | succ n ih =>
    rw [ih, mass_raise n B hb, rowFactor, rowFactor, List.prod_range_succ, Nat.cast_mul, mul_assoc]

/-- The remaining column heights after removing one row. -/
def trim : List ℕ → List ℕ
  | [] => []
  | b :: B => if 1 < b then (b - 1) :: trim B else trim B

theorem rows_zero (h : ℕ) (B : List ℕ) : rows h B (fun _ => 0) = 0 := by
  induction B with
  | nil => rfl
  | cons b B ih => simp only [rows, ih, tsum_zero]

theorem lower_mass_aux (n : ℕ) (B : List ℕ) (U : Columns) (hb : ∀ b ∈ B, 0 < b ∧ b ≤ n) :
    rows n B (fun W => total (U ++ lowerColumns W)) =
      rows 0 (trim B) (fun W => total (U ++ W)) := by
  induction B generalizing U with
  | nil => rfl
  | cons b B ih =>
    obtain ⟨hp, hle⟩ := hb b List.mem_cons_self
    have hb' : ∀ b ∈ B, 0 < b ∧ b ≤ n := fun a ha => hb a (List.mem_cons_of_mem _ ha)
    rw [trim, rows]
    have he (k : ℕ) (W : Columns) :
        U ++ lowerColumns (fill n b k :: W) =
          (U ++ [(k,b-1)]) ++ lowerColumns W := by
      simp [lowerColumns, fill, hle]
    simp_rw [he, ih _ hb']
    by_cases h : 1 < b
    · rw [ite_eq_left h, rows]
      apply tsum_congr
      intro k
      have h' : ¬ b - 1 ≤ 0 := by omega
      simp [fill, h']
    · have hb1 : b = 1 := by omega
      subst b
      rw [ite_eq_right h, tsum_eq_zero_add' ENNReal.summable]
      have hz (k : ℕ) :
          rows 0 (trim B) (fun W => (total (U ++ [(k+1,1-1)] ++ W) : ℝ≥0∞)) = 0 := by
        refine Eq.trans ?_ (rows_zero 0 (trim B))
        apply rows_congr
        intro W _ _
        rw [total_bottom_zero (Nat.succ_pos k) (by simp)]
        exact Nat.cast_zero
      simp_rw [hz]
      rw [tsum_zero, add_zero]
      apply rows_congr
      intro W _ _
      rw [List.append_assoc, List.singleton_append, total_symmetric List.perm_middle, total_zero]

theorem mass_lower (n : ℕ) (B : List ℕ) (hb : ∀ b ∈ B, 0 < b ∧ b ≤ n) :
    mass n B = mass 0 (trim B) := by
  unfold mass
  refine Eq.trans ?_ (lower_mass_aux n B [] hb)
  apply rows_congr
  intro W hw hp
  have hl : ∀ w ∈ W, 0 < w.1 ∧ 0 < w.2 := by
    intro w he
    have h := hb w.2 (hw ▸ List.mem_map_of_mem he)
    exact ⟨hp _ he h.2, h.1⟩
  exact congrArg Nat.cast (total_lower hl)

/-- Compute the number of paths for all top words directly from the bottom
heights. The natural number n bounds the largest height. -/
def compressed : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | n + 1, B => rowFactor (n + 1) B * compressed n (trim B)

theorem trim_bounds (n : ℕ) (B : List ℕ) (hb : ∀ b ∈ B, 0 < b ∧ b ≤ n + 1) :
    ∀ b ∈ trim B, 0 < b ∧ b ≤ n := by
  induction B with
  | nil => simp [trim]
  | cons b B ih =>
    have hh := hb b List.mem_cons_self
    have ht := ih fun a ha => hb a (List.mem_cons_of_mem _ ha)
    rw [trim]
    split
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · omega
      · exact ht _ h
    · exact ht

/-- The product formula for the unweighted path count, at arbitrary size. -/
theorem mass_compressed (n : ℕ) (B : List ℕ) (hb : ∀ b ∈ B, 0 < b ∧ b ≤ n) :
    mass 0 B = (compressed n B : ℝ≥0∞) := by
  induction n generalizing B with
  | zero =>
    have he : B = [] := by
      by_contra hn
      obtain ⟨b, h⟩ := List.exists_mem_of_ne_nil _ hn
      exact (hb _ h).1.not_ge (hb _ h).2
    simp [he, mass, rows, total_nil, compressed]
  | succ n ih =>
    rw [mass_factors (n + 1) B (fun b h => (hb b h).1), mass_lower _ _ hb,
      ih _ (trim_bounds n B hb), compressed, Nat.cast_mul]

end LeanSF.HKOYEPositivity.PathCount

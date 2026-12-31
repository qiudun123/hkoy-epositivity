module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Logic.Relation

/-! Cells used by the cyclic recurrence.  Columns are pairs (top, bottom).
An exit at height h has one-based column index s - d.  The actual diagram
coordinates use zero-based indices.  The proofs apply to every finite prefix,
including prefixes whose continuation cannot give a successful path. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

/-- The ordered columns of a two-row array. -/
abbrev Columns := List (ℕ × ℕ)

/-- The conjugate of the diagram, with the given top row. -/
def initialColumns (D : YoungDiagram) (γ : ℕ → ℕ) : Columns :=
  (List.range (D.rowLen 0)).map fun j => (γ j, D.colLen j)

/-- Heights left after removing the first m rows, in decreasing order. -/
def residualHeights (D : YoungDiagram) (m : ℕ) : List ℕ :=
  (List.range (D.rowLen m)).map fun j => D.colLen j - m

/-- Columns whose heights exceed k. -/
def taller (W : Columns) (k : ℕ) : ℕ :=
  W.countP fun w => k < w.2

/-- Each level of the bottom row still has the prescribed width.
Zero heights are allowed during simplification. -/
def Profile (D : YoungDiagram) (m : ℕ) (W : Columns) : Prop :=
  ∀ k, taller W k = D.rowLen (m + k)

/-- Positivity of the bottom row only. -/
def Live (W : Columns) : Prop := ∀ w ∈ W, 0 < w.2

theorem countBefore (s k : ℕ) :
    (List.range s).countP (fun j => j < k) = min s k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem residualHeights_taller (D : YoungDiagram) (m k : ℕ) :
    (residualHeights D m).countP (fun a => k < a) = D.rowLen (m + k) := by
  rw [residualHeights, List.countP_map]
  have hc := countBefore (D.rowLen m) (D.rowLen (m + k))
  rw [min_eq_right (D.rowLen_anti _ _ (Nat.le_add_right m k))] at hc
  refine Eq.trans (List.countP_congr ?_) hc
  intro j _
  simp only [Function.comp_apply, decide_eq_true_eq, ← YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_colLen]
  omega

theorem initialColumns_profile (D : YoungDiagram) (γ : ℕ → ℕ) :
    Profile D 0 (initialColumns D γ) := by
  intro k
  simpa only [initialColumns, taller, residualHeights, List.countP_map, Nat.sub_zero,
    Function.comp_def] using residualHeights_taller D 0 k

theorem Profile.length {D : YoungDiagram} {m : ℕ} {W : Columns}
    (p : Profile D m W) (hl : Live W) : W.length = D.rowLen m := by
  have h : taller W 0 = W.length := List.countP_eq_length.mpr fun w hw =>
    decide_eq_true (hl w hw)
  simpa only [h, Nat.add_zero] using p 0

theorem count_succ_taller (l : List ℕ) (k : ℕ) :
    l.count (k + 1) + l.countP (fun a => k + 1 < a) = l.countP (fun a => k < a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons, List.countP_cons, List.countP_cons]
    simp only [beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> omega

theorem count_zero_taller (l : List ℕ) :
    l.count 0 + l.countP (fun a => 0 < a) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons, List.countP_cons, List.length_cons]
    simp only [beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> omega

/-- Lemma 4.2(a), in permutation form. -/
theorem Profile.bottom_perm {D : YoungDiagram} {m : ℕ} {W : Columns}
    (p : Profile D m W) (hl : Live W) :
    (W.map Prod.snd).Perm (residualHeights D m) := by
  have h (k : ℕ) :
      (W.map Prod.snd).countP (fun a => k < a) =
        (residualHeights D m).countP (fun a => k < a) := by
    rw [residualHeights_taller, List.countP_map]
    exact p k
  apply List.perm_iff_count.mpr
  intro a
  cases a with
  | zero =>
    apply Nat.add_right_cancel (m := (residualHeights D m).countP (fun a => 0 < a))
    rw [count_zero_taller, ← h, count_zero_taller, List.length_map, p.length hl]
    simp [residualHeights]
  | succ k =>
    apply Nat.add_right_cancel (m := (residualHeights D m).countP (fun a => k + 1 < a))
    rw [count_succ_taller, ← h, count_succ_taller, h]

theorem residualHeights_decreasing (D : YoungDiagram) (m : ℕ) :
    (residualHeights D m).Pairwise (· ≥ ·) := by
  exact List.pairwise_le_range.map _ fun a b hab =>
    Nat.sub_le_sub_right (D.colLen_anti a b hab) m

/-- Decrease both entries of every column by one. -/
def lowerColumns (W : Columns) : Columns :=
  W.map fun w => (w.1 - 1, w.2 - 1)

/-- One elementary simplification. The first coordinate counts subtractions. -/
def Simplifies (a b : ℕ × Columns) : Prop :=
  (a.1 = b.1 ∧ ∃ L R : Columns, a.2 = L ++ (0, 0) :: R ∧ b.2 = L ++ R) ∨
  (b.1 = a.1 + 1 ∧ a.2 ≠ [] ∧ (∀ w ∈ a.2, 0 < w.1 ∧ 0 < w.2) ∧
    b.2 = lowerColumns a.2)

/-- Zero or more elementary simplifications. -/
def Reduces (m : ℕ) (W : Columns) (n : ℕ) (V : Columns) : Prop :=
  Relation.ReflTransGen Simplifies (m, W) (n, V)

theorem Simplifies.profile {a b : ℕ × Columns} {D : YoungDiagram}
    (e : Simplifies a b) (p : Profile D a.1 a.2) : Profile D b.1 b.2 := by
  intro k
  rcases e with ⟨hm, L, R, ha, hb⟩ | ⟨hm, _, _, hb⟩
  · rw [← hm, ← p, hb, ha]
    simp [taller]
  · rw [hm, hb, show a.1 + 1 + k = a.1 + (k + 1) by omega, ← p]
    rw [taller, lowerColumns, List.countP_map, taller]
    apply List.countP_congr
    intro w _
    simp only [Function.comp_apply, decide_eq_true_eq]
    omega

theorem Reduces.profile {m n : ℕ} {W V : Columns} {D : YoungDiagram}
    (r : Reduces m W n V) (p : Profile D m W) : Profile D n V := by
  have aux {a b : ℕ × Columns} (s : Relation.ReflTransGen Simplifies a b)
      (pa : Profile D a.1 a.2) : Profile D b.1 b.2 := by
    induction s with
    | refl => exact pa
    | tail _ e ih => exact e.profile ih
  exact aux r p

theorem Reduces.mono {m n : ℕ} {W V : Columns} (r : Reduces m W n V) : m ≤ n := by
  have aux {a b : ℕ × Columns} (s : Relation.ReflTransGen Simplifies a b) : a.1 ≤ b.1 := by
    induction s with
    | refl => exact le_rfl
    | tail _ e ih =>
      rcases e with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
  exact aux r

/-- A live array cannot be simplified without advancing the row. -/
theorem Reduces.eq_of_live {m n : ℕ} {W V : Columns} (r : Reduces m W n V)
    (hl : Live W) (he : m = n) : V = W := by
  rcases Relation.ReflTransGen.cases_head r with h | ⟨⟨k, U⟩, e, t⟩
  · exact (congrArg Prod.snd h).symm
  · rcases e with ⟨_, L, R, h, _⟩ | ⟨hk, _⟩
    · have hz : (0, 0) ∈ W := by
        change W = L ++ (0, 0) :: R at h
        simp [h]
      exact absurd (hl _ hz) (Nat.lt_irrefl 0)
    · have hk' := Reduces.mono (show Reduces k U n V from t)
      change k = m + 1 at hk
      omega

/-- A step records the three unchanged blocks, in their original linear order.
If wrap is false, the moving column lies between A and B, and the target
between B and C. If wrap is true their roles are reversed. The exchange
letter is encoded by x equal to the top of the target. -/
structure Exit where
  row : ℕ
  h : ℕ
  wrap : Bool
  A : Columns
  B : Columns
  C : Columns
  target : ℕ × ℕ
  x : ℕ

namespace Exit

/-- The reduced array before the step. -/
def src (e : Exit) : Columns :=
  if e.wrap then e.A ++ e.target :: (e.B ++ (0, e.h) :: e.C)
  else e.A ++ (0, e.h) :: (e.B ++ e.target :: e.C)

/-- The array immediately after the step, before any simplification. -/
def dest (e : Exit) : Columns :=
  if e.wrap then e.A ++ (e.x, e.h) :: (e.target.1 - e.x, e.target.2) :: (e.B ++ e.C)
  else (e.A ++ e.B) ++ (e.x, e.h) :: (e.target.1 - e.x, e.target.2) :: e.C

/-- Columns to the left of the chosen zero in the original linear order. -/
def left (e : Exit) : Columns :=
  if e.wrap then e.A ++ e.target :: e.B else e.A

/-- Columns strictly between the moving column and the target in cyclic order. -/
def skipped (e : Exit) : Columns :=
  if e.wrap then e.C ++ e.A else e.B

/-- One-based index j of the selected target. -/
def index (e : Exit) : ℕ := e.skipped.length + 1

/-- One-based position i of the moving column. -/
def position (e : Exit) : ℕ := e.left.length + 1

/-- Admissibility of a split or exchange, including the leftmost tie rule. -/
def Valid (e : Exit) : Prop :=
  Live e.src ∧
  (∀ w ∈ e.src, w.1 = 0 → e.h ≤ w.2) ∧
  (∀ w ∈ e.left, w.1 = 0 → e.h < w.2) ∧
  0 < e.x ∧ e.x ≤ e.target.1 ∧ (e.x = e.target.1 → e.h < e.target.2)

/-- Number r of zero columns of minimal height. -/
def multiplicity (e : Exit) : ℕ := e.src.count (0, e.h)

/-- Number D of columns of height at most h. -/
def low (e : Exit) : ℕ := e.src.countP fun w => w.2 ≤ e.h

/-- The arm statistic d = D - r. -/
def arm (e : Exit) : ℕ := e.low - e.multiplicity

/-- Number β of skipped positive-top columns of height at most h. -/
def beta (e : Exit) : ℕ := e.skipped.countP fun w => 0 < w.1 ∧ w.2 ≤ e.h

/-- Wrap exponent ε in the weight. -/
def epsilon (e : Exit) : ℕ := if e.wrap then 1 else 0

/-- The cell (m + 1, s - d) translated to zero-based indices. -/
def cell (e : Exit) : ℕ × ℕ := (e.row, e.src.length - e.arm - 1)

theorem moving_mem (e : Exit) : (0, e.h) ∈ e.src := by
  unfold src
  split <;> simp

theorem height_pos {e : Exit} (he : e.Valid) : 0 < e.h := he.1 _ e.moving_mem

theorem src_length (e : Exit) :
    e.src.length = e.A.length + e.B.length + e.C.length + 2 := by
  unfold src
  split <;> simp <;> omega

theorem index_bounds (e : Exit) : 1 ≤ e.index ∧ e.index < e.src.length := by
  rw [src_length, index, skipped]
  split <;> simp <;> omega

theorem wrap_iff (e : Exit) : e.wrap = true ↔ e.src.length - e.position < e.index := by
  rw [src_length, index, skipped, position, left]
  cases h : e.wrap <;> simp <;> omega

theorem epsilon_cases (e : Exit) : e.epsilon = 0 ∨ e.epsilon = 1 := by
  unfold epsilon
  split <;> simp

theorem preserves_bottom (e : Exit) :
    (e.dest.map Prod.snd).Perm (e.src.map Prod.snd) := by
  apply List.perm_iff_count.mpr
  intro a
  unfold src dest
  split <;> simp only [List.map_append, List.map_cons, List.count_append, List.count_cons] <;> omega

theorem preserves_taller (e : Exit) (k : ℕ) : taller e.dest k = taller e.src k := by
  simpa only [List.countP_map, Function.comp_def, taller] using
    e.preserves_bottom.countP_eq (fun a => k < a)

theorem dest_live {e : Exit} (he : e.Valid) : Live e.dest := by
  intro w hw
  obtain ⟨v, hv, hvw⟩ := List.mem_map.mp (e.preserves_bottom.mem_iff.mp
    (List.mem_map.mpr ⟨w, hw, rfl⟩))
  exact hvw ▸ he.1 _ hv

theorem dest_profile {D : YoungDiagram} {e : Exit} (p : Profile D e.row e.src) :
    Profile D e.row e.dest := by
  intro k
  rw [preserves_taller, p]

end Exit

theorem taller_add_low (W : Columns) (h : ℕ) :
    taller W h + W.countP (fun w => w.2 ≤ h) = W.length := by
  simpa only [taller, decide_eq_true_eq, not_lt] using
    (List.length_eq_countP_add_countP (l := W) (fun w => h < w.2)).symm

theorem zeroCount_le_taller {W : Columns} {h : ℕ} (hp : 0 < h) :
    taller W h + W.count (0, h) ≤ taller W (h - 1) := by
  induction W with
  | nil => simp [taller]
  | cons w W ih =>
    rw [taller, taller, List.countP_cons, List.countP_cons, List.count_cons]
    simp only [beq_iff_eq, decide_eq_true_eq]
    unfold taller at ih
    by_cases hw : w = (0, h)
    · subst w
      simp [show h - 1 < h by omega]
      omega
    · rw [ite_eq_right hw]
      split_ifs <;> omega

theorem low_count_split {W : Columns} {h : ℕ} (hm : ∀ w ∈ W, w.1 = 0 → h ≤ w.2) :
    W.countP (fun w => w.2 ≤ h) =
      W.count (0, h) + W.countP (fun w => 0 < w.1 ∧ w.2 ≤ h) := by
  induction W with
  | nil => simp
  | cons w W ih =>
    have hw := hm w List.mem_cons_self
    have ht := ih fun z hz => hm z (List.mem_cons_of_mem _ hz)
    rw [List.countP_cons, List.count_cons, List.countP_cons, ht]
    simp only [beq_iff_eq, decide_eq_true_eq, Prod.ext_iff]
    split_ifs <;> omega

namespace Exit

theorem arm_count {e : Exit} (he : e.Valid) :
    e.arm = e.src.countP (fun w => 0 < w.1 ∧ w.2 ≤ e.h) := by
  rw [arm, low, low_count_split he.2.1, multiplicity, Nat.add_sub_cancel_left]

theorem beta_le_arm {e : Exit} (he : e.Valid) : e.beta ≤ e.arm := by
  rw [arm_count he, beta, skipped, src]
  split <;> simp only [List.countP_append, List.countP_cons] <;> omega

theorem column_eq {e : Exit} (he : e.Valid) :
    e.src.length - e.arm = taller e.src e.h + e.multiplicity := by
  have ht := taller_add_low e.src e.h
  have hs := low_count_split he.2.1
  rw [arm, low, multiplicity]
  omega

theorem multiplicity_pos (e : Exit) : 0 < e.multiplicity :=
  List.count_pos_iff.mpr e.moving_mem

theorem column_bounds {e : Exit} (he : e.Valid) :
    taller e.src e.h < e.src.length - e.arm ∧
    e.src.length - e.arm ≤ taller e.src (e.h - 1) := by
  rw [column_eq he]
  exact ⟨Nat.lt_add_of_pos_right e.multiplicity_pos, zeroCount_le_taller (height_pos he)⟩

/-- The selected column is among those of residual height exactly h. -/
theorem colLen_cell {e : Exit} {D : YoungDiagram}
    (he : e.Valid) (p : Profile D e.row e.src) :
    D.colLen e.cell.2 = e.row + e.h := by
  obtain ⟨hl, hu⟩ := column_bounds he
  rw [p] at hl hu
  have hp := height_pos he
  have h₁ : (e.row + (e.h - 1), e.cell.2) ∈ D := by
    rw [YoungDiagram.mem_iff_lt_rowLen, cell]
    simp only
    omega
  have h₂ : (e.row + e.h, e.cell.2) ∉ D := by
    rw [YoungDiagram.mem_iff_lt_rowLen, cell]
    simp only
    omega
  rw [YoungDiagram.mem_iff_lt_colLen] at h₁ h₂
  omega

/-- Lemma 4.2(b), with the leg including the cell itself. -/
theorem cell_spec {e : Exit} {D : YoungDiagram} (he : e.Valid) (p : Profile D e.row e.src) :
    e.cell ∈ D ∧ D.colLen e.cell.2 - e.cell.1 = e.h ∧
      D.rowLen e.cell.1 - e.cell.2 - 1 = e.arm := by
  have hc := colLen_cell he p
  have hp := height_pos he
  have hl := p.length he.1
  have hr := (column_bounds he).1
  have hf : e.cell.1 = e.row := rfl
  refine ⟨?_, ?_, ?_⟩
  · change (e.cell.1, e.cell.2) ∈ D
    rw [YoungDiagram.mem_iff_lt_colLen]
    omega
  · omega
  · rw [hf, ← hl, cell]
    simp only
    omega

theorem other_zero {e : Exit} (he : e.Valid) {H : ℕ} (hz : (0, H) ∈ e.dest) :
    (0, H) ∈ e.src ∨ e.h < H := by
  obtain ⟨_, _, _, hx, hb, hh⟩ := he
  have hp : (0, H) ≠ (e.x, e.h) := fun h => by
    have := congrArg Prod.fst h
    simp only at this
    omega
  by_cases hi : (0, H) = (e.target.1 - e.x, e.target.2)
  · simp only [Prod.mk.injEq] at hi
    right
    rw [hi.2]
    exact hh (by omega)
  · left
    unfold dest at hz
    unfold src
    split at hz <;> rename_i h <;> simp [h, hi, hp] at hz ⊢ <;> tauto

theorem dest_multiplicity {e : Exit} (he : e.Valid) :
    e.dest.count (0, e.h) + 1 = e.multiplicity := by
  obtain ⟨_, _, _, hx, hb, hh⟩ := he
  have h₁ : e.target ≠ (0, e.h) := by
    intro ht
    rw [ht] at hb
    simp only at hb
    omega
  have h₂ : (e.x, e.h) ≠ (0, e.h) := by simp [hx.ne']
  have h₃ : (e.target.1 - e.x, e.target.2) ≠ (0, e.h) := by
    simp only [ne_eq, Prod.mk.injEq]
    rintro ⟨h, h'⟩
    have := hh (by omega)
    omega
  rw [multiplicity, dest, src]
  split <;> simp only [List.count_append, List.count_cons, beq_iff_eq, ite_eq_right h₁,
    ite_eq_right h₂, ite_eq_right h₃, ite_true] <;> omega

/-- Without an intervening subtraction the selected column moves strictly left. -/
theorem column_decreases {e f : Exit} (he : e.Valid) (hf : f.Valid) (hd : f.src = e.dest) :
    f.cell.2 < e.cell.2 := by
  have h₁ : e.h ≤ f.h := by
    rcases other_zero he (hd ▸ f.moving_mem : (0, f.h) ∈ e.dest) with h | h
    · exact he.2.1 _ h rfl
    · exact h.le
  have ht : taller f.src e.h = taller e.src e.h := by rw [hd, preserves_taller]
  have he' := column_bounds he
  have hf' := column_bounds hf
  have : f.src.length - f.arm < e.src.length - e.arm := by
    rcases h₁.eq_or_lt with h | h
    · rw [column_eq hf, column_eq he, ← h, ht]
      have hh : f.multiplicity + 1 = e.multiplicity := by
        rw [multiplicity, hd, ← h]
        exact dest_multiplicity he
      omega
    · have hu : taller f.src (f.h - 1) ≤ taller f.src e.h := by
        apply List.countP_mono_left
        intro w _ hw
        simp only [decide_eq_true_eq] at hw ⊢
        omega
      omega
  simp only [cell]
  omega

end Exit

/-- Reachable sequence of steps, starting with m rows already removed.
The flag requests a successful reduction to the empty array at the end.
With the flag false, arbitrary finite prefixes are allowed. -/
def Trace (finish : Bool) (m : ℕ) (W : Columns) : List Exit → Prop
  | [] => finish = true → ∃ n, Reduces m W n []
  | e :: es => Reduces m W e.row e.src ∧ e.Valid ∧ Trace finish e.row e.dest es

/-- A path starting at an array. -/
def Path (W : Columns) (es : List Exit) : Prop := Trace true 0 W es

/-- Any two successive selected cells are ordered by increasing row and,
on a common row, by decreasing column. -/
def CellBefore (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 < a.2)

theorem CellBefore.trans {a b c : ℕ × ℕ} (hab : CellBefore a b) (hbc : CellBefore b c) :
    CellBefore a c := by
  unfold CellBefore at *
  omega

theorem CellBefore.ne {a b : ℕ × ℕ} (h : CellBefore a b) : a ≠ b := by
  rintro rfl
  unfold CellBefore at h
  omega

theorem Exit.before {e f : Exit} (he : e.Valid) (hf : f.Valid)
    (r : Reduces e.row e.dest f.row f.src) : CellBefore e.cell f.cell := by
  rcases r.mono.eq_or_lt with h | h
  · exact Or.inr ⟨h, Exit.column_decreases he hf (r.eq_of_live (Exit.dest_live he) h)⟩
  · exact Or.inl h

namespace Trace

theorem to_prefix {m : ℕ} {W : Columns} {es : List Exit} {b : Bool}
    (p : Trace b m W es) : Trace false m W es := by
  induction es generalizing W m with
  | nil => simp [Trace]
  | cons e es ih =>
    rw [Trace] at p ⊢
    exact ⟨p.1, p.2.1, ih p.2.2⟩

theorem valid_profile {m : ℕ} {W : Columns} {es : List Exit} {b : Bool}
    {D : YoungDiagram} (p : Trace b m W es) (s : Profile D m W) :
    ∀ e ∈ es, e.Valid ∧ Profile D e.row e.src := by
  induction es generalizing W m with
  | nil => simp
  | cons f es ih =>
    rw [Trace] at p
    have h := p.1.profile s
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · exact ⟨p.2.1, h⟩
    · exact ih p.2.2 (Exit.dest_profile h) e ht

theorem ordered {m : ℕ} {W : Columns} {es : List Exit} {b : Bool}
    (p : Trace b m W es) : (es.map Exit.cell).Pairwise CellBefore := by
  induction es generalizing W m with
  | nil => simp
  | cons e es ih =>
    rw [Trace] at p
    have ht := ih p.2.2
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ht⟩
    cases es with
    | nil => simp
    | cons f fs =>
      have t := p.2.2
      rw [Trace] at t
      have h := Exit.before p.2.1 t.2.1 t.1
      rw [List.map_cons, List.pairwise_cons] at ht
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hx
      · exact h
      · exact h.trans (ht.1 a hx)

/-- Distinctness does not require the terminal success condition or the
initial diagram interpretation. -/
theorem nodup {m : ℕ} {W : Columns} {es : List Exit} {b : Bool}
    (p : Trace b m W es) : (es.map Exit.cell).Nodup :=
  p.ordered.imp fun h => h.ne

theorem subset_cells {m : ℕ} {W : Columns} {es : List Exit} {b : Bool} {D : YoungDiagram}
    (p : Trace b m W es) (s : Profile D m W) : (es.map Exit.cell).toFinset ⊆ D.cells := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨hv, hp⟩ := p.valid_profile s e he
  exact (Exit.cell_spec hv hp).1

theorem length_le {m : ℕ} {W : Columns} {es : List Exit} {b : Bool} {D : YoungDiagram}
    (p : Trace b m W es) (s : Profile D m W) : es.length ≤ D.card := by
  have hc := Finset.card_le_card (p.subset_cells s)
  rw [List.toFinset_card_of_nodup p.nodup, List.length_map] at hc
  exact hc

end Trace

/-- Lemma 4.2 including the height, arm, bottom-row, distinctness and length
statements. We only use that the initial bottom row is the conjugate, so the
top row can be arbitrary and no equal-weight proof is needed. -/
theorem path_cells {n : ℕ} (μ : Nat.Partition n) (γ : ℕ → ℕ) {es : List Exit} {b : Bool}
    (p : Trace b 0 (initialColumns (YoungDiagram.ofPartition μ) γ) es) :
    let D := YoungDiagram.ofPartition μ
    (∀ e ∈ es, e.src.length = D.rowLen e.row ∧
      (e.src.map Prod.snd).Perm (residualHeights D e.row) ∧
      (residualHeights D e.row).Pairwise (· ≥ ·) ∧
      e.cell ∈ D ∧ D.colLen e.cell.2 - e.cell.1 = e.h ∧
      D.rowLen e.cell.1 - e.cell.2 - 1 = e.arm ∧
      e.beta ≤ e.arm ∧ (e.epsilon = 0 ∨ e.epsilon = 1)) ∧
    (es.map Exit.cell).Nodup ∧ es.length ≤ n := by
  have h := initialColumns_profile (YoungDiagram.ofPartition μ) γ
  refine ⟨?_, p.nodup, ?_⟩
  · intro e he
    obtain ⟨hv, hp⟩ := p.valid_profile h e he
    obtain ⟨hm, hl, ha⟩ := Exit.cell_spec hv hp
    exact ⟨hp.length hv.1, hp.bottom_perm hv.1, residualHeights_decreasing _ _,
      hm, hl, ha, Exit.beta_le_arm hv, e.epsilon_cases⟩
  · simpa only [YoungDiagram.card_ofPartition] using p.length_le h

/-- Remove all columns with both entries zero, keeping the linear order. -/
def stripZeros (W : Columns) : Columns := W.filter (fun w => w ≠ (0, 0))

/-- Whether operation (ii) applies. -/
def canLower (W : Columns) : Bool :=
  !W.isEmpty && W.all (fun w => 0 < w.1 ∧ 0 < w.2)

/-- A normal array is one to which neither operation applies. -/
def Normal (W : Columns) : Prop := (0, 0) ∉ W ∧ canLower W = false

/-- Reduced in the sense of Section 3.2. -/
def Reduced (W : Columns) : Prop := Live W ∧ ∃ h, (0, h) ∈ W

/-- The bottom-row sum. -/
def bottomWeight (W : Columns) : ℕ := (W.map Prod.snd).sum

theorem canLower_iff (W : Columns) :
    canLower W = true ↔ W ≠ [] ∧ ∀ w ∈ W, 0 < w.1 ∧ 0 < w.2 := by
  simp [canLower]

theorem stripZeros_no_zero (W : Columns) : (0, 0) ∉ stripZeros W := by
  simp [stripZeros]

theorem stripZeros_eq_self {W : Columns} (h : (0, 0) ∉ W) : stripZeros W = W := by
  apply List.filter_eq_self.mpr
  intro w hw
  exact decide_eq_true fun he => h (he ▸ hw)

theorem canLower_strip {W : Columns} (h : canLower W) : stripZeros W = W := by
  apply stripZeros_eq_self
  intro hz
  exact (Nat.lt_irrefl 0) (((canLower_iff _).mp h).2 _ hz).1

theorem stripZeros_delete (L R : Columns) :
    stripZeros (L ++ (0, 0) :: R) = stripZeros (L ++ R) := by
  simp [stripZeros]

theorem stripZeros_reduces (m : ℕ) (W : Columns) : Reduces m W m (stripZeros W) := by
  by_cases h : (0, 0) ∈ W
  · obtain ⟨L, R, hw⟩ := List.append_of_mem h
    rw [hw, stripZeros_delete]
    apply Relation.ReflTransGen.head _ (stripZeros_reduces m (L ++ R))
    exact Or.inl ⟨rfl, L, R, rfl, rfl⟩
  · rw [stripZeros_eq_self h]
    exact Relation.ReflTransGen.refl
termination_by W.length
decreasing_by rw [hw]; simp

theorem stripZeros_weight (W : Columns) : bottomWeight (stripZeros W) = bottomWeight W := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    by_cases h : w = (0, 0)
    · subst w
      simpa [bottomWeight, stripZeros] using ih
    · simp only [bottomWeight, stripZeros] at ih ⊢
      rw [List.filter_cons_of_pos (by exact decide_eq_true h)]
      simp only [List.map_cons, List.sum_cons, ih]

theorem lowerColumns_weight {W : Columns} (hl : Live W) :
    bottomWeight (lowerColumns W) + W.length = bottomWeight W := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    have h := hl w List.mem_cons_self
    have ht := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    simp only [bottomWeight, lowerColumns, List.length_cons, List.map_cons, List.sum_cons] at ht ⊢
    omega

theorem lowerColumns_weight_lt {W : Columns} (h : canLower W) :
    bottomWeight (lowerColumns W) < bottomWeight W := by
  obtain ⟨hne, hp⟩ := (canLower_iff _).mp h
  have ht := lowerColumns_weight (W := W) fun w hw => (hp w hw).2
  have hl := List.length_pos_iff.mpr hne
  omega

/-- The result of complete simplification, together with the cumulative
number of row subtractions. -/
def normalForm (m : ℕ) (W : Columns) : ℕ × Columns :=
  if h : canLower (stripZeros W) then normalForm (m + 1) (lowerColumns (stripZeros W))
  else (m, stripZeros W)
termination_by bottomWeight W
decreasing_by
  exact lt_of_lt_of_eq (lowerColumns_weight_lt h) (stripZeros_weight W)

theorem normalForm_of_normal {W : Columns} (m : ℕ) (h : Normal W) :
    normalForm m W = (m, W) := by
  rw [normalForm, stripZeros_eq_self h.1]
  simp [h.2]

theorem normalForm_strip (m : ℕ) (W : Columns) :
    normalForm m (stripZeros W) = normalForm m W := by
  rw [normalForm.eq_def m (stripZeros W), normalForm.eq_def m W, stripZeros_eq_self (stripZeros_no_zero W)]

theorem normalForm_lower {W : Columns} (m : ℕ) (h : canLower W) :
    normalForm m W = normalForm (m + 1) (lowerColumns W) := by
  rw [normalForm, canLower_strip h]
  simp [h]

theorem normalForm_spec (m : ℕ) (W : Columns) :
    Reduces m W (normalForm m W).1 (normalForm m W).2 ∧ Normal (normalForm m W).2 := by
  rw [normalForm]
  by_cases h : canLower (stripZeros W)
  · simp only [h]
    obtain ⟨hne, hp⟩ := (canLower_iff _).mp h
    obtain ⟨hr, hn⟩ := normalForm_spec (m + 1) (lowerColumns (stripZeros W))
    refine ⟨?_, hn⟩
    apply Relation.ReflTransGen.trans (stripZeros_reduces m W)
    apply Relation.ReflTransGen.head _ hr
    exact Or.inr ⟨rfl, hne, hp, rfl⟩
  · simp only [h]
    exact ⟨stripZeros_reduces m W, stripZeros_no_zero W, Bool.eq_false_iff.mpr h⟩
termination_by bottomWeight W
decreasing_by
  exact lt_of_lt_of_eq (lowerColumns_weight_lt h) (stripZeros_weight W)

theorem Simplifies.normalForm_eq {a b : ℕ × Columns} (e : Simplifies a b) :
    normalForm a.1 a.2 = normalForm b.1 b.2 := by
  rcases e with ⟨hm, L, R, ha, hb⟩ | ⟨hm, hn, hp, hb⟩
  · rw [← normalForm_strip a.1 a.2, ← normalForm_strip b.1 b.2, hm, ha, hb,
      stripZeros_delete]
  · rw [hm, hb]
    exact normalForm_lower _ ((canLower_iff _).mpr ⟨hn, hp⟩)

theorem Reduces.normalForm_eq {m n : ℕ} {W V : Columns} (r : Reduces m W n V) :
    normalForm m W = normalForm n V := by
  have aux {a b : ℕ × Columns} (s : Relation.ReflTransGen Simplifies a b) :
      normalForm a.1 a.2 = normalForm b.1 b.2 := by
    induction s with
    | refl => rfl
    | tail _ e ih => exact ih.trans e.normalForm_eq
  exact aux r

theorem Reduces.normal_eq {m n : ℕ} {W V : Columns} (r : Reduces m W n V) (hv : Normal V) :
    normalForm m W = (n, V) :=
  r.normalForm_eq.trans (normalForm_of_normal _ hv)

theorem normal_nil : Normal [] := by
  simp [Normal, canLower]

theorem Reduced.normal {W : Columns} (h : Reduced W) : Normal W := by
  obtain ⟨hl, k, hk⟩ := h
  refine ⟨fun hz => absurd (hl _ hz) (Nat.lt_irrefl _), Bool.eq_false_iff.mpr ?_⟩
  intro hc
  exact absurd (((canLower_iff _).mp hc).2 _ hk).1 (Nat.lt_irrefl _)

theorem Exit.reduced {e : Exit} (h : e.Valid) : Reduced e.src :=
  ⟨h.1, e.h, e.moving_mem⟩

theorem Normal.cases {W : Columns} (h : Normal W) :
    W = [] ∨ (∃ x, 0 < x ∧ (x, 0) ∈ W) ∨ Reduced W := by
  by_cases hn : W = []
  · exact Or.inl hn
  right
  by_cases hb : ∃ x, 0 < x ∧ (x, 0) ∈ W
  · exact Or.inl hb
  right
  have hl : Live W := by
    rintro ⟨x, y⟩ hw
    change 0 < y
    by_contra! he
    have hy : y = 0 := by omega
    subst y
    by_cases hx : x = 0
    · exact h.1 (hx ▸ hw)
    · exact hb ⟨x, Nat.pos_of_ne_zero hx, hw⟩
  refine ⟨hl, ?_⟩
  by_contra hz
  have hc : canLower W := by
    refine (canLower_iff _).mpr ⟨hn, ?_⟩
    rintro ⟨x, y⟩ hw
    refine ⟨?_, hl _ hw⟩
    exact Nat.pos_of_ne_zero fun hx => hz ⟨y, hx ▸ hw⟩
  rw [h.2] at hc
  contradiction

/-- Each elementary simplification strictly decreases length plus bottom weight.
This includes a deletion from an array of weight zero. -/
theorem Simplifies.decreases {a b : ℕ × Columns} (e : Simplifies a b) :
    b.2.length + bottomWeight b.2 < a.2.length + bottomWeight a.2 := by
  rcases e with ⟨_, L, R, ha, hb⟩ | ⟨_, hn, hp, hb⟩
  · rw [ha, hb]
    simp [bottomWeight]
  · rw [hb]
    have hl : (lowerColumns a.2).length = a.2.length := List.length_map _
    rw [hl]
    exact Nat.add_lt_add_left (lowerColumns_weight_lt ((canLower_iff _).mpr ⟨hn, hp⟩)) _

theorem Reduces.add {m n : ℕ} {W V : Columns} (c : ℕ) (r : Reduces m W n V) :
    Reduces (c + m) W (c + n) V := by
  refine Relation.ReflTransGen.lift (fun a : ℕ × Columns => (c + a.1, a.2)) ?_ _ _ r
  intro a b h
  rcases h with ⟨hm, hr⟩ | ⟨hm, hr⟩
  · exact Or.inl ⟨congrArg (c + ·) hm, hr⟩
  · exact Or.inr ⟨by change c + b.1 = c + a.1 + 1; omega, hr⟩

theorem normalForm_add (m : ℕ) (W : Columns) :
    normalForm m W = (m + (normalForm 0 W).1, (normalForm 0 W).2) := by
  obtain ⟨r, hn⟩ := normalForm_spec 0 W
  simpa only [Nat.add_zero] using (r.add m).normal_eq hn

/-- The number m(W) of subtractions performed in the reduction. -/
def subtractions (W : Columns) : ℕ := (normalForm 0 W).1

/-- The terminal array after simplification. -/
def reduction (W : Columns) : Columns := (normalForm 0 W).2

theorem Trace.cons_iff {b : Bool} {m : ℕ} {W : Columns} {e : Exit} {es : List Exit} :
    Trace b m W (e :: es) ↔
      e.row = m + subtractions W ∧ e.src = reduction W ∧ e.Valid ∧ Trace b e.row e.dest es := by
  rw [Trace]
  constructor
  · rintro ⟨r, hv, ht⟩
    have h := (r.normal_eq (Exit.reduced hv).normal).symm.trans (normalForm_add m W)
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h, hv, ht⟩
  · rintro ⟨hr, hs, hv, ht⟩
    refine ⟨?_, hv, ht⟩
    rw [hr, hs]
    have r := (normalForm_spec m W).1
    rw [normalForm_add] at r
    exact r

theorem Trace.nil_iff {m : ℕ} {W : Columns} :
    Trace true m W [] ↔ reduction W = [] := by
  rw [Trace]
  constructor
  · intro h
    obtain ⟨n, r⟩ := h rfl
    exact congrArg Prod.snd ((normalForm_add m W).symm.trans (r.normal_eq normal_nil))
  · intro h _
    refine ⟨m + subtractions W, ?_⟩
    have r := (normalForm_spec m W).1
    rw [normalForm_add] at r
    rw [← h]
    exact r

/-- Equality of the two words, column by column. -/
def Diagonal (W : Columns) : Prop := ∀ w ∈ W, w.1 = w.2

theorem Simplifies.diagonal_iff {a b : ℕ × Columns} (e : Simplifies a b) :
    Diagonal a.2 ↔ Diagonal b.2 := by
  rcases e with ⟨_, L, R, ha, hb⟩ | ⟨_, _, hp, hb⟩
  · simp [Diagonal, ha, hb]
    grind
  · rw [hb]
    constructor
    · intro h w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      simp only [h v hv]
    · intro h w hw
      have he := h _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
      have hpos := hp w hw
      change w.1 - 1 = w.2 - 1 at he
      omega

theorem Reduces.diagonal_iff {m n : ℕ} {W V : Columns} (r : Reduces m W n V) :
    Diagonal W ↔ Diagonal V := by
  have aux {a b : ℕ × Columns} (s : Relation.ReflTransGen Simplifies a b) :
      Diagonal a.2 ↔ Diagonal b.2 := by
    induction s with
    | refl => rfl
    | tail _ e ih => exact ih.trans e.diagonal_iff
  exact aux r

theorem Normal.diagonal_iff_nil {W : Columns} (h : Normal W) : Diagonal W ↔ W = [] := by
  constructor
  · intro hd
    rcases h.cases with he | ⟨x, hx, hw⟩ | ⟨hl, k, hk⟩
    · exact he
    · exact absurd (hd _ hw) hx.ne'
    · exact absurd (hd _ hk) (hl _ hk).ne
  · rintro rfl
    simp [Diagonal]

theorem reduction_eq_nil_iff (W : Columns) : reduction W = [] ↔ Diagonal W := by
  obtain ⟨r, hn⟩ := normalForm_spec 0 W
  exact (r.diagonal_iff.trans hn.diagonal_iff_nil).symm

theorem initialColumns_diagonal_iff (D : YoungDiagram) (γ : ℕ → ℕ) :
    Diagonal (initialColumns D γ) ↔ ∀ j < D.rowLen 0, γ j = D.colLen j := by
  simp [Diagonal, initialColumns]

/-- The empty path criterion in Remark 4.5, with no ambient weight assumption. -/
theorem empty_path_iff {n : ℕ} (μ : Nat.Partition n) (γ : ℕ → ℕ) :
    Path (initialColumns (YoungDiagram.ofPartition μ) γ) [] ↔
      ∀ j < (YoungDiagram.ofPartition μ).rowLen 0, γ j = (YoungDiagram.ofPartition μ).colLen j := by
  rw [Path, Trace.nil_iff, reduction_eq_nil_iff, initialColumns_diagonal_iff]

end LeanSF.HKOYEPositivity

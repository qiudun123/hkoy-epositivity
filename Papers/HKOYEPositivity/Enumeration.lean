module

public import Papers.HKOYEPositivity.Cells
public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Field.Basic

/-! Effective enumeration of cyclic exits and paths. All positions retain
their left and right contexts, even when some columns are equal. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

/-- A column of an ordered array, together with its two contexts. -/
abbrev Slot := Columns × (ℕ × ℕ) × Columns

/-- Enumerate every position exactly once, in linear order. -/
def slots : Columns → List Slot
  | [] => []
  | w :: W => ([], w, W) :: (slots W).map (fun p => (w :: p.1, p.2))

theorem mem_slots {W L R : Columns} {v : ℕ × ℕ} :
    (L, v, R) ∈ slots W ↔ W = L ++ v :: R := by
  induction W generalizing L with
  | nil => simp [slots]
  | cons w W ih =>
    cases L with
    | nil => simp [slots, eq_comm]
    | cons l L =>
      simp [slots, ih]
      grind

theorem slots_nodup (W : Columns) : (slots W).Nodup := by
  induction W with
  | nil => simp [slots]
  | cons w W ih =>
    rw [slots, List.nodup_cons]
    refine ⟨by simp, ih.map ?_⟩
    rintro ⟨A, B⟩ ⟨C, D⟩ h
    simpa using h

/-- Boolean test for the leftmost zero column of minimum height, performed
before the scan of target columns. -/
def moving (L : Columns) (h : ℕ) (R : Columns) : Bool :=
  let W := L ++ (0, h) :: R
  W.all (fun w => 0 < w.2) &&
  W.all (fun w => w.1 = 0 → h ≤ w.2) &&
  L.all (fun w => w.1 = 0 → h < w.2)

theorem moving_iff (L : Columns) (h : ℕ) (R : Columns) :
    moving L h R = true ↔
      Live (L ++ (0, h) :: R) ∧
      (∀ w ∈ L ++ (0, h) :: R, w.1 = 0 → h ≤ w.2) ∧
      (∀ w ∈ L, w.1 = 0 → h < w.2) := by
  simp only [moving, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Live, and_assoc]

/-- All possible splits in increasing order, followed by the exchange when
the target is high enough. A target with top zero contributes no entries. -/
def letters (m h : ℕ) (wrap : Bool) (A B C : Columns) (v : ℕ × ℕ) : List Exit :=
  (List.range (if h < v.2 then v.1 else v.1 - 1)).map
    (fun k => ⟨m, h, wrap, A, B, C, v, k + 1⟩)

theorem letters_nodup (m h : ℕ) (wrap : Bool) (A B C : Columns) (v : ℕ × ℕ) :
    (letters m h wrap A B C v).Nodup := by
  apply List.nodup_range.map
  intro k l he
  exact Nat.succ.inj (congrArg Exit.x he)

theorem mem_letters {m h : ℕ} {wrap : Bool} {A B C : Columns} {v : ℕ × ℕ} {e : Exit} :
    e ∈ letters m h wrap A B C v ↔
      e.row = m ∧ e.h = h ∧ e.wrap = wrap ∧ e.A = A ∧ e.B = B ∧ e.C = C ∧
      e.target = v ∧ 0 < e.x ∧ e.x ≤ v.1 ∧ (e.x = v.1 → h < v.2) := by
  rw [letters, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.succ_pos _, ?_⟩
    simp only
    split at hk <;> omega
  · cases e with
    | mk m' h' w' A' B' C' v' x =>
      simp only
      rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx, hb, he⟩
      refine ⟨x - 1, List.mem_range.mpr ?_, ?_⟩
      · split <;> omega
      · rw [Nat.sub_add_cancel hx]

/-- The original suffix lying to the right of the moving column. -/
def Exit.right (e : Exit) : Columns :=
  if e.wrap then e.C else e.B ++ e.target :: e.C

theorem Exit.src_eq (e : Exit) : e.src = e.left ++ (0, e.h) :: e.right := by
  unfold src left right
  split <;> simp

theorem Exit.valid_iff (e : Exit) :
    e.Valid ↔ moving e.left e.h e.right = true ∧
      (0 < e.x ∧ e.x ≤ e.target.1 ∧ (e.x = e.target.1 → e.h < e.target.2)) := by
  rw [moving_iff, ← e.src_eq, Valid, and_assoc, and_assoc]

/-- Move to the right up to a target without crossing the boundary. -/
def rightLetters (m h : ℕ) (L : Columns) (p : Slot) : List Exit :=
  letters m h false L p.1 p.2.2 p.2.1

/-- Move across the boundary to a target to the left. -/
def leftLetters (m h : ℕ) (R : Columns) (p : Slot) : List Exit :=
  letters m h true p.1 p.2.2 R p.2.1

/-- Exits anchored at the indicated position. -/
def fromSlot (m : ℕ) (p : Slot) : List Exit :=
  let L := p.1
  let h := p.2.1.2
  let R := p.2.2
  if p.2.1.1 = 0 ∧ moving L h R = true then
    (slots R).flatMap (rightLetters m h L) ++ (slots L).flatMap (leftLetters m h R)
  else []

/-- Scan every possible anchor, emitting exits only at the moving column. -/
def allExits (m : ℕ) (W : Columns) : List Exit :=
  (slots W).flatMap (fromSlot m)

theorem mem_fromSlot {m : ℕ} {p : Slot} {e : Exit} :
    e ∈ fromSlot m p ↔ e.row = m ∧ e.Valid ∧ (e.left, (0, e.h), e.right) = p := by
  obtain ⟨L, ⟨t, h⟩, R⟩ := p
  rw [e.valid_iff]
  constructor
  · simp only [fromSlot]
    split
    next hm =>
      rintro he
      obtain ⟨rfl, hm⟩ := hm
      rcases List.mem_append.mp he with hr | hl
      · obtain ⟨⟨B, v, C⟩, hp, hx⟩ := List.mem_flatMap.mp hr
        obtain ⟨hrow, hh, hw, ha, hb, hc, hv, hx⟩ := mem_letters.mp hx
        have hL : e.left = L := by simp [Exit.left, hw, ha]
        have hR : e.right = R := by
          rw [mem_slots.mp hp]
          simp [Exit.right, hw, hb, hc, hv]
        rw [hh, hv, hL, hR]
        exact ⟨hrow, ⟨hm, hx⟩, rfl⟩
      · obtain ⟨⟨A, v, B⟩, hp, hx⟩ := List.mem_flatMap.mp hl
        obtain ⟨hrow, hh, hw, ha, hb, hc, hv, hx⟩ := mem_letters.mp hx
        have hL : e.left = L := by
          rw [mem_slots.mp hp]
          simp [Exit.left, hw, ha, hb, hv]
        have hR : e.right = R := by simp [Exit.right, hw, hc]
        rw [hh, hv, hL, hR]
        exact ⟨hrow, ⟨hm, hx⟩, rfl⟩
    next => simp
  · rintro ⟨rfl, ⟨hm, hx⟩, hp⟩
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hp
    simp only [fromSlot, hm, true_and, ite_true, List.mem_append, List.mem_flatMap]
    cases hw : e.wrap
    · left
      refine ⟨(e.B, e.target, e.C), mem_slots.mpr ?_, mem_letters.mpr ?_⟩
      · simp [Exit.right, hw]
      · exact ⟨rfl, rfl, hw, by simp [Exit.left, hw], rfl, rfl, rfl, hx⟩
    · right
      refine ⟨(e.A, e.target, e.B), mem_slots.mpr ?_, mem_letters.mpr ?_⟩
      · simp [Exit.left, hw]
      · exact ⟨rfl, rfl, hw, rfl, rfl, by simp [Exit.right, hw], rfl, hx⟩

theorem mem_allExits {m : ℕ} {W : Columns} {e : Exit} :
    e ∈ allExits m W ↔ e.row = m ∧ e.src = W ∧ e.Valid := by
  rw [allExits, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨hr, hv, rfl⟩ := mem_fromSlot.mp he
    exact ⟨hr, e.src_eq.trans (mem_slots.mp hp).symm, hv⟩
  · rintro ⟨rfl, rfl, hv⟩
    exact ⟨(e.left, (0, e.h), e.right), mem_slots.mpr e.src_eq,
      mem_fromSlot.mpr ⟨rfl, hv, rfl⟩⟩

theorem fromSlot_nodup (m : ℕ) (p : Slot) : (fromSlot m p).Nodup := by
  simp only [fromSlot]
  split
  next =>
    apply List.Nodup.append
    · apply List.nodup_flatMap.mpr
      refine ⟨fun _ _ => letters_nodup .., (slots_nodup _).imp ?_⟩
      intro a b hab e ha hb
      obtain ⟨_, _, _, _, ha₁, ha₂, ha₃, _⟩ := mem_letters.mp ha
      obtain ⟨_, _, _, _, hb₁, hb₂, hb₃, _⟩ := mem_letters.mp hb
      exact hab (Prod.ext (ha₁.symm.trans hb₁)
        (Prod.ext (ha₃.symm.trans hb₃) (ha₂.symm.trans hb₂)))
    · apply List.nodup_flatMap.mpr
      refine ⟨fun _ _ => letters_nodup .., (slots_nodup _).imp ?_⟩
      intro a b hab e ha hb
      obtain ⟨_, _, _, ha₁, ha₂, _, ha₃, _⟩ := mem_letters.mp ha
      obtain ⟨_, _, _, hb₁, hb₂, _, hb₃, _⟩ := mem_letters.mp hb
      exact hab (Prod.ext (ha₁.symm.trans hb₁)
        (Prod.ext (ha₃.symm.trans hb₃) (ha₂.symm.trans hb₂)))
    · intro e he hf
      obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp he
      obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp hf
      have hc := (mem_letters.mp ha).2.2.1.symm.trans (mem_letters.mp hb).2.2.1
      contradiction
  next => simp

theorem allExits_nodup (m : ℕ) (W : Columns) : (allExits m W).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun p _ => fromSlot_nodup m p, (slots_nodup _).imp ?_⟩
  intro a b hab e ha hb
  exact hab ((mem_fromSlot.mp ha).2.2.symm.trans (mem_fromSlot.mp hb).2.2)

/-- The j,x label in the manuscript. The letter E is none. -/
def Exit.label (e : Exit) : ℕ × Option ℕ :=
  (e.index, if e.x = e.target.1 then none else some e.x)

theorem Exit.left_eq_takeWhile {e : Exit} (hv : e.Valid) :
    e.left = e.src.takeWhile (fun w => w ≠ (0, e.h)) := by
  rw [e.src_eq, List.takeWhile_append_of_pos]
  · simp
  · intro w hw
    apply decide_eq_true
    rintro rfl
    exact Nat.lt_irrefl _ (hv.2.2.1 _ hw rfl)

/-- The minimum and leftmost requirements determine a unique moving column,
including its two contexts. -/
theorem Exit.same_mover {e f : Exit} (he : e.Valid) (hf : f.Valid) (hs : e.src = f.src) :
    e.h = f.h ∧ e.left = f.left ∧ e.right = f.right := by
  have hh : e.h = f.h := le_antisymm
    (he.2.1 _ (hs.symm ▸ f.moving_mem : (0, f.h) ∈ e.src) rfl)
    (hf.2.1 _ (hs ▸ e.moving_mem : (0, e.h) ∈ f.src) rfl)
  have hl : e.left = f.left := by
    rw [left_eq_takeWhile he, left_eq_takeWhile hf, hs, hh]
  rw [e.src_eq, f.src_eq, hl, hh] at hs
  exact ⟨hh, hl, (List.cons.inj (List.append_cancel_left hs)).2⟩

theorem Exit.eq_of_label {e f : Exit} (he : e.Valid) (hf : f.Valid)
    (hr : e.row = f.row) (hs : e.src = f.src) (hlabel : e.label = f.label) : e = f := by
  obtain ⟨hh, hl, hright⟩ := same_mover he hf hs
  have hj : e.index = f.index := congrArg Prod.fst hlabel
  have hw : e.wrap = f.wrap := by
    apply Bool.eq_iff_iff.mpr
    rw [e.wrap_iff, f.wrap_iff, hs, position, position, hl, hj]
  have hctx : e.A = f.A ∧ e.B = f.B ∧ e.C = f.C ∧ e.target = f.target := by
    unfold left at hl
    unfold right at hright
    unfold index skipped at hj
    cases hb : f.wrap
    · simp only [hw, hb, Bool.false_eq_true, ite_false, Nat.succ.injEq] at hl hright hj
      obtain ⟨hB, hsuf⟩ := List.append_inj hright hj
      exact ⟨hl, hB, (List.cons.inj hsuf).2, (List.cons.inj hsuf).1⟩
    · simp only [hw, hb, ite_true, List.length_append, Nat.succ.injEq] at hl hright hj
      rw [hright] at hj
      obtain ⟨hA, hsuf⟩ := List.append_inj hl (Nat.add_left_cancel hj)
      exact ⟨hA, (List.cons.inj hsuf).2, hright, (List.cons.inj hsuf).1⟩
  obtain ⟨ha, hb, hc, ht⟩ := hctx
  have hx : e.x = f.x := by
    have hx' := congrArg Prod.snd hlabel
    simp only [label, ht] at hx'
    split_ifs at hx' <;> first | exact Option.some.inj hx' | omega
  cases e
  cases f
  simp only at *
  congr

theorem allExits_labels_nodup (m : ℕ) (W : Columns) :
    ((allExits m W).map Exit.label).Nodup := by
  refine (allExits_nodup m W).map_on ?_
  intro e he f hf
  obtain ⟨hr, hs, hv⟩ := mem_allExits.mp he
  obtain ⟨hr', hs', hv'⟩ := mem_allExits.mp hf
  exact Exit.eq_of_label hv hv' (hr.trans hr'.symm) (hs.trans hs'.symm)

/-- The empty suffix occurs once exactly when simplification succeeds. -/
def terminalPaths (W : Columns) : List (List Exit) :=
  if reduction W = [] then [[]] else []

theorem mem_terminalPaths {W : Columns} {es : List Exit} :
    es ∈ terminalPaths W ↔ es = [] ∧ reduction W = [] := by
  unfold terminalPaths
  split <;> simp_all

theorem terminalPaths_nodup (W : Columns) : (terminalPaths W).Nodup := by
  unfold terminalPaths
  split <;> simp

/-- Enumerate the possible next steps after simplifying the current array. -/
def nextExits (m : ℕ) (W : Columns) : List Exit :=
  allExits (m + subtractions W) (reduction W)

theorem trace_cons_iff {b : Bool} {m : ℕ} {W : Columns} {e : Exit} {es : List Exit} :
    Trace b m W (e :: es) ↔ e ∈ nextExits m W ∧ Trace b e.row e.dest es := by
  rw [Trace.cons_iff, nextExits, mem_allExits, and_assoc, and_assoc]

/-- Enumerate successful continuations using at most fuel exits. The final
simplification is tested even when no further exit is permitted. -/
def allPaths : ℕ → ℕ → Columns → List (List Exit)
  | 0, _, W => terminalPaths W
  | fuel + 1, m, W =>
    terminalPaths W ++ (nextExits m W).flatMap (fun e =>
      (allPaths fuel e.row e.dest).map (List.cons e))

theorem mem_allPaths {m fuel : ℕ} {W : Columns} {es : List Exit} :
    es ∈ allPaths fuel m W ↔ Trace true m W es ∧ es.length ≤ fuel := by
  induction fuel generalizing m W es with
  | zero =>
    cases es with
    | nil => simp [allPaths, mem_terminalPaths, Trace.nil_iff]
    | cons e es => simp [allPaths, mem_terminalPaths]
  | succ fuel ih =>
    cases es with
    | nil => simp [allPaths, mem_terminalPaths, Trace.nil_iff]
    | cons e es =>
      simp only [allPaths, List.mem_append, mem_terminalPaths, List.cons_ne_nil,
        false_and, false_or, List.mem_flatMap, List.mem_map, List.cons.injEq,
        trace_cons_iff, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨x, hx, xs, hxs, rfl, rfl⟩
        exact ⟨⟨hx, (ih.mp hxs).1⟩, (ih.mp hxs).2⟩
      · rintro ⟨⟨he, ht⟩, hn⟩
        exact ⟨e, he, es, ih.mpr ⟨ht, hn⟩, rfl, rfl⟩

theorem allPaths_nodup (fuel m : ℕ) (W : Columns) : (allPaths fuel m W).Nodup := by
  induction fuel generalizing m W with
  | zero => exact terminalPaths_nodup W
  | succ fuel ih =>
    rw [allPaths]
    apply List.Nodup.append (terminalPaths_nodup W)
    · apply List.nodup_flatMap.mpr
      refine ⟨?_, (allExits_nodup _ _).imp ?_⟩
      · intro e _
        exact (ih _ _).map fun _ _ h => (List.cons.inj h).2
      · intro e f hef es he hf
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hf
        exact hef (List.cons.inj heq).1.symm
    · intro es he hf
      obtain ⟨rfl, _⟩ := mem_terminalPaths.mp he
      obtain ⟨e, _, ht⟩ := List.mem_flatMap.mp hf
      simp at ht

/-- Enumerate paths for a single fixed top row and diagram. -/
def diagramPaths (D : YoungDiagram) (γ : ℕ → ℕ) : List (List Exit) :=
  allPaths D.card 0 (initialColumns D γ)

theorem mem_diagramPaths {D : YoungDiagram} {γ : ℕ → ℕ} {es : List Exit} :
    es ∈ diagramPaths D γ ↔ Path (initialColumns D γ) es := by
  rw [diagramPaths, mem_allPaths]
  exact ⟨And.left, fun h => ⟨h, Trace.length_le h (initialColumns_profile D γ)⟩⟩

theorem diagramPaths_nodup (D : YoungDiagram) (γ : ℕ → ℕ) : (diagramPaths D γ).Nodup :=
  allPaths_nodup ..

theorem paths_finite (D : YoungDiagram) (γ : ℕ → ℕ) :
    Set.Finite {es | Path (initialColumns D γ) es} := by
  have he : {es | Path (initialColumns D γ) es} = {es | es ∈ diagramPaths D γ} := by
    ext es
    exact mem_diagramPaths.symm
  rw [he]
  exact List.finite_toSet _

/-- Erase the array contexts and retain only the manuscript's step labels. -/
def pathLabels (es : List Exit) : List (ℕ × Option ℕ) := es.map Exit.label

/-- The top row and an ordered list of step labels determine every intermediate
array and cumulative row index. -/
theorem Trace.eq_of_labels {b b' : Bool} {m : ℕ} {W : Columns} {es fs : List Exit}
    (he : Trace b m W es) (hf : Trace b' m W fs) (hl : pathLabels es = pathLabels fs) :
    es = fs := by
  induction es generalizing m W fs with
  | nil =>
    cases fs with
    | nil => rfl
    | cons f fs => simp [pathLabels] at hl
  | cons e es ih =>
    cases fs with
    | nil => simp [pathLabels] at hl
    | cons f fs =>
      obtain ⟨hr, hs, hv, ht⟩ := Trace.cons_iff.mp he
      obtain ⟨hr', hs', hv', ht'⟩ := Trace.cons_iff.mp hf
      obtain ⟨h₁, h₂⟩ := List.cons.inj hl
      have heq := Exit.eq_of_label hv hv' (hr.trans hr'.symm) (hs.trans hs'.symm) h₁
      subst f
      rw [ih ht ht' h₂]

theorem allPaths_labels_nodup (fuel m : ℕ) (W : Columns) :
    ((allPaths fuel m W).map pathLabels).Nodup := by
  refine (allPaths_nodup fuel m W).map_on ?_
  intro es he fs hf
  exact Trace.eq_of_labels (mem_allPaths.mp he).1 (mem_allPaths.mp hf).1

/-- Pair the representatives of a finite orbit with all their paths. -/
def orbitPaths {α : Type*} (D : YoungDiagram) (toRow : α → ℕ → ℕ)
    (orbit : List α) : List (α × List Exit) :=
  orbit.flatMap (fun a => (diagramPaths D (toRow a)).map (Prod.mk a))

theorem mem_orbitPaths {α : Type*} {D : YoungDiagram} {toRow : α → ℕ → ℕ}
    {orbit : List α} {a : α} {es : List Exit} :
    (a, es) ∈ orbitPaths D toRow orbit ↔ a ∈ orbit ∧ Path (initialColumns D (toRow a)) es := by
  rw [orbitPaths, List.mem_flatMap]
  constructor
  · rintro ⟨a', ha, h⟩
    obtain ⟨fs, hf, heq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨ha, mem_diagramPaths.mp hf⟩
  · rintro ⟨ha, he⟩
    exact ⟨a, ha, List.mem_map.mpr ⟨es, mem_diagramPaths.mpr he, rfl⟩⟩

theorem orbitPaths_nodup {α : Type*} (D : YoungDiagram) (toRow : α → ℕ → ℕ)
    {orbit : List α} (hn : orbit.Nodup) : (orbitPaths D toRow orbit).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_, hn.imp ?_⟩
  · intro a _
    exact (diagramPaths_nodup _ _).map (fun _ _ h => (Prod.mk.inj h).2)
  · intro a b hab es he hf
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hf
    exact hab (Prod.mk.inj heq).1.symm

theorem orbitPaths_finite {α : Type*} (D : YoungDiagram) (toRow : α → ℕ → ℕ)
    (orbit : List α) :
    Set.Finite {p : α × List Exit | p.1 ∈ orbit ∧ Path (initialColumns D (toRow p.1)) p.2} := by
  apply (List.finite_toSet (orbitPaths D toRow orbit)).subset
  rintro ⟨a, es⟩ h
  exact mem_orbitPaths.mpr h

/-- The sum of the upper entries. -/
def topWeight (W : Columns) : ℕ := (W.map Prod.fst).sum

/-- The domain of the coefficient C in Section 3.1. -/
def Balanced (W : Columns) : Prop := topWeight W = bottomWeight W

theorem lowerColumns_top {W : Columns} (hp : ∀ w ∈ W, 0 < w.1) :
    topWeight (lowerColumns W) + W.length = topWeight W := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    have h := hp w List.mem_cons_self
    have ht := ih fun z hz => hp z (List.mem_cons_of_mem _ hz)
    simp only [topWeight, lowerColumns, List.length_cons, List.map_cons, List.sum_cons] at ht ⊢
    omega

theorem Simplifies.balanced_iff {a b : ℕ × Columns} (e : Simplifies a b) :
    Balanced a.2 ↔ Balanced b.2 := by
  rcases e with ⟨_, L, R, ha, hb⟩ | ⟨_, _, hp, hb⟩
  · simp [Balanced, topWeight, bottomWeight, ha, hb]
  · have ht := lowerColumns_top (W := a.2) fun w hw => (hp w hw).1
    have hl := lowerColumns_weight (W := a.2) fun w hw => (hp w hw).2
    rw [hb, Balanced, Balanced]
    omega

theorem Reduces.balanced_iff {m n : ℕ} {W V : Columns} (r : Reduces m W n V) :
    Balanced W ↔ Balanced V := by
  have aux {a b : ℕ × Columns} (s : Relation.ReflTransGen Simplifies a b) :
      Balanced a.2 ↔ Balanced b.2 := by
    induction s with
    | refl => rfl
    | tail _ e ih => exact ih.trans e.balanced_iff
  exact aux r

theorem Balanced.reduction {W : Columns} (h : Balanced W) : Balanced (reduction W) :=
  (normalForm_spec 0 W).1.balanced_iff.mp h

theorem Exit.topWeight_eq {e : Exit} (h : e.Valid) :
    topWeight e.dest = topWeight e.src := by
  have hle := h.2.2.2.2.1
  unfold topWeight dest src
  split <;> simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] <;> omega

theorem Exit.balanced_dest {e : Exit} (h : e.Valid) (hs : Balanced e.src) : Balanced e.dest :=
  (Exit.topWeight_eq h).trans (hs.trans e.preserves_bottom.sum_eq.symm)

theorem Balanced.next {m : ℕ} {W : Columns} (h : Balanced W) {e : Exit}
    (he : e ∈ nextExits m W) : Balanced e.dest := by
  obtain ⟨_, hs, hv⟩ := mem_allExits.mp he
  exact Exit.balanced_dest hv (hs.symm ▸ h.reduction)

theorem allExits_of_not_reduced {W : Columns} (m : ℕ) (h : ¬ Reduced W) :
    allExits m W = [] := by
  by_contra hn
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨_, hs, hv⟩ := mem_allExits.mp he
  exact h (hs ▸ Exit.reduced hv)

/-- The zero weight and successor equations under the length bound of Lemma 4.2
work in any semiring, with the factors in traversal order. -/
def pathWeight {K : Type*} [Monoid K] (w : Exit → K) (es : List Exit) : K :=
  (es.map w).prod

theorem terminalPaths_sum {K : Type*} [Semiring K] (w : Exit → K) (W : Columns) :
    ((terminalPaths W).map (pathWeight w)).sum = if reduction W = [] then 1 else 0 := by
  unfold terminalPaths
  split <;> simp [pathWeight]

theorem allPaths_sum_succ {K : Type*} [Semiring K] (w : Exit → K) (fuel m : ℕ) (W : Columns) :
    ((allPaths (fuel + 1) m W).map (pathWeight w)).sum =
      (if reduction W = [] then 1 else 0) +
        ((nextExits m W).map (fun e =>
          w e * ((allPaths fuel e.row e.dest).map (pathWeight w)).sum)).sum := by
  rw [allPaths, List.map_append, List.sum_append, terminalPaths_sum, List.map_flatMap,
    List.flatMap, List.sum_flatten, List.map_map]
  congr 2
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_left]
  simp only [pathWeight, List.map_cons, List.prod_cons]

theorem trace_bound_next {fuel m : ℕ} {W : Columns}
    (hb : ∀ es, Trace false m W es → es.length ≤ fuel + 1)
    {e : Exit} (he : e ∈ nextExits m W) :
    ∀ es, Trace false e.row e.dest es → es.length ≤ fuel := by
  intro es ht
  exact Nat.succ_le_succ_iff.mp (hb (e :: es) (trace_cons_iff.mpr ⟨he, ht⟩))

theorem no_next_of_zero_bound {m : ℕ} {W : Columns}
    (hb : ∀ es, Trace false m W es → es.length ≤ 0) :
    nextExits m W = [] := by
  by_contra hn
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hn
  have h := hb [e] (trace_cons_iff.mpr ⟨he, by simp [Trace]⟩)
  simp at h

/-- Unfold a one-step recurrence through all successful paths. The bound
must hold for every prefix, not merely those paths which succeed. -/
theorem sum_allPaths {K : Type*} [Semiring K] (w : Exit → K) (C : Columns → K)
    (hc : ∀ (m : ℕ) (W : Columns), Balanced W →
      C W = (if reduction W = [] then 1 else 0) +
        ((nextExits m W).map (fun e => w e * C e.dest)).sum)
    {fuel m : ℕ} {W : Columns} (h : Balanced W)
    (hb : ∀ es, Trace false m W es → es.length ≤ fuel) :
    C W = ((allPaths fuel m W).map (pathWeight w)).sum := by
  induction fuel generalizing m W with
  | zero =>
    rw [allPaths, terminalPaths_sum]
    simpa only [no_next_of_zero_bound hb, List.map_nil, List.sum_nil, add_zero] using hc m W h
  | succ fuel ih =>
    rw [hc m W h, allPaths_sum_succ]
    congr 2
    apply List.map_congr_left
    intro e he
    exact congrArg (w e * ·) (ih (h.next he) (trace_bound_next hb he))

/-- Iterating the two simplification identities preserves a balanced coefficient. -/
theorem Reduces.coeff_eq {K : Type*} (C : Columns → K)
    (hs : ∀ a b, Simplifies a b → Balanced a.2 → C a.2 = C b.2)
    {m n : ℕ} {W V : Columns} (r : Reduces m W n V) (hb : Balanced W) :
    C W = C V := by
  have aux {a b : ℕ × Columns} (t : Relation.ReflTransGen Simplifies a b)
      (h : Balanced a.2) : C a.2 = C b.2 := by
    induction t with
    | refl => rfl
    | tail t e ih =>
      have h' := Reduces.balanced_iff t
      exact ih.trans (hs _ _ e (h'.mp h))
  exact aux r hb

/-- Derive the one-step equation from the two simplifications, the empty
coefficient, the obstruction at a bottom zero, and the reduced recurrence. -/
theorem coeff_next {K : Type*} [Semiring K] (w : Exit → K) (C : Columns → K)
    (hs : ∀ a b, Simplifies a b → Balanced a.2 → C a.2 = C b.2)
    (h0 : C [] = 1)
    (hz : ∀ W, Balanced W → ∀ x, 0 < x → (x, 0) ∈ W → C W = 0)
    (hc : ∀ (m : ℕ) W, Balanced W → Reduced W →
      C W = ((allExits m W).map (fun e => w e * C e.dest)).sum)
    (m : ℕ) (W : Columns) (h : Balanced W) :
    C W = (if reduction W = [] then 1 else 0) +
      ((nextExits m W).map (fun e => w e * C e.dest)).sum := by
  have hh : C W = C (reduction W) := Reduces.coeff_eq C hs (normalForm_spec 0 W).1 h
  have hn : Normal (reduction W) := (normalForm_spec 0 W).2
  rw [hh, nextExits]
  rcases hn.cases with he | ⟨x, hx, hw⟩ | hr
  · rw [he, h0]
    simp [allExits, slots]
  · have hne : reduction W ≠ [] := List.ne_nil_of_mem hw
    have hnred : ¬ Reduced (reduction W) :=
      fun hr => absurd (hr.1 _ hw) (Nat.lt_irrefl 0)
    rw [hz _ h.reduction x hx hw, allExits_of_not_reduced _ hnred]
    simp [hne]
  · have hne : reduction W ≠ [] := by
      obtain ⟨k, hk⟩ := hr.2
      exact List.ne_nil_of_mem hk
    simpa only [hne, ite_false, zero_add] using hc (m + subtractions W) _ h.reduction hr

/-- The multiplicative factor at one selected cell, before cancellation. -/
def stepWeight {K : Type*} [Field K] (q t : K) (e : Exit) : K :=
  (q - 1) * q ^ e.beta * t ^ (e.epsilon * e.h) / (1 - q ^ e.arm * t ^ e.h)

/-- Equation (30) in the proof of Theorem 1.4. Its inputs are only the
coefficient rules for simplification, failure, success and a single cyclic
scan. No hypothesis concerns the weight of complete paths. -/
theorem coeff_path_expansion {K : Type*} [Field K] (q t : K) (C : Columns → K)
    (hs : ∀ a b, Simplifies a b → Balanced a.2 → C a.2 = C b.2)
    (h0 : C [] = 1)
    (hz : ∀ W, Balanced W → ∀ x, 0 < x → (x, 0) ∈ W → C W = 0)
    (hc : ∀ (m : ℕ) W, Balanced W → Reduced W →
      C W = ((allExits m W).map (fun e => stepWeight q t e * C e.dest)).sum)
    (D : YoungDiagram) (γ : ℕ → ℕ) (h : Balanced (initialColumns D γ)) :
    C (initialColumns D γ) = ((diagramPaths D γ).map (pathWeight (stepWeight q t))).sum := by
  exact sum_allPaths _ C (coeff_next _ C hs h0 hz hc) h
    fun _ ht => ht.length_le (initialColumns_profile D γ)

/-- Pairing the orbit sum with the successful paths keeps the initial words
as labels, including the case of an empty orbit. -/
theorem sum_orbitPaths {K α : Type*} [Semiring K] (w : Exit → K) (C : Columns → K)
    (D : YoungDiagram) (toRow : α → ℕ → ℕ) (orbit : List α)
    (hc : ∀ a ∈ orbit, C (initialColumns D (toRow a)) =
      ((diagramPaths D (toRow a)).map (pathWeight w)).sum) :
    (orbit.map (fun a => C (initialColumns D (toRow a)))).sum =
      ((orbitPaths D toRow orbit).map (fun p => pathWeight w p.2)).sum := by
  rw [orbitPaths, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  simpa only [Function.comp_apply, List.map_map, Function.comp_def] using hc a ha

end LeanSF.HKOYEPositivity

module

public import Papers.HKOYEPositivity.Enumeration

/-! Counting the paths by successive choices, independent of row offset or
the order of equal and unequal columns. These symmetries are valid only for
unweighted counts, not the q,t weights. -/

@[expose] public section

namespace LeanSF.HKOYEPositivity

theorem moving_mem_min {L R : Columns} {h : ℕ} (hm : moving L h R)
    {k : ℕ} (hk : (0, k) ∈ L ++ (0, h) :: R) : h ≤ k :=
  ((moving_iff _ _ _).mp hm).2.1 _ hk rfl

theorem moving_prefix {L R : Columns} {h : ℕ} (hm : moving L h R) :
    L = (L ++ (0, h) :: R).takeWhile (fun w => w ≠ (0, h)) := by
  rw [List.takeWhile_append_of_pos]
  · simp
  · intro w hw
    apply decide_eq_true
    rintro rfl
    exact Nat.lt_irrefl _ (((moving_iff _ _ _).mp hm).2.2 _ hw rfl)

theorem moving_unique {L R U V : Columns} {h k : ℕ} (hm : moving L h R)
    (hn : moving U k V) (he : L ++ (0, h) :: R = U ++ (0, k) :: V) :
    h = k ∧ L = U ∧ R = V := by
  have hh : h = k := le_antisymm
    (moving_mem_min hm (by rw [he]; simp))
    (moving_mem_min hn (by rw [← he]; simp))
  subst k
  have hl := (moving_prefix hm).trans ((congrArg _ he).trans (moving_prefix hn).symm)
  subst U
  exact ⟨rfl, rfl, (List.cons.inj (List.append_cancel_left he)).2⟩

theorem Reduced.exists_moving {W : Columns} (hr : Reduced W) :
    ∃ L h R, W = L ++ (0, h) :: R ∧ moving L h R = true := by
  obtain ⟨hl, k, hk⟩ := hr
  let S := ((W.filter (fun w => w.1 = 0)).map Prod.snd).toFinset
  have hS (j : ℕ) : j ∈ S ↔ (0, j) ∈ W := by
    simp [S]
  have hn : S.Nonempty := ⟨k, (hS _).mpr hk⟩
  let h := S.min' hn
  have hmin {j : ℕ} (hj : (0, j) ∈ W) : h ≤ j := S.min'_le _ ((hS _).mpr hj)
  obtain ⟨L, R, he, hf⟩ := List.eq_append_cons_of_mem ((hS h).mp (S.min'_mem hn))
  refine ⟨L, h, R, he, ?_⟩
  rw [moving_iff, ← he]
  refine ⟨hl, ?_, ?_⟩
  · rintro ⟨x, y⟩ hw hx
    change x = 0 at hx
    subst x
    exact hmin hw
  · rintro ⟨x, y⟩ hw hx
    change x = 0 at hx
    subst x
    have hy := hmin (j := y) (by rw [he]; exact List.mem_append_left _ hw)
    exact lt_of_le_of_ne hy (fun h' => hf (h'.symm ▸ hw))

/-- Identify the complete scan with the concatenation of the right and left
segments at the unique moving column. -/
theorem allExits_at_moving {L R : Columns} {h : ℕ} (m : ℕ) (hm : moving L h R) :
    (allExits m (L ++ (0, h) :: R)).Perm
      ((slots R).flatMap (rightLetters m h L) ++ (slots L).flatMap (leftLetters m h R)) := by
  have hp : fromSlot m (L, (0,h), R) =
      (slots R).flatMap (rightLetters m h L) ++ (slots L).flatMap (leftLetters m h R) := by
    simp [fromSlot, hm]
  rw [← hp]
  apply (List.perm_ext_iff_of_nodup (allExits_nodup _ _) (fromSlot_nodup _ _)).mpr
  intro e
  rw [mem_allExits, mem_fromSlot]
  constructor
  · rintro ⟨hr, hs, hv⟩
    obtain ⟨hh, hl, hu⟩ := moving_unique ((e.valid_iff.mp hv).1) hm (e.src_eq.symm.trans hs)
    exact ⟨hr, hv, by rw [hh, hl, hu]⟩
  · rintro ⟨hr, hv, hp'⟩
    simp only [Prod.mk.injEq] at hp'
    obtain ⟨rfl, ⟨_, rfl⟩, rfl⟩ := hp'
    exact ⟨hr, e.src_eq, hv⟩

namespace PathCount

/-- The row annotation does not affect the destination or the allowed moves. -/
def atRow (m : ℕ) (e : Exit) : Exit := { e with row := m }

theorem exits_atRow (m n : ℕ) (W : Columns) :
    (allExits m W).Perm ((allExits n W).map (atRow m)) := by
  have hnod : ((allExits n W).map (atRow m)).Nodup := by
    refine (allExits_nodup _ _).map_on ?_
    rintro e he f hf h
    have hr := (mem_allExits.mp he).1.trans (mem_allExits.mp hf).1.symm
    cases e
    cases f
    simp only [atRow, Exit.mk.injEq] at h
    simp only [Exit.mk.injEq] at *
    exact ⟨hr, h.2⟩
  apply (List.perm_ext_iff_of_nodup (allExits_nodup _ _) hnod).mpr
  intro e
  rw [List.mem_map, mem_allExits]
  constructor
  · rintro ⟨rfl, hs, hv⟩
    exact ⟨atRow n e, mem_allExits.mpr ⟨rfl, hs, hv⟩, rfl⟩
  · rintro ⟨f, h, rfl⟩
    exact ⟨rfl, (mem_allExits.mp h).2⟩

def bounded (fuel : ℕ) (W : Columns) : ℕ := (allPaths fuel 0 W).length

theorem length_atRow (fuel m : ℕ) (W : Columns) : (allPaths fuel m W).length = bounded fuel W := by
  induction fuel generalizing m W with
  | zero => rfl
  | succ fuel ih =>
    rw [bounded]
    simp only [allPaths, List.length_append, List.length_flatMap, List.length_map,
      nextExits, ih]
    congr 1
    have h := exits_atRow (m + subtractions W) (0 + subtractions W) (reduction W)
    exact (h.map (fun e => bounded fuel e.dest)).sum_eq.trans (by rw [List.map_map])

theorem bounded_step (fuel : ℕ) (W : Columns) :
    bounded (fuel + 1) W = (terminalPaths W).length +
      ((allExits 0 (reduction W)).map (fun e => bounded fuel e.dest)).sum := by
  simp only [bounded, allPaths, List.length_append, List.length_flatMap, List.length_map,
    nextExits]
  have h := exits_atRow (0 + subtractions W) 0 (reduction W)
  congr 1
  have he (e : Exit) : (allPaths fuel e.row e.dest).length = bounded fuel e.dest :=
    length_atRow _ _ _
  simp only [he]
  exact (h.map (fun e => bounded fuel e.dest)).sum_eq.trans (by rw [List.map_map])

theorem lower_iff {W V : Columns} (p : W.Perm V) : canLower W = canLower V := by
  rw [Bool.eq_iff_iff, canLower_iff, canLower_iff]
  have h : W = [] ↔ V = [] := by
    constructor
    · rintro rfl
      exact p.nil_eq.symm
    · rintro rfl
      exact p.eq_nil
  simp only [ne_eq, h, p.mem_iff]

theorem reduction_perm {W V : Columns} (p : W.Perm V) : (reduction W).Perm (reduction V) := by
  have hs : (stripZeros W).Perm (stripZeros V) := p.filter _
  have hc := lower_iff hs
  by_cases h : canLower (stripZeros W)
  · have h' : canLower (stripZeros V) := hc ▸ h
    have hp : (lowerColumns (stripZeros W)).Perm (lowerColumns (stripZeros V)) := hs.map _
    rw [reduction, reduction, ← normalForm_strip 0 W, ← normalForm_strip 0 V,
      normalForm_lower _ h, normalForm_lower _ h', normalForm_add, normalForm_add (0 + 1)]
    exact reduction_perm hp
  · have h' : ¬ canLower (stripZeros V) := hc ▸ h
    rw [reduction, reduction, normalForm.eq_def 0 W, normalForm.eq_def 0 V]
    simpa [h, h'] using hs
termination_by bottomWeight W
decreasing_by exact lt_of_lt_of_eq (lowerColumns_weight_lt h) (stripZeros_weight W)

theorem reduced_perm {W V : Columns} (p : W.Perm V) : Reduced W ↔ Reduced V := by
  simp only [Reduced, Live, p.mem_iff]

theorem terminal_perm {W V : Columns} (p : W.Perm V) : terminalPaths W = terminalPaths V := by
  have h := reduction_perm p
  have he : reduction W = [] ↔ reduction V = [] := by
    constructor
    · intro he
      rw [he] at h
      exact h.nil_eq.symm
    · intro he
      rw [he] at h
      exact h.eq_nil
  simp only [terminalPaths, he]

theorem map_slots (W : Columns) : (slots W).map (fun p => p.2.1) = W := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [slots, List.map_cons, List.map_map]
    exact congrArg (w :: ·) ih

/-- Number contributed by a prescribed target column when the order of the
remaining columns is irrelevant. -/
def target (F : Columns → ℕ) (h : ℕ) (v : ℕ × ℕ) (R : Columns) : ℕ :=
  ((List.range (if h < v.2 then v.1 else v.1 - 1)).map (fun k =>
      F ((k + 1,h) :: (v.1 - (k + 1),v.2) :: R))).sum

def Symmetric (F : Columns → ℕ) : Prop := ∀ {W V : Columns}, W.Perm V → F W = F V

theorem target_perm {F : Columns → ℕ} (hf : Symmetric F) (h : ℕ) (v : ℕ × ℕ)
    {W V : Columns} (p : W.Perm V) : target F h v W = target F h v V := by
  unfold target
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  exact hf (p.cons _ |>.cons _)

theorem letters_target {F : Columns → ℕ} (hf : Symmetric F)
    (m h : ℕ) (w : Bool) (A B C : Columns) (v : ℕ × ℕ) :
    ((letters m h w A B C v).map (fun e => F e.dest)).sum =
      target F h v (A ++ B ++ C) := by
  rw [letters, List.map_map, target]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  apply hf
  cases w
  · exact List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
  · simp only [Exit.dest, ite_true, List.append_assoc]
    exact List.perm_middle.trans (List.Perm.cons _ List.perm_middle)

theorem scan_right {F : Columns → ℕ} (hf : Symmetric F) (m h : ℕ) (L R : Columns) :
    (((slots R).flatMap (rightLetters m h L)).map (fun e => F e.dest)).sum =
      (R.map (fun v => target F h v ((L ++ R).erase v))).sum := by
  rw [List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
  apply congrArg List.sum
  conv_rhs => rhs; rw [← map_slots R]
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨B, v, C⟩ hp
  have he := mem_slots.mp hp
  simp only [Function.comp_apply, rightLetters, letters_target hf]
  apply target_perm hf
  rw [he, ← List.append_assoc]
  exact (List.cons_perm_iff_perm_erase.mp List.perm_middle.symm).2

theorem scan_left {F : Columns → ℕ} (hf : Symmetric F) (m h : ℕ) (L R : Columns) :
    (((slots L).flatMap (leftLetters m h R)).map (fun e => F e.dest)).sum =
      (L.map (fun v => target F h v ((L ++ R).erase v))).sum := by
  rw [List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
  apply congrArg List.sum
  conv_rhs => rhs; rw [← map_slots L]
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨A, v, B⟩ hp
  have he := mem_slots.mp hp
  simp only [Function.comp_apply, leftLetters, letters_target hf]
  apply target_perm hf
  rw [he]
  simp only [List.append_assoc, List.cons_append]
  exact (List.cons_perm_iff_perm_erase.mp List.perm_middle.symm).2

/-- The full contribution of all possible targets with multiplicity. -/
def scan (F : Columns → ℕ) (h : ℕ) (S : Columns) : ℕ :=
  (S.map (fun v => target F h v (S.erase v))).sum

theorem scan_symmetric {F : Columns → ℕ} (hf : Symmetric F) (h : ℕ) : Symmetric (scan F h) := by
  intro W V p
  rw [scan, scan]
  refine Eq.trans (p.map _).sum_eq ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  exact target_perm hf _ _ (p.erase v)

theorem scan_eq {F : Columns → ℕ} (hf : Symmetric F)
    {L R : Columns} {h : ℕ} (hm : moving L h R) :
    ((allExits 0 (L ++ (0,h) :: R)).map (fun e => F e.dest)).sum =
      scan F h (L ++ R) := by
  rw [((allExits_at_moving 0 hm).map (fun e => F e.dest)).sum_eq, List.map_append,
    List.sum_append, scan_right hf, scan_left hf, scan, List.map_append, List.sum_append, add_comm]

theorem sum_exit_perm {F : Columns → ℕ} (hf : Symmetric F)
    {W V : Columns} (p : W.Perm V) :
    ((allExits 0 W).map (fun e => F e.dest)).sum =
      ((allExits 0 V).map (fun e => F e.dest)).sum := by
  by_cases hr : Reduced W
  · obtain ⟨L, h, R, rfl, hm⟩ := hr.exists_moving
    obtain ⟨U, k, X, rfl, hn⟩ := ((reduced_perm p).mp hr).exists_moving
    have hh : h = k := le_antisymm
      (moving_mem_min hm (p.mem_iff.mpr (by simp)))
      (moving_mem_min hn (p.mem_iff.mp (by simp)))
    subst k
    rw [scan_eq hf hm, scan_eq hf hn]
    exact scan_symmetric hf h (List.perm_middle.symm.trans (p.trans List.perm_middle)).cons_inv
  · have hr' : ¬ Reduced V := mt (reduced_perm p).mpr hr
    rw [allExits_of_not_reduced _ hr, allExits_of_not_reduced _ hr']

theorem bounded_symmetric (fuel : ℕ) : Symmetric (bounded fuel) := by
  induction fuel with
  | zero =>
    intro W V p
    simp only [bounded, allPaths, terminal_perm p]
  | succ fuel ih =>
    intro W V p
    rw [bounded_step, bounded_step, terminal_perm p, sum_exit_perm ih (reduction_perm p)]

theorem bounded_reduction (fuel : ℕ) (W : Columns) :
    bounded fuel W = bounded fuel (reduction W) := by
  have hn : Normal (reduction W) := (normalForm_spec 0 W).2
  have h : reduction (reduction W) = reduction W := by
    change (normalForm 0 (reduction W)).2 = reduction W
    rw [normalForm_of_normal _ hn]
  cases fuel with
  | zero => simp only [bounded, allPaths, terminalPaths, h]
  | succ fuel => rw [bounded_step, bounded_step, h]; simp only [terminalPaths, h]

theorem bounded_front (fuel : ℕ) {h : ℕ} {S : Columns} (hm : moving [] h S) :
    bounded (fuel + 1) ((0,h) :: S) = scan (bounded fuel) h S := by
  have hr : Reduced ((0,h) :: S) := ⟨((moving_iff _ _ _).mp hm).1, h, List.mem_cons_self⟩
  have he : reduction ((0,h) :: S) = (0,h) :: S := by
    rw [reduction, normalForm_of_normal _ hr.normal]
  rw [bounded_step, terminalPaths, he]
  simpa only [List.nil_append, List.cons_ne_nil, ite_false, List.length_nil, zero_add] using
    scan_eq (bounded_symmetric fuel) hm

/-- A rectangular bound suffices for the number of exits from any bottom row.
Sorting or even assuming positivity of the bottom row is unnecessary. -/
def budget (W : Columns) : ℕ := bottomWeight W * W.length

def heightDiagram (W : Columns) : YoungDiagram where
  cells := (Finset.range (bottomWeight W) ×ˢ Finset.range W.length).filter
    (fun c => c.2 < taller W c.1)
  isLowerSet := by
    intro b a hab hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb ⊢
    have hm : taller W b.1 ≤ taller W a.1 := by
      apply List.countP_mono_left
      intro v _ hv
      exact decide_eq_true (lt_of_le_of_lt hab.1 (of_decide_eq_true hv))
    exact ⟨⟨lt_of_le_of_lt hab.1 hb.1.1, lt_of_le_of_lt hab.2 hb.1.2⟩,
      lt_of_le_of_lt hab.2 (lt_of_lt_of_le hb.2 hm)⟩

theorem heightDiagram_profile (W : Columns) : Profile (heightDiagram W) 0 W := by
  intro k
  rw [Nat.zero_add]
  have h (j : ℕ) : j < (heightDiagram W).rowLen k ↔ j < taller W k := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells]
    simp only [heightDiagram, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨And.right, fun hj => ⟨⟨?_, ?_⟩, hj⟩⟩
    · obtain ⟨v, hv, hk⟩ := List.countP_pos_iff.mp
        (show 0 < taller W k from lt_of_le_of_lt j.zero_le hj)
      exact lt_of_lt_of_le (of_decide_eq_true hk)
        (List.le_sum_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩))
    · exact lt_of_lt_of_le hj List.countP_le_length
  exact le_antisymm (le_of_not_gt fun he => (Nat.lt_irrefl _ ((h _).mpr he)))
    (le_of_not_gt fun he => Nat.lt_irrefl _ ((h _).mp he))

theorem heightDiagram_bound (W : Columns) : (heightDiagram W).card ≤ budget W := by
  exact (Finset.card_filter_le _ _).trans
    (by rw [Finset.card_product, Finset.card_range, Finset.card_range]; exact le_rfl)

/-- Unweighted number of successful paths; the proof of stability below
shows that the explicit finite bound does not truncate any path. -/
def total (W : Columns) : ℕ := bounded (budget W) W

theorem path_bound {W : Columns} {es : List Exit} (p : Trace true 0 W es) :
    es.length ≤ budget W := (p.length_le (heightDiagram_profile W)).trans (heightDiagram_bound W)

theorem total_of_bound {W : Columns} {fuel : ℕ}
    (h : ∀ es, Trace true 0 W es → es.length ≤ fuel) : total W = bounded fuel W := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (allPaths_nodup _ _ _) (allPaths_nodup _ _ _)).mpr
  intro es
  rw [mem_allPaths, mem_allPaths]
  exact ⟨fun p => ⟨p.1, h es p.1⟩, fun p => ⟨p.1, path_bound p.1⟩⟩

theorem total_eq_diagramPaths (D : YoungDiagram) (γ : ℕ → ℕ) :
    total (initialColumns D γ) = (diagramPaths D γ).length :=
  total_of_bound fun _ ht => ht.length_le (initialColumns_profile D γ)

theorem total_stable {W : Columns} {n : ℕ} (h : budget W ≤ n) : total W = bounded n W :=
  total_of_bound fun _ p => (path_bound p).trans h

theorem total_symmetric : Symmetric total := by
  intro W V p
  have h : budget W = budget V := by
    rw [budget, budget, p.length_eq, bottomWeight, bottomWeight, (p.map Prod.snd).sum_eq]
  rw [total, total, h, bounded_symmetric _ p]

theorem total_reduction (W : Columns) : total W = total (reduction W) := by
  let n := max (budget W) (budget (reduction W))
  rw [total_stable (n := n) (le_max_left _ _), total_stable (n := n) (le_max_right _ _)]
  exact bounded_reduction _ _

theorem total_front {h : ℕ} {S : Columns} (hm : moving [] h S) :
    total ((0,h) :: S) = scan total h S := by
  let n := budget ((0,h) :: S)
  rw [total_stable (n := n + 1) (Nat.le_succ _), bounded_front _ hm]
  unfold scan
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  unfold target
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  apply Eq.symm
  apply total_stable
  have hp := List.perm_cons_erase hv
  have hh := (hp.map Prod.snd).sum_eq
  have hl := hp.length_eq
  unfold n budget bottomWeight
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hh hl ⊢
  rw [hh, hl, add_assoc]

theorem total_normal {W : Columns} (h : Normal W) (hr : ¬ Reduced W) :
    total W = if W = [] then 1 else 0 := by
  have he : reduction W = W := by rw [reduction, normalForm_of_normal _ h]
  rw [total_stable (Nat.le_succ _), bounded_step, terminalPaths, he, allExits_of_not_reduced _ hr]
  split <;> simp

theorem total_nil : total [] = 1 := by
  have h : ¬ Reduced [] := by simp [Reduced]
  rw [total_normal normal_nil h]
  rfl

theorem total_strip (W : Columns) : total W = total (stripZeros W) := by
  have he : reduction (stripZeros W) = reduction W := by
    unfold reduction
    rw [normalForm_strip]
  rw [total_reduction W, total_reduction (stripZeros W), he]

theorem total_zero (W : Columns) : total ((0,0) :: W) = total W := by
  rw [total_strip ((0,0) :: W), total_strip W]
  simp [stripZeros]

theorem total_lower {W : Columns} (h : ∀ w ∈ W, 0 < w.1 ∧ 0 < w.2) :
    total W = total (lowerColumns W) := by
  by_cases he : W = []
  · subst W
    rfl
  have hc := (canLower_iff W).mpr ⟨he, h⟩
  have hr : reduction W = reduction (lowerColumns W) := by
    unfold reduction
    rw [normalForm_lower _ hc, normalForm_add (0 + 1)]
  rw [total_reduction W, total_reduction (lowerColumns W), hr]

theorem total_bottom_zero {W : Columns} {x : ℕ} (hx : 0 < x) (hw : (x,0) ∈ W) :
    total W = 0 := by
  have hz : (x,0) ∈ stripZeros W := by simp [stripZeros, hx.ne', hw]
  have hn : Normal (stripZeros W) := by
    refine ⟨stripZeros_no_zero _, Bool.eq_false_iff.mpr ?_⟩
    intro hc
    exact Nat.lt_irrefl 0 (((canLower_iff _).mp hc).2 _ hz).2
  have hr : ¬ Reduced (stripZeros W) := fun h => Nat.lt_irrefl 0 (h.1 _ hz)
  rw [total_strip W, total_normal hn hr, ite_eq_right (List.ne_nil_of_mem hz)]

theorem balanced_of_trace {W : Columns} {es : List Exit} {m : ℕ} (p : Trace true m W es) :
    Balanced W := by
  induction es generalizing W m with
  | nil =>
    rw [Trace.nil_iff] at p
    apply (normalForm_spec 0 W).1.balanced_iff.mpr
    change Balanced (reduction W)
    rw [p]
    rfl
  | cons e es ih =>
    rw [Trace] at p
    apply p.1.balanced_iff.mpr
    exact (Exit.topWeight_eq p.2.1).symm.trans
      ((ih p.2.2).trans e.preserves_bottom.sum_eq)

theorem total_unbalanced {W : Columns} (h : ¬ Balanced W) : total W = 0 := by
  apply List.length_eq_zero_iff.mpr
  by_contra hn
  obtain ⟨es, he⟩ := List.exists_mem_of_ne_nil _ hn
  exact h (balanced_of_trace (mem_allPaths.mp he).1)

end PathCount

end LeanSF.HKOYEPositivity

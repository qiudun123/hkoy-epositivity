module

public import Papers.HKOYEPositivity.GeneralBlocks
public import Papers.HKOYEPositivity.BlockStatistics

/-! # Bounds and fixed leg multisets for the earlier draft's two one-term expansions

The first inequality on the start of a block is attained by the factor of
the corner in every nonempty diagonal diagram. Every row block of the
single-column coefficient attains the inequality on the final exponent.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open Certificate Certificate.Separation Certificate.Statistics

/-- The padded row read by the certificate checker is the geometric row width. -/
theorem part_rows (D : YoungDiagram) (i : ℕ) : part D.rowLens i = D.rowLen i := by
  by_cases h : i < D.rowLens.length
  · rw [part, List.getElem?_eq_getElem h, Option.getD_some, YoungDiagram.get_rowLens]
  rw [part, List.getElem?_eq_none (not_lt.mp h), Option.getD_none]
  by_contra hn
  exact h (by
    rw [YoungDiagram.length_rowLens]
    exact YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero (Ne.symm hn))))

/-- A listed row contributes a candidate to the maximum drop for this height. -/
theorem drop_ge (D : YoungDiagram) (b i : ℕ) (hi : i < D.colLen 0) :
    D.rowLen i - D.rowLen (i+b) ≤ dropWidth D.rowLens b := by
  rw [dropWidth, YoungDiagram.length_rowLens]
  simp only [part_rows]
  let L := (List.range (D.colLen 0)).map fun i => D.rowLen i - D.rowLen (i+b)
  have hm : D.rowLen i - D.rowLen (i+b) ∈ L :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi,rfl⟩
  change _ ≤ L.max?.getD 0
  cases h : L.max? with
  | none => exact (List.not_mem_nil (List.max?_eq_none_iff.mp h ▸ hm)).elim
  | some k => exact (List.max?_eq_some_iff.mp h).2 _ hm

/-- At the full height of a nonempty diagram the maximum drop is the first width. -/
theorem drop_height (D : YoungDiagram) (h : 0 < D.colLen 0) :
    dropWidth D.rowLens (D.colLen 0) = D.rowLen 0 := by
  rw [dropWidth, YoungDiagram.length_rowLens]
  simp only [part_rows]
  let L := (List.range (D.colLen 0)).map fun i => D.rowLen i - D.rowLen (i+D.colLen 0)
  have hz : D.rowLen (D.colLen 0) = 0 := by
    by_contra hn
    exact (lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn)))).elim
  have hm : L.max? = some (D.rowLen 0) := by
    apply List.max?_eq_some_iff.mpr
    refine ⟨List.mem_map.mpr ⟨0,List.mem_range.mpr h, by simp [hz]⟩, ?_⟩
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact (Nat.sub_le _ _).trans (D.rowLen_anti _ _ (Nat.zero_le i))
  exact congrArg (fun a => a.getD 0) hm

/-- All diagonal blocks satisfy the earlier draft's three parameter bounds. -/
theorem diagonal_range (D : YoungDiagram) {B : Block} (h : B ∈ diagonalBlocks D) :
    InRange D.rowLens B := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,j,hij,rfl⟩ := (hook_mem_iff D v).mp hv
  have ht := YoungDiagram.mem_iff_lt_colLen.mp hij
  have hw := YoungDiagram.mem_iff_lt_rowLen.mp hij
  have hc := D.colLen_anti 0 j (Nat.zero_le _)
  have he : D.rowLen (D.colLen j) ≤ j := by
    by_contra! hn
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hn))
  have hdrop := drop_ge D (D.colLen j-i) i (ht.trans_le hc)
  rw [Nat.add_sub_of_le ht.le] at hdrop
  have hpos := row_nonempty D (i := D.colLen j-i-1) (by omega)
  simp only [InRange, simpleBlock, YoungDiagram.length_rowLens,
    max_eq_right (show 1 ≤ D.colLen j-i by omega), part_rows]
  omega

/-- The corner supplies a sharp starting exponent as soon as the diagram is nonempty. -/
theorem diagonal_sharp (D : YoungDiagram) (h : 0 < D.card) :
    ∃ B ∈ diagonalBlocks D, B.b = D.rowLens.length ∧
      B.c = (dropWidth D.rowLens B.b : ℤ) - 1 := by
  have hc := (diagramOrigin_mem_iff D).mpr h
  have hw := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have ht := YoungDiagram.mem_iff_lt_colLen.mp hc
  refine ⟨simpleBlock (D.rowLen 0 - 0 - 1) (D.colLen 0 - 0),
    List.mem_map.mpr ⟨_,(hook_mem_iff D _).mpr ⟨0,0,hc,rfl⟩,rfl⟩, ?_⟩
  simp only [simpleBlock, Nat.sub_zero, YoungDiagram.length_rowLens,
    max_eq_right (show 1 ≤ D.colLen 0 from ht), drop_height D ht]
  simp [Int.ofNat_sub (show 1 ≤ D.rowLen 0 from hw)]

/-- Each nonempty row gives a valid block attaining the last bound exactly. -/
theorem column_range_sharp (D : YoungDiagram) {B : Block} (h : B ∈ columnBlocks D) :
    InRange D.rowLens B ∧ B.c - (B.r : ℤ) + 1 = 1 - (part D.rowLens (B.b-1) : ℤ) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hi' := List.mem_range.mp hi
  have hw := row_nonempty D hi'
  have hd := drop_ge D (i+1) (D.colLen 0 - 1) (by omega)
  have hz : D.rowLen (D.colLen 0 - 1 + (i + 1)) = 0 := by
    by_contra hn
    have := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn))
    omega
  have hp := row_nonempty D (i := D.colLen 0 - 1) (by omega)
  simp only [InRange, rowBlock, YoungDiagram.length_rowLens,
    max_eq_right (show 1 ≤ D.rowLen i from hw), part_rows, Nat.add_sub_cancel]
  omega

/-- A count as an additive sum, for comparison after reversing each column. -/
theorem count_as_sum (k : ℕ) (L : List ℕ) :
    L.count k = (L.map fun v => if v = k then 1 else 0).sum := by
  induction L with
  | nil => rfl
  | cons v L ih => simp [List.count_cons, ih, Nat.add_comm]

/-- A row-indexed list of box statistics sums to its diagram sum. -/
theorem sum_by_cells (D : YoungDiagram) (f : ℕ × ℕ → ℕ) :
    ((List.range (D.colLen 0)).map fun i =>
      ((List.range (D.rowLen i)).map fun j => f (i,j)).sum).sum =
      ∑ c ∈ D.cells, f c := by
  have hf : ∀ c ∈ D.cells, c.1 ∈ Finset.range (D.colLen 0) := by
    intro c hc
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
      (D.up_left_mem (le_refl _) (Nat.zero_le _) hc))
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Finset.sum_fiberwise_of_maps_to hf f]
  refine Finset.sum_congr rfl ?_
  intro i _
  change _ = ∑ c ∈ D.row i, f c
  rw [YoungDiagram.row_eq_prod, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Finset.sum_product, Finset.sum_singleton]

/-- The multiset of upper-leg lengths is obtained by reflecting each column. -/
theorem inclusive_legs_sum (D : YoungDiagram) (f : ℕ → ℕ) :
    ∑ c ∈ D.cells, f (D.colLen c.2 - c.1) = ∑ c ∈ D.cells, f (c.1+1) := by
  have hf : ∀ c ∈ D.cells, c.2 ∈ Finset.range (D.rowLen 0) := by
    intro c hc
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp
      (D.up_left_mem (Nat.zero_le _) (le_refl _) hc))
  rw [← Finset.sum_fiberwise_of_maps_to hf, ← Finset.sum_fiberwise_of_maps_to hf
    (fun c => f (c.1+1))]
  refine Finset.sum_congr rfl ?_
  intro j _
  change ∑ c ∈ D.col j, f (D.colLen c.2 - c.1) = ∑ c ∈ D.col j, f (c.1+1)
  rw [YoungDiagram.col_eq_prod]
  simp only [Finset.sum_product, Finset.sum_singleton]
  rw [← Finset.sum_range_reflect (fun i => f (i+1)) (D.colLen j)]
  exact Finset.sum_congr rfl fun i hi =>
    congrArg f (by have := Finset.mem_range.mp hi; omega)

/-- The certificate's row-major leg list has all the expected multiplicities. -/
theorem leg_list_sum (D : YoungDiagram) (f : ℕ → ℕ) :
    ((legs D.rowLens).map f).sum = ∑ c ∈ D.cells, f (D.colLen c.2 - c.1) := by
  rw [legs, hookExponents, rowLens_zipIdx, List.flatMap_map, List.map_flatMap,
    List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
  simp only [List.map_map, Function.comp_def, rowLens_count]
  exact sum_by_cells D (fun c => f (D.colLen c.2 - c.1))

/-- The upper-leg degrees of the diagonal blocks are already in row-major order. -/
theorem diagonal_legs (D : YoungDiagram) :
    ((diagonalBlocks D).flatMap unpack).map Prod.fst = legs D.rowLens := by
  rw [diagonalBlocks, List.flatMap_map, List.map_flatMap, legs]
  generalize hh : hookExponents D.rowLens = L
  have hp : ∀ v ∈ L, 0 < v.2 := by
    subst L
    exact fun _ hv => hook_leg_pos hv
  clear hh
  induction L with
  | nil => rfl
  | cons v L ih =>
    have hv := hp v (List.mem_cons_self)
    rw [List.flatMap_cons, List.map_cons, ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))]
    simp [unpack, simpleBlock, max_eq_right (show 1 ≤ v.2 from hv)]

/-- The row blocks have the same degree multiset after reflecting columns. -/
theorem column_legs (D : YoungDiagram) :
    (((columnBlocks D).flatMap unpack).map Prod.fst).Perm (legs D.rowLens) := by
  apply List.perm_iff_count.mpr
  intro k
  rw [count_as_sum, count_as_sum, leg_list_sum,
    inclusive_legs_sum D (fun v => if v = k then 1 else 0),
    ← sum_by_cells, columnBlocks, List.flatMap_map, List.map_flatMap, List.map_flatMap,
    List.flatMap, List.sum_flatten, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hw := row_nonempty D (List.mem_range.mp hi)
  simp only [Function.comp_def, unpack, rowBlock, max_eq_right (show 1 ≤ D.rowLen i from hw),
    List.map_map]

open CoefficientField SymmetricFunction

/-- A product with the right multiset is a pure one-term expansion. -/
theorem fixed_single {n : ℕ} {bs : List ℕ} {l : List Block} (hl : totalLength l = n)
    (hp : ((l.flatMap unpack).map Prod.fst).Perm bs) (a : ℤ) :
    FixedBlocks n bs (monomial a 0 * blockProduct l) := by
  let s : BlockTerm n := ⟨1, one_pos, a, 0, l, hl⟩
  refine ⟨[s], by simp [s, BlockTerm.polynomial], ?_⟩
  intro t ht
  rw [List.mem_singleton] at ht
  subst t
  exact ⟨rfl, hp⟩

/-- The diagonal representative of the real integral-form coordinate has
the fixed multiset of leg lengths required in the earlier draft. -/
theorem diagonal_fixed {n : ℕ} (μ : Nat.Partition n) :
    ∃ p : Certificate.Poly,
      realize p = hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction μ) ∧
      FixedBlocks n (legs (partitionRows μ)) (extendCoeffs p) := by
  refine ⟨hooks (partitionRows μ), (realize_hooks μ).trans (macdonaldJ_schur_diagonal μ).symm, ?_⟩
  rw [partitionRows, diagonal_product]
  have hl : totalLength (diagonalBlocks (YoungDiagram.ofPartition μ)) = n := by
    simp [totalLength, diagonalBlocks, simpleBlock, Function.comp_def]
    simpa [partitionRows] using hook_count μ
  simpa [monomial] using fixed_single hl (List.Perm.of_eq (diagonal_legs _)) 0

/-- The single-column coordinate satisfies the same pure q-shift condition
for every diagram, including the empty one. -/
theorem column_fixed {n : ℕ} (μ : Nat.Partition n) :
    ∃ p : Certificate.Poly,
      realize p = hallForm RationalFunction (macdonaldJ μ)
        (schur RationalFunction (Nat.Partition.indiscrete n).conjugate) ∧
      FixedBlocks n (legs (partitionRows μ)) (extendCoeffs p) := by
  refine ⟨_, realize_column μ, ?_⟩
  rw [extend_product]
  exact fixed_single (column_length μ) (column_legs _) _

end LeanSF.HKOYEPositivity

module

public import SymmetricFunctions.Core.MacdonaldEvaluation

/-! # Separating the two ends of each nonempty column

The same internal cells remain after extracting either the initial cells
or the terminal cells of all columns. These products avoid any choice of
an ordering of cells and are also valid on the empty diagram.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Hook

open Finset

/-- Cells outside the first row. -/
def internalCells (D : YoungDiagram) : Finset (ℕ × ℕ) := D.cells.filter (fun c => c.1 ≠ 0)

/-- Column i is nonempty exactly when i belongs to the range of the first row. -/
theorem col_positive (D : YoungDiagram) (i : ℕ) : 0 < D.colLen i ↔ i < D.rowLen 0 := by
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]

/-- Split off the first row. -/
theorem product_initial {A : Type*} [CommMonoid A] (D : YoungDiagram) (f : ℕ × ℕ → A) :
    ∏ c ∈ D.cells, f c =
      (∏ i ∈ range (D.rowLen 0), f (0,i)) * ∏ c ∈ internalCells D, f c := by
  rw [← prod_filter_mul_prod_filter_not D.cells (fun c => c.1 = 0)]
  refine congrArg (· * ∏ c ∈ internalCells D, f c) ?_
  symm
  refine prod_bij (fun i _ => (0,i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (mem_range.mp hi),rfl⟩
  · intro i _ j _ h
    exact congrArg Prod.snd h
  rintro ⟨r,i⟩ h
  obtain ⟨hc,rfl⟩ := mem_filter.mp h
  exact ⟨i, mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp hc),rfl⟩

/-- Split off the first row omitting any one of its cells. -/
theorem product_initial_erase {A : Type*} [CommMonoid A] (D : YoungDiagram) (j : ℕ)
    (f : ℕ × ℕ → A) :
    ∏ c ∈ D.cells.erase (0,j), f c =
      (∏ i ∈ (range (D.rowLen 0)).erase j, f (0,i)) * ∏ c ∈ internalCells D, f c := by
  rw [← prod_filter_mul_prod_filter_not (D.cells.erase (0,j)) (fun c => c.1 = 0)]
  have he : (D.cells.erase (0,j)).filter (fun c => ¬ c.1 = 0) = internalCells D := by
    ext c
    simp only [internalCells, mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨fun he => h.2 (congrArg Prod.fst he), h.1⟩, h.2⟩⟩
  rw [he]
  congr 1
  symm
  refine prod_bij (fun i _ => (0,i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hne (congrArg Prod.snd h),
      YoungDiagram.mem_iff_lt_rowLen.mpr (mem_range.mp hm)⟩,rfl⟩
  · intro i _ k _ h
    exact congrArg Prod.snd h
  rintro ⟨r,i⟩ h
  obtain ⟨hc,rfl⟩ := mem_filter.mp h
  obtain ⟨hne,hm⟩ := mem_erase.mp hc
  exact ⟨i,mem_erase.mpr ⟨fun h => hne (by rw [h]),
    mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp hm)⟩,rfl⟩

/-- Shift up each cell in its own column. The new cells outside the diagram
are indexed by the column ends. The rest are the internal cells. -/
theorem product_terminal {A : Type*} [CommMonoid A] (D : YoungDiagram) (f : ℕ × ℕ → A) :
    ∏ c ∈ D.cells, f (c.1+1,c.2) =
      (∏ i ∈ range (D.rowLen 0), f (D.colLen i,i)) * ∏ c ∈ internalCells D, f c := by
  rw [← prod_filter_mul_prod_filter_not D.cells (fun c => c.1+1 = D.colLen c.2)]
  congr 1
  · refine prod_bij (fun c _ => c.2) ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨h,_⟩ := mem_filter.mp hc
      exact mem_range.mpr ((col_positive D _).mp
        (Nat.zero_lt_of_lt (YoungDiagram.mem_iff_lt_colLen.mp h)))
    · intro c hc d hd h
      apply Prod.ext _ h
      have ha := (mem_filter.mp hc).2
      have hb := (mem_filter.mp hd).2
      rw [h] at ha
      omega
    · intro i hi
      have hp := (col_positive D i).mpr (mem_range.mp hi)
      exact ⟨(D.colLen i - 1,i), mem_filter.mpr ⟨YoungDiagram.mem_iff_lt_colLen.mpr
        (by omega),Nat.sub_add_cancel hp⟩, rfl⟩
    intro c hc
    rw [(mem_filter.mp hc).2]
  refine prod_bij (fun c _ => (c.1+1,c.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    obtain ⟨h,hn⟩ := mem_filter.mp hc
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp h
    exact mem_filter.mpr ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega),Nat.succ_ne_zero _⟩
  · intro c _ d _ h
    exact Prod.ext (Nat.add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2
  rintro ⟨r,i⟩ h
  obtain ⟨hc,hr⟩ := mem_filter.mp h
  have hlt := YoungDiagram.mem_iff_lt_colLen.mp hc
  change r ≠ 0 at hr
  refine ⟨(r-1,i), mem_filter.mpr ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega), ?_⟩, ?_⟩
  · change r-1+1 ≠ D.colLen i
    omega
  · exact Prod.ext (Nat.sub_add_cancel (by omega)) rfl

end LeanSF.HKOYEPositivity.Hook

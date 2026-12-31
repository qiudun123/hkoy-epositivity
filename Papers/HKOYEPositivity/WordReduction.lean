module

public import Papers.HKOYEPositivity.WordEigen
public import Papers.HKOYEPositivity.PathBridge

/-! # Extracting the elementary coefficient of the integral form

Apply the word basis coordinate indexed by the transposed diagram to
the actual finite dual Cauchy expansion. Multiplication by Macdonald's
integral factor cancels all path denominators.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open CoefficientField SymmetricFunction

variable {n s : ℕ} {A : WordBasis RationalFunction}

theorem Laws.swappedWord_coord (ha : Laws q t A) (s : ℕ) (μ : Nat.Partition n)
    (v : List ℕ) :
    A.coord v (swappedWord s μ) = if v ∈ orbitWords s μ then 1 else 0 := by
  rw [ha.swappedWord_orbit, map_sum]
  simp only [coord_self, Finset.sum_ite_eq', List.mem_toFinset]

/-- Extract the coefficient at an arbitrary word of shape μ. -/
theorem Laws.elem_P_coord (ha : Laws q t A) {μ : Nat.Partition n} (ν : Nat.Partition n)
    {v : List ℕ} (hv : v ∈ orbitWords s μ) :
    (elementaryBasis RationalFunction n).repr (homogeneousMacdonaldP μ.conjugate) ν =
      ∑ w ∈ (orbitWords s ν).toFinset, A.coord v (Z w) := by
  have he := congrArg ((A.coord v).comp (encode s)) (msymm_eq_sum_finiteSwappedP s ν)
  rw [LinearMap.comp_apply, encode_msymm, map_sum, map_sum] at he
  rw [he]
  have hm : partitionLength μ ≤ s := by
    rw [partitionLength_eq_card]
    exact (mem_orbitWords_perm.mp hv).1
  rw [Finset.sum_eq_single_of_mem μ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩)]
  · rw [map_smul, LinearMap.comp_apply]
    change _ = _ • A.coord v (swappedWord s μ)
    rw [ha.swappedWord_coeff hv, smul_eq_mul, mul_one]
  · intro ρ _ hne
    rw [map_smul, LinearMap.comp_apply]
    change _ • A.coord v (swappedWord s ρ) = 0
    rw [ha.swappedWord_coord, ite_eq_right (fun h => hne (orbit_unique h hv)), smul_zero]

theorem conjugate_in_orbit (μ : Nat.Partition n) :
    partitionRows μ.conjugate ∈ orbitWords ((YoungDiagram.ofPartition μ).rowLen 0) μ.conjugate := by
  rw [mem_orbitWords, partitionRows_multiset]
  exact ⟨conjugate_length μ, (mem_partitionLists.mp (partitionRows_mem _)).1,
    Multiset.filter_eq_self.mpr fun _ h => (μ.conjugate.parts_pos h).ne'⟩

/-- The inverse coefficient expression before multiplying by the hook product. -/
theorem Laws.elem_P (ha : Laws q t A) (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis RationalFunction n).repr (homogeneousMacdonaldP μ) ν =
      ((orbitWords (D.rowLen 0) ν).map (fun w => coeff A (initialColumns D (wordRow w)))).sum := by
  dsimp only
  have he := ha.elem_P_coord ν (conjugate_in_orbit μ)
  rw [Nat.Partition.conjugate_conjugate] at he
  rw [he, List.sum_toFinset _ (orbitWords_nodup _ _)]
  congr 1
  apply List.map_congr_left
  intro w hw
  have hl := (mem_orbitWords.mp hw).1
  rw [initialColumns_zip hl, ← PathCount.conjugate_rows, coeff_zip _ (hl.trans (conjugate_length μ).symm)]

theorem elem_integral_scale (μ ν : Nat.Partition n) :
    (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν =
      macdonaldC μ * (elementaryBasis RationalFunction n).repr (homogeneousMacdonaldP μ) ν := by
  have he : (⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ : homogeneousSubmodule RationalFunction n) =
      macdonaldC μ • homogeneousMacdonaldP μ := by
    apply Subtype.ext
    rfl
  rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem macdonaldC_hooks (μ : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    macdonaldC μ = ∏ u ∈ D.cells, hookFactor q t D u := by
  apply Finset.prod_congr rfl
  intro u hu
  have h := Nat.sub_add_cancel (cellHeight_pos hu)
  unfold hookFactor
  rw [show diagramLeg (YoungDiagram.ofPartition μ) u + 1 =
    cellHeight (YoungDiagram.ofPartition μ) u from h]
  rfl

/-- Proposition 3.1 on actual elementary coefficients of the integral form. -/
theorem Laws.integral_reduction (ha : Laws q t A) (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν =
      macdonaldC μ *
        ((orbitWords (D.rowLen 0) ν).map (fun w => coeff A (initialColumns D (wordRow w)))).sum := by
  dsimp only
  rw [elem_integral_scale, ha.elem_P]

theorem Laws.integral_too_long (ha : Laws q t A) (μ ν : Nat.Partition n)
    (h : (YoungDiagram.ofPartition μ).rowLen 0 < ν.parts.card) :
    (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν = 0 := by
  rw [ha.integral_reduction, orbitWords_eq_nil h, List.map_nil, List.sum_nil, mul_zero]

/-- The path expansion for the actual integral form over independent q and t.
Only the relations for the word basis in Section 2.4 remain as input. -/
theorem Laws.integral_pathSum (ha : Laws q t A) (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν =
      pathSum q t D wordRow (orbitWords (D.rowLen 0) ν) := by
  dsimp only
  rw [ha.integral_reduction, macdonaldC_hooks]
  exact (ha.rules (parameter_ne_zero 0)).independent μ ν


end LeanSF.HKOYEPositivity.ASEP

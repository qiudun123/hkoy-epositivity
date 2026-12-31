module

public import Papers.HKOYEPositivity.WordDifference
public import Papers.HKOYEPositivity.WordParameter
public import Papers.HKOYEPositivity.WordShape
public import Papers.HKOYEPositivity.WordLeading

/-! # The finite Macdonald eigenvalue equation in word coordinates

Compare the shift sum at independent variables with the actual swapped
P polynomial. Its eigenvalue is indexed by a unique partition, which
restricts the support in ASEP coordinates to the required orbit.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

open CoefficientField FiniteKernel

variable {n s : ℕ} {A : WordBasis RationalFunction}

/-- The sum of sweeps with the constant and scalar of the D₀ operator. -/
noncomputable def wordD (s : ℕ) (p : Space RationalFunction) : Space RationalFunction :=
  (q⁻¹)^s • p + (1-q⁻¹) • ((q * (q⁻¹)^s) • sweepSum q 0 s (cycle t p))

/-- Eigenvalue of wordD on a word coordinate. -/
noncomputable def wordEigen (w : List ℕ) : RationalFunction :=
  (q⁻¹)^w.length + (1-q⁻¹) * (q * (q⁻¹)^w.length * spectrum q t w)

theorem Laws.wordD_coord (ha : Laws q t A) {p : Space RationalFunction}
    (hi : Invariant A s p) {w : List ℕ} (hw : w.length = s) :
    A.coord w (wordD s p) = wordEigen w * A.coord w p := by
  rw [wordD, map_add, map_smul, map_smul, map_smul, ha.spectrum_coord hi hw, wordEigen, hw]
  simp only [smul_eq_mul, add_mul, mul_assoc]

theorem Laws.wordD_block (ha : Laws q t A) {p : Space RationalFunction} (hp : InBlock n s p) :
    InBlock n s (wordD s p) :=
  (hp.smul _).add (((ha.sweepSum_inBlock (hp.cycle t) (show 0+s ≤ s by omega)).smul _).smul _)

theorem Laws.wordD_value (ha : Laws q t A) {p : Space RationalFunction} (hp : InBlock n s p)
    (hs : (decode s p).IsSymmetric) :
    value (spectralEval s) (independentNode RationalFunction) (wordD s p) =
      finiteMacdonaldDifference (Fin s) 0 (MvPolynomial.map spectralChange.toRingHom (decode s p)) := by
  rw [wordD, value_add, value_smul, value_smul,
    ha.value_difference (parameter_ne_zero 0) _ hp hs independentNode_injective,
    map_pow, map_sub, map_inv₀, map_one, spectralEval_q_inv, spectralEval_t,
    finiteMacdonaldDifference_apply, Fintype.card_fin, Finset.mul_sum]
  simp only [value, spectralEval_aeval, shift, mul_assoc]
  rfl

/-- Actual P with parameters exchanged, represented on its length summand. -/
noncomputable def swappedWord (s : ℕ) (μ : Nat.Partition n) : Space RationalFunction :=
  encode s (finiteSwappedP s μ)

theorem swappedWord_block (s : ℕ) (μ : Nat.Partition n) : InBlock n s (swappedWord s μ) :=
  encode_homogeneous (swappedP_homogeneous s μ)

theorem swappedWord_symmetric (s : ℕ) (μ : Nat.Partition n) :
    (decode s (swappedWord s μ)).IsSymmetric := by
  rw [swappedWord, decode_encode]
  exact swappedP_symmetric s μ

theorem Laws.swappedWord_invariant (ha : Laws q t A) (s : ℕ) (μ : Nat.Partition n) :
    Invariant A s (swappedWord s μ) :=
  ha.decode_symmetric_invariant (parameter_ne_zero 0) (swappedWord_block s μ) (swappedWord_symmetric s μ)

theorem Laws.swappedWord_eigen (ha : Laws q t A) (s : ℕ) (μ : Nat.Partition n) :
    wordD s (swappedWord s μ) =
      spectralChange.symm (partitionCandidateEigenvalue μ) • swappedWord s μ := by
  have hb := swappedWord_block s μ
  have he : value (spectralEval s) (independentNode RationalFunction) (wordD s (swappedWord s μ)) =
      value (spectralEval s) (independentNode RationalFunction)
        (spectralChange.symm (partitionCandidateEigenvalue μ) • swappedWord s μ) := by
    rw [ha.wordD_value hb (swappedWord_symmetric s μ), value_smul, spectralEval_apply,
      RingEquiv.apply_symm_apply, value, swappedWord, decode_encode, spectralEval_aeval,
      swappedP_difference]
  have hd := spectralEval_injective s he
  exact (encode_decode (ha.wordD_block hb).length).symm.trans
    ((congrArg (encode s) hd).trans (encode_decode (hb.smul _).length))

/-- Sorting the letters identifies the spectral value with the conventional
sum over padded rows. -/
theorem wordEigen_orbit {μ : Nat.Partition n} {w : List ℕ} (hw : w ∈ orbitWords s μ) :
    spectralChange (wordEigen w) = partitionCandidateEigenvalue μ := by
  obtain ⟨hl,hp⟩ := mem_orbitWords_perm.mp hw
  have hm : partitionLength μ ≤ s := by rw [partitionLength_eq_card]; exact hl
  let v := partitionRows μ ++ List.replicate (s - μ.parts.card) 0
  have hv : v.length = s := hp.length_eq.symm.trans (mem_orbitWords.mp hw).1
  have ho : v.Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨(mem_partitionLists.mp (partitionRows_mem μ)).2.2, ?_, ?_⟩
    · simp
    · intro a _ b hb
      rw [(List.mem_replicate.mp hb).2]
      exact Nat.zero_le _
  have hr (i : ℕ) (hi : i < v.length) : v[i]?.getD 0 = partitionPaddedRow μ i := by
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    by_cases h : i < (partitionRows μ).length
    · rw [List.getElem_append_left h]
      exact YoungDiagram.get_rowLens
    · rw [List.getElem_append_right (not_lt.mp h), List.getElem_replicate,
        partitionPaddedRow_eq_zero μ (by simpa [partitionRows, partitionLength_eq_card] using not_lt.mp h)]
  have he : wordEigen w = wordEigen v := by
    rw [wordEigen, wordEigen, hp.length_eq, spectrum_perm _ _ hp]
  rw [he, wordEigen, spectrum_descending t (show q ≠ 0 from parameter_ne_zero 0) ho, map_add, map_mul,
    map_pow, map_inv₀, spectralChange_q, inv_inv, map_sub, map_one, map_inv₀, spectralChange_q,
    inv_inv, map_sum, partitionCandidateEigenvalue_eq_sum_rows μ s hm, hv]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul, map_pow, map_pow, map_inv₀, spectralChange_q, inv_inv, spectralChange_t,
    hr i (by simpa [hv] using Finset.mem_range.mp hi)]

theorem Laws.swappedWord_support (ha : Laws q t A) (s : ℕ) (μ : Nat.Partition n) :
    (A.repr (swappedWord s μ)).support ⊆ (orbitWords s μ).toFinset := by
  intro w hw
  have hb := repr_block ha.homogeneous (swappedWord_block s μ) hw
  obtain ⟨ν,hν⟩ := block_orbit hb
  have he := ha.wordD_coord (ha.swappedWord_invariant s μ) (mem_block.mp hb).1
  rw [ha.swappedWord_eigen, map_smul, smul_eq_mul] at he
  have ha' := mul_right_cancel₀ (show A.coord w (swappedWord s μ) ≠ 0 from
    Finsupp.mem_support_iff.mp hw) he
  have h : ν = μ := partitionCandidateEigenvalue_injective n
    ((wordEigen_orbit hν).symm.trans ((congrArg spectralChange ha'.symm).trans
      (RingEquiv.apply_symm_apply _ _)))
  exact List.mem_toFinset.mpr (h ▸ hν)

theorem Laws.swappedWord_expansion (ha : Laws q t A) (s : ℕ) (μ : Nat.Partition n) :
    swappedWord s μ =
      ∑ w ∈ (orbitWords s μ).toFinset, A.coord w (swappedWord s μ) • A w := by
  have he := A.linearCombination_repr (swappedWord s μ)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (ha.swappedWord_support s μ)
    _ (by simp)] at he
  exact he.symm

theorem Laws.swappedWord_coeff (ha : Laws q t A) {μ : Nat.Partition n} {v : List ℕ}
    (hv : v ∈ orbitWords s μ) : A.coord v (swappedWord s μ) = 1 := by
  have hl : partitionLength μ ≤ s := by
    rw [partitionLength_eq_card]
    exact (mem_orbitWords_perm.mp hv).1
  let d := (partitionFiniteSym s μ hl).val.toFinsupp
  have hd : (List.ofFn d) ∈ orbitWords s μ := by
    apply (ofFn_orbit d (symExponent_degree (partitionFiniteSym s μ hl)) μ).mpr
    have he : exponentSym d (symExponent_degree (partitionFiniteSym s μ hl)) =
        partitionFiniteSym s μ hl := symExponent_injective (exponentSym_exponent _ _)
    rw [he, partitionFiniteSym_shape]
  have hp (u : List ℕ) (hu : u ∈ orbitWords s μ) : u.Perm (List.ofFn d) :=
    (mem_orbitWords_perm.mp hu).2.trans (mem_orbitWords_perm.mp hd).2.symm
  have hm : (swappedWord s μ) (List.ofFn d) = 1 :=
    (encode_apply _ d).trans (swappedP_leading μ hl)
  rw [ha.swappedWord_expansion, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem (List.ofFn d) (List.mem_toFinset.mpr hd)] at hm
  · rw [Finsupp.smul_apply, ha.orbit_leading (List.Perm.refl (List.ofFn d)),
      ite_eq_left rfl, smul_eq_mul, mul_one] at hm
    exact (ha.swappedWord_invariant s μ (mem_orbitWords.mp hv).1 (hp v hv)).trans hm
  · intro u hu hne
    rw [Finsupp.smul_apply, ha.orbit_leading (hp u (List.mem_toFinset.mp hu)),
      ite_eq_right hne, smul_zero]

/-- The swapped Macdonald polynomial is the sum of all word basis members
of its rearrangement type. No leading coefficient hypothesis is needed. -/
theorem Laws.swappedWord_orbit (ha : Laws q t A) (s : ℕ) (μ : Nat.Partition n) :
    swappedWord s μ = ∑ w ∈ (orbitWords s μ).toFinset, A w := by
  rw [ha.swappedWord_expansion]
  exact Finset.sum_congr rfl fun w hw => by
    rw [ha.swappedWord_coeff (List.mem_toFinset.mp hw), one_smul]

/-- Proposition 2.3(a), including the empty orbit when the partition is too long. -/
theorem Laws.finiteSwappedP_orbit (ha : Laws q t A) (s : ℕ) (μ : Nat.Partition n) :
    finiteSwappedP s μ = ∑ w ∈ (orbitWords s μ).toFinset, decode s (A w) := by
  have he := congrArg (decode s) (ha.swappedWord_orbit s μ)
  rwa [swappedWord, decode_encode, map_sum] at he


end LeanSF.HKOYEPositivity.ASEP

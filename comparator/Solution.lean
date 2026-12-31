module

public import HKOY.Bridge

public section

namespace HKOY.Challenge

open scoped Classical

open HKOY.Bridge

/-- Non-vacuity of the standard bases and the two pairings. -/
theorem coordinates_exist {n : ℕ} (μ : Nat.Partition n) :
    (∃! g, IsMonomial μ g) ∧ (∃! g, IsPowerProduct μ g) ∧ (∃! g, IsSchur μ g) ∧
    (∃! b, IsHall b) ∧ (∃! b, IsMacdonald b) := by
  exact ⟨monomial_existsUnique μ, powerProduct_existsUnique μ, schur_existsUnique μ,
    hall_existsUnique, macdonald_existsUnique⟩

/-- The ordinary polynomials and integral form are uniquely specified. -/
theorem macdonald_exists {n : ℕ} (μ : Nat.Partition n) :
    (∃! f : Nat.Partition n → Sym, IsPFamily f) ∧ (∃! p, IsP μ p) ∧ (∃! g, IsJ μ g) := by
  exact ⟨ordinary_existsUnique n, p_existsUnique μ, j_existsUnique μ⟩

/-- The two kinds of coordinates have unique integral polynomial lifts. -/
theorem lifts_exist {n : ℕ} (μ ν : Nat.Partition n) :
    (∃! p, ERep μ ν p) ∧ (∃! p, SRep μ ν p) := by
  exact ⟨⟨_, (eRep_iff μ ν _).mpr rfl, fun p => (eRep_iff μ ν p).mp⟩,
    ⟨_, (sRep_iff μ ν _).mpr rfl, fun p => (sRep_iff μ ν p).mp⟩⟩

/-- Evaluations exist and are unambiguous at all pairs of parameters. -/
theorem evaluations_exist {n : ℕ} (μ : Nat.Partition n) (x y : K) :
    ∃! g, IsSpecialization μ x y g := by
  exact ⟨_, (specialization_iff μ x y _).mpr rfl, fun f => (specialization_iff μ x y f).mp⟩

/-- F and the sorted shape exist for every positive exponent. -/
theorem normalized_exists {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k) :
    (∃! f, IsF μ k f) ∧ (∃! σ, Sorted μ σ k) := by
  exact ⟨⟨_, (f_iff μ k _).mpr rfl, fun f => (f_iff μ k f).mp⟩,
    ⟨_, (sorted_iff μ _ hk).mpr rfl, fun σ => (sorted_iff μ σ hk).mp⟩⟩

/-- Conjecture 1.1 and Theorem 1.2, with all parameters unrestricted. -/
theorem elementary_positivity {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (f : Sym) (hf : IsF μ k f) : ∃! w : Polynomial ℕ, natValue w = eCoeff f ν := by
  rw [(f_iff _ _ _).mp hf, eCoeff_eq]
  exact LeanSF.HKOYEPositivity.hkoy μ ν hk

/-- Corollary 1.3 in the Hall scalar product. -/
theorem wilson_positivity {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (f : Sym) (hf : IsF μ k f) :
    ∃! w : Polynomial ℕ, IsSchurCoeff f ν (natValue w) := by
  simp only [(f_iff _ _ _).mp hf, schurCoeff_iff]
  exact LeanSF.HKOYEPositivity.wilson μ ν hk

/-- Lemma 5.1, forward use of the rearrangement criterion. Equality of the multisets is expressed by a permutation. -/
theorem sorting_preserves {n k : ℕ} (μ σ : Nat.Partition n)
    (h : Rearranged μ σ k) (f g : Sym) (hf : IsF μ k f) (hg : IsF σ k g) :
    f = g := by
  obtain ⟨e,he⟩ := h
  rw [(f_iff _ _ _).mp hf, (f_iff _ _ _).mp hg,
    LeanSF.HKOYEPositivity.normalizedF_shifted q
      LeanSF.HKOYEPositivity.independent_q_ne_zero μ σ e he]

/-- Earlier draft, Proposition 7.6. General integral polynomials, without any shape restriction. -/
theorem block_criterion {n : ℕ} (p : Poly) (h : HasExpansion n p)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : Polynomial ℕ, p.eval (Polynomial.X^k) =
      (1-Polynomial.X)^n * w.map (Nat.castRingHom ℤ) := by
  exact LeanSF.HKOYEPositivity.blockExpansion_positive p ((expansion_iff p).mp h) k hk

/-- Earlier draft supplement. Implication between the two open conjectures, one pair at a time. -/
theorem blocks_imply_positive {n : ℕ} (μ ν : Nat.Partition n)
    (h : BlockPositive μ ν) (k : ℕ) (hk : 1 ≤ k) : Positive μ ν k := by
  exact (positive_iff μ ν k).mpr (((blockPositive_iff μ ν).mp h).haglund k hk)

/-- Earlier draft, Theorem 7.8, both statements, without a cutoff in k. -/
theorem through_nine {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    BlockPositive μ ν ∧ ∀ k : ℕ, 1 ≤ k → Positive μ ν k := by
  have h := (blockPositive_iff μ ν).mpr (LeanSF.HKOYEPositivity.block_through_nine hn μ ν)
  exact ⟨h, blocks_imply_positive μ ν h⟩

/-- All paths and all markings form finite sets, and the empty path occurs
at the conjugate shape. -/
theorem finite_paths {n : ℕ} (μ ν : Nat.Partition n) (k : ℕ) :
    Finite (Successful μ ν) ∧ Finite (Marked μ ν k) ∧
      ∃ p : Successful μ μ.conjugate, p.val.2 = [] := by
  exact ⟨successful_finite μ ν, marked_finite μ ν k, successful_diagonal μ⟩

/-- The step cells are distinct and have the required heights and arms. -/
theorem path_geometry {n : ℕ} {μ ν : Nat.Partition n} (p : Successful μ ν) :
    let D := YoungDiagram.ofPartition μ
    (p.val.2.map Step.cell).Nodup ∧ p.val.2.length ≤ n ∧
    ∀ e ∈ p.val.2, e.cell ∈ D ∧ pathHeight D e.cell = e.height ∧
      pathArm D e.cell = e.d ∧ e.beta ≤ e.d ∧ (e.epsilon = 0 ∨ e.epsilon = 1) := by
  obtain ⟨hd,hl,h⟩ := successful_cells p
  refine ⟨hd,hl,fun e he => ?_⟩
  obtain ⟨hc,hh,ha,hb⟩ := h e he
  refine ⟨hc,hh,ha,hb,?_⟩
  unfold Step.epsilon
  split <;> simp

/-- Theorem 1.4 in the two independent variables. -/
theorem independent_formula {n : ℕ} (μ ν : Nat.Partition n) (J : Sym) (h : IsJ μ J) :
    eCoeff J ν = pathSumIndependent μ ν q t := by
  rw [(j_iff μ J).mp h, pathSumIndependent_eq]
  exact (eCoeff_eq ⟨_, LeanSF.CoefficientField.macdonaldJ_isHomogeneous μ⟩ ν).trans
    (LeanSF.HKOYEPositivity.elementary_pathSum μ ν)

/-- Theorem 5.4 using a sorted shape specified up to a permutation. -/
theorem positive_formula {n k : ℕ} (μ ν σ : Nat.Partition n) (hk : 1 ≤ k)
    (hs : Sorted μ σ k) (f : Sym) (hf : IsF μ k f) :
    eCoeff f ν = pathSumPositive σ ν k q := by
  rw [(sorted_iff μ σ hk).mp hs, (f_iff μ k f).mp hf, eCoeff_eq, pathSumPositive_eq]
  exact LeanSF.HKOYEPositivity.normalizedF_paths q
    LeanSF.HKOYEPositivity.independent_q_ne_zero
    LeanSF.HKOYEPositivity.independent_q_ne_one μ ν hk

/-- Corollary 5.5 for every coefficient of the natural polynomial. -/
theorem marked_formula {n k : ℕ} (μ ν σ : Nat.Partition n) (hk : 1 ≤ k)
    (hs : Sorted μ σ k) (f : Sym) (hf : IsF μ k f) (w : Polynomial ℕ)
    (hw : natValue w = eCoeff f ν) (j : ℕ) :
    w.coeff j = markedCount σ ν k j := by
  rw [(sorted_iff μ σ hk).mp hs, markedCount_eq]
  rw [(f_iff μ k f).mp hf, eCoeff_eq] at hw
  exact LeanSF.HKOYEPositivity.normalizedF_marks μ ν hk hw j

/-- Remark 5.7 includes the existence of the real limit. -/
theorem jack_formula {n : ℕ} (μ ν : Nat.Partition n) (a : ℝ) :
    IsJack μ ν a (pathSumJack μ ν a) ∧ ∃! L, IsJack μ ν a L := by
  refine ⟨(jack_iff _ _ _ _).mpr ?_, _, (jack_iff _ _ _ _).mpr rfl,
    fun L => (jack_iff _ _ _ L).mp⟩
  rw [pathSumJack_eq, LeanSF.HKOYEPositivity.jackJ_coeff]

/-- Corollary 5.6 and the signed expression in Remark 5.7 give the same limit. -/
theorem negative_limit {n k : ℕ} (μ ν σ : Nat.Partition n) (hk : 1 ≤ k)
    (hs : Sorted μ σ k) :
    IsHat μ ν k (markedTotal σ ν k : ℝ) ∧
    IsHat μ ν k (pathSumSigned μ ν k ℝ) ∧
    IsHat μ ν k ((k : ℝ)^n * pathSumJack μ ν (-1 / (k : ℝ))) ∧
    ∃! L, IsHat μ ν k L := by
  refine ⟨(hat_iff _ _ hk _).mpr ?_, (hat_iff _ _ hk _).mpr ?_,
    (hat_iff _ _ hk _).mpr ?_, _, (hat_iff _ _ hk _).mpr rfl,
    fun L => (hat_iff _ _ hk L).mp⟩
  · rw [(sorted_iff μ σ hk).mp hs, markedTotal_eq, LeanSF.HKOYEPositivity.jackHat_coeff μ ν hk]
  · rw [pathSumSigned_eq, LeanSF.HKOYEPositivity.jackHat_signed μ ν hk]
  · rw [pathSumJack_eq, LeanSF.HKOYEPositivity.jackHat_scale μ hk, map_smul,
      Finsupp.smul_apply, smul_eq_mul, LeanSF.HKOYEPositivity.jackJ_coeff]

/-- The two families and the row expansion in the earlier draft’s Proposition 7.7. -/
theorem all_degree_blocks {n : ℕ} (μ : Nat.Partition n) :
    BlockPositive μ μ ∧ BlockPositive μ (Nat.Partition.indiscrete n).conjugate ∧
      BlockPositive (Nat.Partition.indiscrete n) μ := by
  exact ⟨(blockPositive_iff _ _).mpr (LeanSF.HKOYEPositivity.BlockCase.diagonal μ),
    (blockPositive_iff _ _).mpr (LeanSF.HKOYEPositivity.BlockCase.column μ),
    (blockPositive_iff _ _).mpr (LeanSF.HKOYEPositivity.BlockCase.row μ)⟩

/-- The positive-power statement cannot be extended to arbitrary real exponents. -/
theorem real_counterexample :
    ∃ p, SRep (Nat.Partition.indiscrete 3) (Nat.Partition.indiscrete 3).conjugate p ∧
    ∀ x k : ℝ, 0 < x → x < 1 → 1 < k → k < 2 →
      0 < (1-x)^3 ∧ evalAt x (x^k) p / (1-x)^3 < 0 := by
  obtain ⟨p,he,h⟩ := LeanSF.HKOYEPositivity.real_exponent_obstruction
  exact ⟨p, ⟨_,(j_iff _ _).mpr rfl,(schurCoeff_iff _ _ _).mpr he⟩,h⟩

/-- The number of nonzero coefficients over the independent field. -/
theorem nonzero_pairs :
    (∑ i ∈ Finset.range 8, countPairs (n := i+2) Nonzero) = 900 := by
  have h (n : ℕ) : @Nonzero n = @LeanSF.HKOYEPositivity.NonzeroSchur n :=
    funext fun μ => funext fun ν => propext (nonzero_iff μ ν)
  simp only [h]
  exact LeanSF.HKOYEPositivity.nonzero_count

/-- Through degree five every pair admits the prescribed leg multiplicities. -/
theorem fixed_through_five {n : ℕ} (hn : n ≤ 5) (μ ν : Nat.Partition n) :
    FixedLegs μ ν := by
  exact (fixed_iff μ ν).mpr (LeanSF.HKOYEPositivity.fixedCase_through_five hn μ ν)

/-- Exact support counts in degree six. -/
theorem fixed_counts :
    countPairs (n := 6) Nonzero = 64 ∧
    countPairs (n := 6) (fun μ ν => Nonzero μ ν ∧ FixedLegs μ ν) = 62 := by
  have h : @Nonzero 6 = @LeanSF.HKOYEPositivity.NonzeroSchur 6 :=
    funext fun μ => funext fun ν => propext (nonzero_iff μ ν)
  simp only [h, fixed_iff]
  exact LeanSF.HKOYEPositivity.fixedCase_count

/-- The two exceptions in the earlier draft’s Remark 7.10, for unrestricted integer shifts. -/
theorem fixed_exceptions (μ ν : Nat.Partition 6) :
    FixedLegs μ ν ↔ ¬ ((μ = Nat.Partition.ofSums 6 ([4,2] : List ℕ) rfl ∧
      ν = Nat.Partition.ofSums 6 ([2,2,2] : List ℕ) rfl) ∨
      (μ = Nat.Partition.ofSums 6 ([3,2,1] : List ℕ) rfl ∧
        ν = Nat.Partition.ofSums 6 ([2,2,1,1] : List ℕ) rfl)) := by
  exact (fixed_iff μ ν).trans (LeanSF.HKOYEPositivity.Six.fixed_six_iff μ ν)

/-- Adjoining an equal full column preserves a block expansion. -/
theorem add_column {n N : ℕ} (μ ν : Nat.Partition n)
    (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ N)
    (hν : (YoungDiagram.ofPartition ν).colLen 0 ≤ N) (h : BlockPositive μ ν) :
    ∃ ρ τ : Nat.Partition (n+N),
      (YoungDiagram.ofPartition ρ).colLen 0 = N ∧ (YoungDiagram.ofPartition τ).colLen 0 = N ∧
      (∀ i : Fin N, (YoungDiagram.ofPartition ρ).rowLen i =
        (YoungDiagram.ofPartition μ).rowLen i + 1) ∧
      (∀ i : Fin N, (YoungDiagram.ofPartition τ).rowLen i =
        (YoungDiagram.ofPartition ν).rowLen i + 1) ∧ BlockPositive ρ τ := by
  exact ⟨_,_,LeanSF.CoefficientField.partitionColumnShift_length N μ hμ,
    LeanSF.CoefficientField.partitionColumnShift_length N ν hν,
    LeanSF.CoefficientField.partitionColumnShift_row N μ hμ,
    LeanSF.CoefficientField.partitionColumnShift_row N ν hν,
    (blockPositive_iff _ _).mpr (((blockPositive_iff μ ν).mp h).addColumn N hμ hν)⟩

/-- The sorted shape has the required row gaps and strict cell inequality. -/
theorem sorted_geometry {n k : ℕ} (μ σ : Nat.Partition n) (hk : 1 ≤ k) (hs : Sorted μ σ k) :
    let D := YoungDiagram.ofPartition σ
    (∀ i, D.rowLen i ≤ D.rowLen (i+1) + k) ∧
      ∀ u ∈ D, pathArm D u < k * pathHeight D u := by
  rw [(sorted_iff μ σ hk).mp hs]
  exact ⟨LeanSF.HKOYEPositivity.sigma_gap μ hk, LeanSF.HKOYEPositivity.sigma_arm_lt μ hk⟩

/-- Evaluating the sum of products at one counts all choices of labels. -/
theorem count_at_one {n : ℕ} (σ ν : Nat.Partition n) (k : ℕ) :
    pathSumPositive σ ν k (1 : ℕ) = markedTotal σ ν k := by
  exact markedTotal_at_one σ ν k

/-- Hook coordinates are positive in every degree. -/
theorem hook_positive {n : ℕ} (μ ν : Nat.Partition n)
    (h : 0 < (YoungDiagram.ofPartition ν).colLen 0 ∧
      ∀ i : Fin ((YoungDiagram.ofPartition ν).colLen 0), 0 < i.val →
        (YoungDiagram.ofPartition ν).rowLen i = 1)
    (k : ℕ) (hk : 1 ≤ k) : Positive μ ν k := by
  exact (positive_iff μ ν k).mpr (LeanSF.HKOYEPositivity.HaglundCase.hook μ ν h k hk)

/-- Width at most two suffices for block positivity. -/
theorem two_columns {n : ℕ} (μ ν : Nat.Partition n)
    (h : (YoungDiagram.ofPartition μ.conjugate).colLen 0 ≤ 2) :
    BlockPositive μ ν := by
  exact (blockPositive_iff μ ν).mpr (LeanSF.HKOYEPositivity.BlockCase.two_columns μ ν h)

/-- Either unit coefficient in the elementary-to-Schur transition matrix
gives a block expansion, in the two orientations of the Kostka criterion. -/
theorem multiplicity_one {n : ℕ} (μ ν : Nat.Partition n)
    (h : IsSchurCoeff (eVector ν) μ.conjugate 1 ∨
         IsSchurCoeff (eVector μ.conjugate) ν 1) :
    BlockPositive μ ν := by
  apply (blockPositive_iff μ ν).mpr
  simp only [schurCoeff_iff, eVector_eq, LeanSF.HKOYEPositivity.hall_elementary_schur,
    Nat.Partition.conjugate_conjugate] at h
  rcases h with h|h
  · apply LeanSF.HKOYEPositivity.BlockCase.kostka_one
    exact_mod_cast h.symm
  · apply LeanSF.HKOYEPositivity.BlockCase.kostka_dual_one
    exact_mod_cast h.symm

/-- The power and alphabet prescriptions determine the modified form uniquely. -/
theorem modified_exists {n : ℕ} (μ : Nat.Partition n) :
    (∀ d : ℕ, 0 < d → ∃! p, IsPower d p) ∧ (∃! U, IsDifferenceMap U) ∧
    (∃! f, IsModified μ f) ∧ (∃! U, IsDiagramReader μ U) := by
  refine ⟨?_,⟨_,(difference_iff _).mpr rfl,fun U => (difference_iff U).mp⟩,
    ⟨_,(modified_iff μ _).mpr rfl,fun f => (modified_iff μ f).mp⟩,
    ⟨_,(diagramReader_iff μ _).mpr rfl,fun U => (diagramReader_iff μ U).mp⟩⟩
  intro d hd
  exact ⟨_,(power_iff ⟨d,hd⟩ _).mpr rfl,fun p => (power_iff ⟨d,hd⟩ p).mp⟩

/-- The prefixed partition exists at every size tested by the interpolation statement. -/
theorem augmented_exists {n r : ℕ} (δ : Nat.Partition r)
    (hn : r + (YoungDiagram.ofPartition δ).rowLen 0 ≤ n) :
    ∃! τ : Nat.Partition n, IsAugmented δ τ := by
  exact ⟨_,augmented_rows δ hn,fun τ => (augmented_iff δ hn τ).mp⟩

/-- Theorem 2.2, including uniqueness, the degree bound, and Laurent integrality. -/
theorem stable_schur {r : ℕ} (δ : Nat.Partition r) : ∃! g, Interpolates δ g := by
  exact interpolant_unique δ

/-- A reduced balanced array admits a split, even if there is no exchange. -/
theorem splitting_step (W : TwoRows) (hb : (W.map Prod.fst).sum = (W.map Prod.snd).sum)
    (hl : ∀ w ∈ W, 0 < w.2) (hz : ∃ h, (0,h) ∈ W) :
    ∃ e : Step, e.start = W ∧ e.Allowed ∧ e.amount = 1 ∧ 2 ≤ e.target.1 := by
  exact split_exists W hb hl hz

/-- Steps in the same row select cells from right to left. -/
theorem path_order {n : ℕ} {μ ν : Nat.Partition n} (p : Successful μ ν) :
    (p.val.2.map Step.cell).Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 < a.2)) := by
  exact cells_ordered p

/-- Both directions of Lemma 5.1 for the independently characterized specializations. -/
theorem shifted_criterion {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (f g : Sym) (hf : IsF μ k f) (hg : IsF ν k g) : f = g ↔ Rearranged μ ν k := by
  rw [(f_iff _ _ _).mp hf,(f_iff _ _ _).mp hg,eq_comm,← Subtype.ext_iff]
  exact LeanSF.HKOYEPositivity.normalizedF_eq_iff_shifted ν μ hk

/-- Lemma 5.3 for every diagram, including the empty diagram. -/
theorem row_gap_criterion (D : YoungDiagram) (k : ℕ) :
    (∀ i, D.rowLen i ≤ D.rowLen (i+1) + k) ↔
    ∀ u ∈ D, pathArm D u < k * pathHeight D u := by
  exact LeanSF.HKOYEPositivity.row_gap_iff_arm_lt D k

/-- The exact product and the count in Corollary 5.6. -/
theorem sorted_jack_formula {n k : ℕ} (μ ν σ : Nat.Partition n) (hk : 1 ≤ k)
    (hs : Sorted μ σ k) :
    IsHat μ ν k (sortedJackSum σ ν k : ℝ) ∧ sortedJackSum σ ν k = markedTotal σ ν k := by
  rw [sortedJackSum_eq,count_at_one]
  exact ⟨(negative_limit μ ν σ hk hs).1,rfl⟩

/-- Section 6. The functional equation, coefficient symmetry and support bound. -/
theorem palindromic {n k : ℕ} (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (f : Sym) (hf : IsF μ k f) (w : Polynomial ℕ) (hw : natValue w = eCoeff f ν) :
    Centered w (spanDegree μ k) ∧
      (∀ j ≤ spanDegree μ k, w.coeff j = w.coeff (spanDegree μ k - j)) ∧
      (∀ j, spanDegree μ k < j → w.coeff j = 0) := by
  rw [witness_eq μ ν hk f hf w hw]
  exact ⟨LeanSF.HKOYEPositivity.positiveElementary_inverse μ ν hk LeanSF.CoefficientField.q
    LeanSF.HKOYEPositivity.independent_q_ne_zero LeanSF.HKOYEPositivity.independent_q_ne_one,
    LeanSF.HKOYEPositivity.positiveElementary_reciprocal μ ν hk,
    LeanSF.HKOYEPositivity.positiveElementary_zero_above μ ν hk⟩

/-- Section 6. Weak unimodality in every reported degree and exponent. -/
theorem small_unimodal {n k : ℕ} (hn : n ≤ 11) (μ ν : Nat.Partition n)
    (hk : 1 ≤ k) (hk' : k ≤ 5) (f : Sym) (hf : IsF μ k f)
    (w : Polynomial ℕ) (hw : natValue w = eCoeff f ν) : Unimodal w := by
  rw [witness_eq μ ν hk f hf w hw]
  exact LeanSF.HKOYEPositivity.positiveElementary_unimodal hn μ ν hk hk'

/-- Section 6. Two distinct summands in the same positive expansion have different centers. -/
theorem different_centers :
    let μ := Nat.Partition.ofSums 2 ([2] : List ℕ) rfl
    let D := YoungDiagram.ofPartition μ
    Sorted μ μ 2 ∧ ∃ p r : Successful μ μ, p ≠ r ∧
      (∀ d, Centered (positiveProduct D 2 Polynomial.X p.val.2) d ↔ d = 5) ∧
      (∀ d, Centered (positiveProduct D 2 Polynomial.X r.val.2) d ↔ d = 1) := by
  dsimp only
  have hs := LeanSF.HKOYEPositivity.PathExamples.sigma2_of_two_le (k := 2) le_rfl
  have h := LeanSF.HKOYEPositivity.PathExamples.two_different_centers
  dsimp only at h
  rw [hs] at h
  obtain ⟨a,ha,b,hb,ca,cb⟩ := h
  obtain ⟨p,rfl⟩ := summand_witness ha
  obtain ⟨r,rfl⟩ := summand_witness hb
  refine ⟨(sorted_iff _ _ (by decide : 1 ≤ 2)).mpr hs.symm,p,r,?_,ca,cb⟩
  intro hpr
  subst r
  have : (5 : ℕ) = 1 := (cb 5).mp ((ca 5).mpr rfl)
  contradiction

/-- Section 6. The elementary expansion at a positive power of q has signed terms. -/
theorem positive_power_formula {n : ℕ} (μ ν : Nat.Partition n) (k : ℕ)
    (J : Sym) (h : IsSpecialization μ q (q^k) J) :
    eCoeff J ν / (1-q)^n = positivePowerSum μ ν k := by
  rw [(specialization_iff _ _ _ _).mp h,positivePowerSum_eq]
  exact (congrArg (· / (1-q)^n)
    (eCoeff_eq ⟨_,LeanSF.HKOYEPositivity.macdonaldJAt_homogeneous μ q (q^k)⟩ ν)).trans
      (LeanSF.HKOYEPositivity.signedElementary_quotient μ ν k)

/-- Section 6. The two-box diagonal gives a negative q-integer for every positive k. -/
theorem positive_power_negative {k : ℕ} (hk : 1 ≤ k) :
    let μ := Nat.Partition.ofSums 2 ([2] : List ℕ) rfl
    ∀ J, IsSpecialization μ q (q^k) J →
      eCoeff J μ / (1-q)^2 = -(∑ j ∈ Finset.range (2*k),q^j) ∧
      ¬ ∃ w : Polynomial ℕ, natValue w = eCoeff J μ / (1-q)^2 := by
  intro μ J h
  rw [positive_power_formula μ μ k J h,positivePowerSum_eq]
  exact ⟨(LeanSF.HKOYEPositivity.signedElementary_quotient μ μ k).symm.trans
    (LeanSF.HKOYEPositivity.signedElementary_two k),
    LeanSF.HKOYEPositivity.signedElementary_two_not_natural hk⟩

end HKOY.Challenge

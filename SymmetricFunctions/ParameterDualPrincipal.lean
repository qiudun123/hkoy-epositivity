module

public import SymmetricFunctions.ModifiedOneMinus
public import SymmetricFunctions.ModifiedMacdonaldPieriSupport
import all SymmetricFunctions.ParameterDualMacdonald
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Geometric specialization of the dual modified Macdonald basis -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- Distinct diagram positions give distinct monomials over the independent
rational-function parameters, even when one or both exponents vanish. -/
theorem cellParameterWeight_injective : Function.Injective cellParameterWeight := by
  intro c d h
  rw [← polynomialEmbedding_cellParameterMonomial,
      ← polynomialEmbedding_cellParameterMonomial] at h
  have he := polynomialEmbedding_injective h
  by_contra hne
  have hm := congrArg
    (fun p : ParameterPolynomial => p.coeff (cellParameterExponent c)) he
  simp [cellParameterMonomial, MvPolynomial.coeff_monomial, Ne.symm hne,
    cellParameterExponent_injective.eq_iff] at hm

/-- Evaluation at N geometric variables of ratio t⁻¹. -/
noncomputable def inverseGeometricPoint (N : ℕ) : Fin N → RationalFunction :=
  fun i => t⁻¹ ^ (i : ℕ)

/-- Multiplication of the alphabet by 1-t followed by the omega involution
reduces this geometric evaluation to that on a single virtual difference. -/
theorem inverseGeometricPoint_parameterCompleteCoordinates (N : ℕ) (f : Symmetric) :
    MvPolynomial.aeval (inverseGeometricPoint N)
        (specialize RationalFunction N (parameterCompleteCoordinates 1 f)).val
      = oneMinusLetter RationalFunction (t⁻¹ ^ N) (degreeScale RationalFunction (-t) f) := by
  let ev := (MvPolynomial.aeval (inverseGeometricPoint N)).comp
    ((MvPolynomial.symmetricSubalgebra (Fin N) RationalFunction).val.comp
      (specialize RationalFunction N))
  suffices h : ev.comp (parameterCompleteCoordinates 1).toAlgHom =
      (oneMinusLetter RationalFunction (t⁻¹ ^ N)).comp (degreeScale RationalFunction (-t)) from
    DFunLike.congr_fun h f
  apply power_algHom_ext
  intro k
  rw [AlgHom.comp_apply, AlgHom.comp_apply (oneMinusLetter _ _), AlgEquiv.coe_toAlgHom,
    parameterCompleteCoordinates_apply, oneMinusParameter_powerSum, map_smul,
    omega_powerSum, degreeScale_eq_powerScale, powerScale_powerSum,
    map_smul, map_smul, map_smul, oneMinusLetter_powerSum]
  simp only [ev, AlgHom.comp_apply, Subalgebra.val_apply, specialize_powerSum,
    MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X,
    inverseGeometricPoint, smul_eq_mul]
  have hsum : ∑ i : Fin N, (t⁻¹ ^ (i : ℕ)) ^ (k : ℕ) =
      ∑ i ∈ Finset.range N, (t⁻¹ ^ (k : ℕ)) ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => pow_right_comm _ _ _)
  have ht : t ≠ 0 := parameter_ne_zero 1
  have hh : (1 - parameter 1 ^ (k : ℕ)) * (-1) ^ ((k : ℕ) - 1) =
      (-t) ^ (k : ℕ) * (1 - t⁻¹ ^ (k : ℕ)) := by
    change (1 - t ^ (k : ℕ)) * _ = _
    rw [neg_pow t, inv_pow, mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero _ ht)]
    have he : (k : ℕ) - 1 + 1 = (k : ℕ) := Nat.sub_add_cancel k.property
    conv => rhs; lhs; rw [← he, pow_succ]
    ring
  rw [hsum, ← mul_assoc, hh, mul_assoc, mul_comm (1 - _), geom_sum_mul_neg, pow_right_comm t⁻¹]

/-- Principal specialization before inverting the t-parameter. -/
theorem parameterDualMacdonald_principal (N : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    MvPolynomial.aeval (inverseGeometricPoint N)
        (homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ))
      = (-t) ^ n * ∏ c ∈ (YoungDiagram.ofPartition μ).cells,
          (1 - (t⁻¹ ^ N) * cellParameterWeight c) := by
  change MvPolynomial.aeval _ (specialize RationalFunction N
    (parameterDualMacdonaldBasis 0 n μ).val).val = _
  rw [parameterDualMacdonaldBasis_coe]
  change MvPolynomial.aeval _ (specialize RationalFunction N
    (parameterCompleteCoordinates 1 (modifiedMacdonald μ))).val = _
  rw [inverseGeometricPoint_parameterCompleteCoordinates,
    degreeScale_of_isHomogeneous _ _ (modifiedMacdonald_isHomogeneous μ), map_smul,
    smul_eq_mul, oneMinusLetter_modifiedMacdonald]

/-- The geometric product cannot vanish when all nonempty rows fit. -/
theorem principal_product_ne_zero (N : ℕ) (D : YoungDiagram) (hD : D.colLen 0 ≤ N) :
    (∏ c ∈ D.cells, (1 - (t⁻¹ ^ N) * cellParameterWeight c)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr ?_
  have hlt : c.1 < N := (YoungDiagram.mem_iff_lt_colLen.mp
    (D.up_left_mem (le_refl _) (Nat.zero_le _) hc)).trans_le hD
  rw [inv_pow]
  intro he
  have h : cellParameterWeight (N,0) = cellParameterWeight c := by
    change q^0 * t^N = _
    rw [pow_zero, one_mul]
    have he' := congrArg (fun z => t^N * z) he
    simpa only [mul_one, ← mul_assoc, mul_inv_cancel₀
      (pow_ne_zero N (show t ≠ 0 from parameter_ne_zero 1)), one_mul] using he'
  exact hlt.ne (congrArg Prod.fst (cellParameterWeight_injective h)).symm

/-- Split an arbitrary product over the diagram by padded rows. -/
theorem prod_diagram_rows {M : Type*} [CommMonoid M] (D : YoungDiagram)
    (N : ℕ) (hN : D.colLen 0 ≤ N) (f : ℕ × ℕ → M) :
    ∏ c ∈ D.cells, f c =
      ∏ i ∈ Finset.range N, ∏ j ∈ Finset.range (D.rowLen i), f (i,j) := by
  have hf : ∀ c ∈ D.cells, c.1 ∈ Finset.range N := by
    intro c hc
    have hc0 : (c.1, 0) ∈ D := D.up_left_mem (le_refl _) (Nat.zero_le _) hc
    exact Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hc0).trans_le hN)
  rw [← Finset.prod_fiberwise_of_maps_to hf f]
  apply Finset.prod_congr rfl
  intro i _
  change (∏ c ∈ D.row i, f c) = _
  rw [YoungDiagram.row_eq_prod]
  simp only [Finset.prod_product, Finset.prod_singleton]

/-- In padded variables the distinguished exponent is the row sequence. -/
theorem partitionFiniteSym_exponent (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (i : Fin N) :
    (partitionFiniteSym N μ hμ).val.toFinsupp i = partitionPaddedRow μ i := by
  simp only [Multiset.toFinsupp_apply, partitionFiniteSym, Sym.val_eq_coe, Sym.coe_map]
  change Multiset.count i ((partitionRowSym μ).val.map (Fin.castLE hμ)) = _
  by_cases hi : i.val < partitionLength μ
  · let j : Fin (partitionLength μ) := ⟨i.val,hi⟩
    change Multiset.count (Fin.castLE hμ j)
      ((partitionRowExponent μ).toMultiset.map (Fin.castLE hμ)) = _
    rw [Multiset.count_map_eq_count' _ _ (by
      intro a b hab
      exact Fin.ext (congrArg (fun k : Fin N => k.val) hab)), Finsupp.count_toMultiset, partitionRowExponent_apply]
    rfl
  · rw [partitionPaddedRow_eq_zero μ (not_lt.mp hi)]
    apply Multiset.count_eq_zero.mpr
    intro h
    obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp h
    exact hi (by rw [← hj]; exact j.isLt)

/-- Multiplying by a full column shifts every padded exponent up by one. -/
theorem partitionFiniteSym_column (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    (partitionFiniteSym N (partitionColumnShift N μ hμ)
        (by rw [partitionColumnShift_length])).val.toFinsupp =
      (∑ j : Fin N, Finsupp.single j 1) + (partitionFiniteSym N μ hμ).val.toFinsupp := by
  ext i
  rw [partitionFiniteSym_exponent, partitionColumnShift_row, Finsupp.add_apply,
    partitionFiniteSym_exponent, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, add_comm]

/-- The unnormalized leading coefficient in the ordinary monomial basis. -/
noncomputable def parameterDualLeading {n : ℕ} (μ : Nat.Partition n) : RationalFunction :=
  (monomialBasis RationalFunction n).repr (parameterDualMacdonaldBasis 0 n μ) μ

/-- The proportionality factor from the finite eigenline is also the
ratio of the genuine leading monomial coefficients. -/
theorem parameterDualLeading_fullColumn (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (c : RationalFunction)
    (hc : (∏ j : Fin N, MvPolynomial.X j) *
          homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ) =
        c • homogeneousPolynomialSpecialize RationalFunction N (n + N)
          (parameterDualMacdonaldBasis 0 (n + N) (partitionColumnShift N μ hμ))) :
    parameterDualLeading μ = c * parameterDualLeading (partitionColumnShift N μ hμ) := by
  have hm := congrArg (fun p : MvPolynomial (Fin N) RationalFunction =>
    p.coeff (partitionFiniteSym N (partitionColumnShift N μ hμ)
      (by rw [partitionColumnShift_length])).val.toFinsupp) hc
  rw [MvPolynomial.coeff_smul, homogeneousPolynomialSpecialize_coeff_shape, smul_eq_mul,
      partitionFiniteSym_column] at hm
  have hm' : (∏ j : Fin N, MvPolynomial.X j : MvPolynomial (Fin N) RationalFunction) =
      MvPolynomial.monomial (∑ j : Fin N, Finsupp.single j 1) 1 :=
    (MvPolynomial.monomial_sum_one _ (fun j => Finsupp.single j 1)).symm
  rw [hm', MvPolynomial.coeff_monomial_mul, one_mul,
    homogeneousPolynomialSpecialize_coeff_shape] at hm
  exact hm

/-- A full column adds exactly one factor at the end of each padded row
in the principal evaluation. -/
theorem parameterDualMacdonald_principal_column (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    MvPolynomial.aeval (inverseGeometricPoint N)
        (homogeneousPolynomialSpecialize RationalFunction N (n + N)
          (parameterDualMacdonaldBasis 0 (n + N) (partitionColumnShift N μ hμ))) =
      (∏ i : Fin N, inverseGeometricPoint N i) *
      (∏ i ∈ Finset.range N, (q ^ partitionPaddedRow μ i - t^(N-i))) *
      MvPolynomial.aeval (inverseGeometricPoint N)
        (homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ)) := by
  have hs := partitionColumnShift_length N μ hμ
  rw [parameterDualMacdonald_principal, parameterDualMacdonald_principal,
    prod_diagram_rows _ N hs.le, prod_diagram_rows _ N hμ, pow_add]
  have hcol : (-t) ^ N * (∏ i ∈ Finset.range N, ∏ j ∈ Finset.range
        (partitionPaddedRow (partitionColumnShift N μ hμ) i),
        (1 - t⁻¹ ^ N * cellParameterWeight (i, j))) =
      (∏ i : Fin N, inverseGeometricPoint N i) *
      (∏ i ∈ Finset.range N, (q ^ partitionPaddedRow μ i - t^(N-i))) *
      (∏ i ∈ Finset.range N, ∏ j ∈ Finset.range (partitionPaddedRow μ i),
        (1 - t⁻¹ ^ N * cellParameterWeight (i, j))) := by
    have hN : (-t)^N = ∏ _i ∈ Finset.range N, -t := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hN, ← Finset.prod_mul_distrib]
    unfold inverseGeometricPoint
    rw [Fin.prod_univ_eq_prod_range (fun i => t⁻¹ ^ i),
      ← Finset.prod_range_reflect (fun i => t⁻¹ ^ i),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i hi
    rw [show partitionPaddedRow (partitionColumnShift N μ hμ) i = partitionPaddedRow μ i + 1 from
      partitionColumnShift_row N μ hμ ⟨i,Finset.mem_range.mp hi⟩, Finset.prod_range_succ]
    have ht : t ≠ 0 := parameter_ne_zero 1
    have he : -t * (1 - t⁻¹ ^ N * cellParameterWeight (i, partitionPaddedRow μ i)) =
         t⁻¹ ^ (N-1-i) * (q ^ partitionPaddedRow μ i - t^(N-i)) := by
      have hi' := Finset.mem_range.mp hi
      apply mul_left_cancel₀ (pow_ne_zero N ht)
      have hid : t^N * t⁻¹ ^ (N-1-i) = t^(i+1) := by
        rw [inv_pow, ← pow_sub₀ t ht (show N-1-i ≤ N by omega), show N-(N-1-i) = i+1 by omega]
      rw [← mul_assoc (t^N) (t⁻¹ ^ (N-1-i)), hid, mul_sub (t^(i+1)), ← pow_add,
        show i + 1 + (N-i) = N+1 by omega, pow_succ, pow_succ, cellParameterWeight,
        mul_sub (-t), mul_sub (t^N), mul_one, ← mul_assoc (-t), ← mul_assoc (t^N) (-t * _),
        ← mul_assoc (t^N) (-t) (t⁻¹ ^ N), mul_right_comm (t^N) (-t) (t⁻¹ ^ N), inv_pow, mul_inv_cancel₀ (pow_ne_zero N ht)]
      ring
    rw [mul_comm _ (1 - _), ← mul_assoc, he]
  unfold partitionPaddedRow at hcol ⊢
  rw [mul_assoc, hcol, mul_left_comm]

/-- Unnormalized P leading coefficients obey the exact full-column
recurrence, with no choice of eigenvector scalars left. -/
theorem parameterDualLeading_column (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    parameterDualLeading (partitionColumnShift N μ hμ) =
      (∏ i ∈ Finset.range N, (q ^ partitionPaddedRow μ i - t^(N-i))) *
        parameterDualLeading μ := by
  obtain ⟨c, _, hc⟩ := finite_parameterDualMacdonald_fullColumn N n μ hμ
  have hlead := parameterDualLeading_fullColumn N μ hμ c hc
  have hev := congrArg (MvPolynomial.aeval (inverseGeometricPoint N)) hc
  rw [map_mul, map_smul, smul_eq_mul, map_prod, parameterDualMacdonald_principal_column] at hev
  simp only [MvPolynomial.aeval_X, parameterDualMacdonald_principal] at hev
  have ht : t ≠ 0 := parameter_ne_zero 1
  have hpt : (∏ i : Fin N, inverseGeometricPoint N i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (inv_ne_zero ht)
  have he := mul_right_cancel₀
    (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr ht)) (principal_product_ne_zero N _ hμ))
    (show _ = _ from hev.trans (mul_assoc c _ _).symm)
  rw [mul_left_comm c] at he
  have he' := mul_left_cancel₀ hpt (he.symm.trans (mul_one _).symm)
  rw [hlead, ← mul_assoc, mul_comm _ c, he', one_mul]

end LeanSF.CoefficientField

namespace LeanSF

/-- Number of cells strictly to the right in the same row. -/
def diagramArm (D : YoungDiagram) (c : ℕ × ℕ) : ℕ := D.rowLen c.1 - c.2 - 1

/-- Number of cells strictly above in the same column (French convention). -/
def diagramLeg (D : YoungDiagram) (c : ℕ × ℕ) : ℕ := D.colLen c.2 - c.1 - 1

namespace CoefficientField

open SymmetricFunction

/-- After prefixing the complete first column, the old column lengths
are unchanged from the second column onward. -/
theorem partitionColumnShift_colLen (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (j : ℕ) :
    (YoungDiagram.ofPartition (partitionColumnShift N μ hμ)).colLen (j+1) =
      (YoungDiagram.ofPartition μ).colLen j := by
  have extLen {a b : ℕ} (h : ∀ i, i < a ↔ i < b) : a = b := by
    have h₁ := h a
    have h₂ := h b
    omega
  apply extLen
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  change j+1 < partitionPaddedRow (partitionColumnShift N μ hμ) i ↔
    j < partitionPaddedRow μ i
  by_cases hi : i < N
  · rw [show partitionPaddedRow (partitionColumnShift N μ hμ) i = partitionPaddedRow μ i + 1 from
      partitionColumnShift_row N μ hμ ⟨i,hi⟩]
    exact Nat.succ_lt_succ_iff
  · rw [partitionPaddedRow_eq_zero _ (by rw [partitionColumnShift_length]; omega),
      partitionPaddedRow_eq_zero μ (by omega)]
    omega

/-- A product of arm-leg factors gains exactly the first-column factors,
with all later cells translated by one step along each row. -/
theorem partitionColumnShift_arm_leg_product {M : Type*} [CommMonoid M] (F : ℕ → ℕ → M)
    (N : ℕ) {n : ℕ} (μ : Nat.Partition n) (hμ : partitionLength μ ≤ N) :
    let D := YoungDiagram.ofPartition μ
    let E := YoungDiagram.ofPartition (partitionColumnShift N μ hμ)
    ∏ c ∈ E.cells, F (diagramArm E c) (diagramLeg E c) =
      (∏ i ∈ Finset.range N, F (partitionPaddedRow μ i) (N-i-1)) *
      (∏ c ∈ D.cells, F (diagramArm D c) (diagramLeg D c)) := by
  intro D E
  have hE : E.colLen 0 = N := partitionColumnShift_length N μ hμ
  rw [prod_diagram_rows _ N hE.le, prod_diagram_rows _ N hμ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i hi
  have hr : E.rowLen i = D.rowLen i + 1 := partitionColumnShift_row N μ hμ ⟨i,Finset.mem_range.mp hi⟩
  rw [hr, Finset.prod_range_succ', mul_comm]
  simp only [diagramArm, diagramLeg, hr, hE, Nat.sub_zero, Nat.add_sub_cancel,
      Nat.add_sub_add_right, show ∀ j, E.colLen (j+1) = D.colLen j from
        partitionColumnShift_colLen N μ hμ]
  rfl

/-- The leading coefficient at degree zero, with no excluded empty case. -/
theorem parameterDualLeading_zero (μ : Nat.Partition 0) : parameterDualLeading μ = 1 := by
  have hex : (partitionFiniteSym 0 μ (partitionLength_le_degree μ)).val.toFinsupp = 0 := by
    ext i
    exact Fin.elim0 i
  rw [parameterDualLeading, ← homogeneousPolynomialSpecialize_coeff_shape 0 0 _ μ
    (partitionLength_le_degree μ), hex]
  change (specialize RationalFunction 0 (parameterDualMacdonaldBasis 0 0 μ).val).val.coeff 0 = 1
  rw [parameterDualMacdonaldBasis_coe, modifiedMacdonald_zero, map_one, map_one]
  change (1 : MvPolynomial (Fin 0) RationalFunction).coeff 0 = 1
  rw [MvPolynomial.coeff_one, ite_eq_left rfl]

/-- Exact leading coefficient of ω H̃μ[(1-t)X] in the monomial basis.
This form avoids the need to invert t in any finite-variable calculation. -/
theorem parameterDualLeading_eq_product {n : ℕ} (μ : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    parameterDualLeading μ =
      ∏ c ∈ D.cells, (q ^ diagramArm D c - t ^ (diagramLeg D c + 1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      have h0 : (YoungDiagram.ofPartition μ).cells = ∅ :=
        Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition μ)
      simp only [parameterDualLeading_zero, h0, Finset.prod_empty]
    let N := partitionLength μ
    have hN : 0 < N := partitionLength_pos_of_degree_pos μ (Nat.pos_of_ne_zero hn)
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (partitionLength_le_degree μ)
    have hdeg : n = m + N := hm.trans (Nat.add_comm _ _)
    have hstep : ∀ (μ' : Nat.Partition (m+N)), partitionLength μ' = N →
        parameterDualLeading μ' =
          ∏ c ∈ (YoungDiagram.ofPartition μ').cells, (q ^ diagramArm (YoungDiagram.ofPartition μ') c
            - t ^ (diagramLeg (YoungDiagram.ofPartition μ') c + 1)) := by
      intro μ' hμ'
      let ν := partitionColumnRemove N m μ' hμ'
      have hν : partitionLength ν ≤ N := partitionColumnRemove_length N m μ' hμ'
      have he : partitionColumnShift N ν hν = μ' := partitionColumnShift_remove N m μ' hμ'
      rw [← he, parameterDualLeading_column, ih m (by omega) ν,
        partitionColumnShift_arm_leg_product (fun a l => q^a - t^(l+1)) N ν hν]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      rw [Nat.sub_add_cancel (show 1 ≤ N-i by omega)]
    suffices hh : ∀ μ' : Nat.Partition n, partitionLength μ' = N →
        parameterDualLeading μ' =
          ∏ c ∈ (YoungDiagram.ofPartition μ').cells, (q ^ diagramArm (YoungDiagram.ofPartition μ') c
            - t ^ (diagramLeg (YoungDiagram.ofPartition μ') c + 1)) from hh μ rfl
    rw [hdeg]
    exact hstep

end CoefficientField

end LeanSF

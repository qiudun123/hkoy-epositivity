module

public import Papers.HKOYEPositivity.GenuineBlocks
public import Papers.HKOYEPositivity.PathChecks
import all Mathlib.RingTheory.OreLocalization.Basic

/-! # Independent Schur conversion and simultaneous bounds from an earlier draft

The monomial coefficients of the ordinary polynomial, scaled by the
integral factor and transformed by the inverse ordinary Kostka matrix,
give the checked table. Both displayed degree-six expansions and the
separate fixed-leg witnesses also satisfy the three exponent bounds.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction Certificate Certificate.Statistics
  Certificate.Separation PathChecks

variable {n : ℕ}

/-- Inverse Kostka conversion from the ordinary monomial expansion,
including every zero entry of the finite table. -/
theorem table_from_monomials (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    realize (integralSchur μ ν) =
      ((ordinaryKostka n)⁻¹).transpose.mulVec (fun i => macdonaldC μ *
        (monomialBasis RationalFunction n).repr (homogeneousMacdonaldP μ) i) ν := by
  let f : homogeneousSubmodule RationalFunction n := macdonaldC μ • homogeneousMacdonaldP μ
  have e : (fun i => macdonaldC μ *
      (monomialBasis RationalFunction n).repr (homogeneousMacdonaldP μ) i) =
      fun i => (monomialBasis RationalFunction n).repr f i := by
    funext i
    unfold f
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [e, ordinaryKostka_inverse, realize_integralSchur hn, (hallForm_isSymm RationalFunction).eq]
  change hallForm RationalFunction (schur RationalFunction ν) f.val = _
  rw [hallForm_schur_eq_schurCoeff]
  exact (congrFun (schurCoeff_eq_complete_mul_monomial f) ν).symm

/-- The factors of the two supplementary degree-six expansions, including
the common products, satisfy all three bounds on block parameters. -/
theorem displayed_ranges :
    entryRange [4,2] displayed222 = true ∧ entryRange [4,2] displayed2211 = true := by
  decide +kernel

/-- The extra witnesses for the fixed-leg problem. -/
def fixedData : Catalog :=
  catalog0 ++ catalog1 ++ catalog2 ++ catalog3 ++ catalog4 ++ catalog5 ++ catalog6

/-- These 116 positive cases are checked independently of the main tables. -/
theorem fixed_data_bounds :
    fixedData.length = 116 ∧
    fixedData.all (fun a => a.2.terms.all fun r => r.extra.all (inRange a.1.1)) = true := by
  decide +kernel

theorem fixed_data_checked (hn : n ≤ 6) :
    allPairsCheck fixedData n = true := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- All bounds hold on the actual lookup, with no conditions on the key. -/
theorem fixed_lookup_bounds (μ ν : Shape) :
    ∀ r ∈ ((fixedData.lookup (μ,ν)).getD emptyPure).terms,
    ∀ B ∈ r.extra, InRange μ B := by
  cases h : fixedData.lookup (μ,ν) with
  | none => simp [emptyPure]
  | some P =>
    have hm : ((μ,ν),P) ∈ fixedData := by
      obtain ⟨a,b,ha,_⟩ := List.lookup_eq_some_iff.mp h
      rw [ha]
      exact List.mem_append_right _ List.mem_cons_self
    have ht := List.all_eq_true.mp fixed_data_bounds.2 _ hm
    simpa only [Option.getD_some, List.all_eq_true, inRange, decide_eq_true_eq, InRange] using ht

/-- A single expansion satisfying both the fixed multiset and all three bounds. -/
def FixedRanged (n : ℕ) (μ : Shape) (p : Bivariate) : Prop :=
  ∃ terms : List (BlockTerm n), p = (terms.map BlockTerm.polynomial).sum ∧
    ∀ s ∈ terms, s.tShift = 0 ∧
      ((s.blocks.flatMap unpack).map Prod.fst).Perm (legs μ) ∧
      ∀ B ∈ s.blocks, InRange μ B

theorem fixed_ranged_sum {D : ℕ} {μ : Shape} {l : List Residual}
    (hD : 0 < D) (hv : pureValid n (legs μ) l = true)
    (hb : ∀ r ∈ l, ∀ B ∈ r.extra, InRange μ B) :
    FixedRanged n μ (scalar (↑D : ℚ)⁻¹ * extendCoeffs (pureExpr l).poly) := by
  induction l with
  | nil => exact ⟨[], by simp [pureExpr, Expr.sum_poly], by simp⟩
  | cons r l ih =>
    simp only [pureValid, Bool.and_eq_true, List.all_cons, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hw,ht⟩,hn⟩,hp⟩,hs⟩ := hv
    obtain ⟨tail,htail,hte⟩ := ih hs (fun s h => hb s (List.mem_cons_of_mem _ h))
    let a : BlockTerm n :=
      ⟨(↑D : ℚ)⁻¹ * ↑r.weight, mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hD)) (Nat.cast_pos.mpr hw),
       (↑r.q : ℤ) + ↑(totalOffset r.extra),0,r.extra,hn⟩
    refine ⟨a :: tail, ?_, ?_⟩
    · have h : (pureExpr (r::l)).poly = r.expr.poly + (pureExpr l).poly := rfl
      rw [h, map_add, mul_add, htail, List.map_cons, List.sum_cons]
      congr 1
      change scalar _ * extendCoeffs ((Expr.atom r.weight r.q r.t).poly *
        (normalizedProduct r.extra).poly) = _
      rw [map_mul, extend_atom, extend_product, BlockTerm.polynomial, Int.cast_natCast, ht]
      dsimp only [a]
      have he : monomial (↑r.q + ↑(totalOffset r.extra)) 0 =
          monomial ↑r.q 0 * monomial ↑(totalOffset r.extra) 0 := by rw [monomial_mul]
      rw [he]
      simp only [scalar, map_mul]
      ac_rfl
    · intro s h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨rfl,hp,hb r List.mem_cons_self⟩
      · exact hte s h

/-- The stronger restrictions hold simultaneously at every nonexceptional
pair, with the empty expansion for a zero coefficient. -/
theorem fixed_ranged_through_six (hn : n ≤ 6) (μ ν : Nat.Partition n)
    (he : ¬ ExceptionPair (partitionRows μ) (partitionRows ν)) :
    FixedRanged n (partitionRows μ) (extendCoeffs (integralSchur μ ν)) := by
  have h := List.all_eq_true.mp (fixed_data_checked hn) _ (pair_mem μ ν)
  simp only [pairCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hv := h.2.resolve_left (by simpa only [ExceptionPair, exceptionCheck, decide_eq_true_eq] using he)
  simp only [Pure.accepts, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hh := fixed_ranged_sum hv.1.1 hv.1.2 (fixed_lookup_bounds _ _)
  have hne : (((↑((fixedData.lookup (partitionRows μ, partitionRows ν)).getD
      emptyPure).denominator) : ℚ)) ≠ 0 := (Nat.cast_pos.mpr hv.1.1).ne'
  rw [Expr.eq_of_agrees hv.2, Expr.extend_scaleBy, ← mul_assoc, ← scalar_mul,
    inv_mul_cancel₀ hne] at hh
  rw [integralSchur_laurent (by omega), unit_row h.1.1]
  simpa only [Row.coeff, scalar, map_one, one_mul] using hh

end LeanSF.HKOYEPositivity

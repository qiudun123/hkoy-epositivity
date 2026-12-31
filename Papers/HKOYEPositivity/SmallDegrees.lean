module

public import Papers.HKOYEPositivity.CertificateIdentity
public import Papers.HKOYEPositivity.IntegerResiduals
public import Papers.HKOYEPositivity.PositivePower

/-! # Supplementary positive-power results through degree nine from an earlier draft

Both conclusions are stated for the Schur coefficients of the genuine
integral form. The residual identities supply an integer polynomial before
specialization. The block criterion then works for all positive k at once.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open CoefficientField SymmetricFunction

namespace Certificate

/-- Recover an integer expression by retaining the common factors and
replacing the final sum of products by the checked residual polynomial. -/
noncomputable def integralEntry (T : Table) (μ ν : Shape) : Expr :=
  let E := (T.row μ).entry ν
  if (T.row μ).denominator = 1 then E.expr else
    (normalizedProduct E.common).mul
      ((Expr.sum (E.scale.map Power.expr)).mul (integerResidual μ ν))

/-- Exact divisibility by the common denominator in the integer ring. -/
theorem integralEntry_eq (T : Table) (μ ν : Shape)
    (hc : residualCheck T μ = true) (hν : ν ∈ T.shapes) :
    ((T.row μ).entry ν).expr.poly =
      ((integralEntry T μ ν).scaleBy (T.row μ).denominator).poly := by
  let D := (T.row μ).denominator
  let E := (T.row μ).entry ν
  have hs (e : Expr) : (e.scaleBy D).poly = constant D * e.poly := by
    change (Expr.atom D 0 0).poly * e.poly = _
    rw [atom_constant]
  rw [hs, integralEntry]
  split
  next hd =>
    rw [show D = 1 from hd]
    simp [constant]
  next hd =>
    simp only [residualCheck, Bool.or_eq_true, beq_iff_eq, hd, false_or] at hc
    have he : (Expr.sum (E.terms.map Residual.expr)).poly =
        ((integerResidual μ ν).scaleBy D).poly := Expr.eq_of_agrees (List.all_eq_true.mp hc ν hν)
    rw [hs] at he
    change (normalizedProduct E.common).poly * ((Expr.sum (E.scale.map Power.expr)).poly *
      (Expr.sum (E.terms.map Residual.expr)).poly) =
      constant D * ((normalizedProduct E.common).poly *
        ((Expr.sum (E.scale.map Power.expr)).poly * (integerResidual μ ν).poly))
    rw [he]
    ac_rfl

/-- Integer representative for the given Schur coordinate. -/
noncomputable def integralSchur {n : ℕ} (μ ν : Nat.Partition n) : Poly :=
  (integralEntry (tableByDegree n) (partitionRows μ) (partitionRows ν)).poly

theorem integralSchur_eq {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    numerator μ ν = constant (denom μ) * integralSchur μ ν := by
  have he := integralEntry_eq _ _ _ (residual_checked hn _ (table_mem hn μ)) (table_mem hn ν)
  rw [numerator, Row.coeff, he]
  change (Expr.atom (denom μ) 0 0).poly * integralSchur μ ν = _
  rw [atom_constant]

theorem realize_integralSchur {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    realize (integralSchur μ ν) =
      hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) := by
  rw [table_schur hn, integralSchur_eq hn, map_mul, realize_constant,
    Int.cast_natCast, inv_mul_cancel_left₀ (denom_ne_zero hn μ)]


/-- The expanded entry, now interpreted back in the Laurent ring. -/
theorem integralSchur_laurent {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    extendCoeffs (integralSchur μ ν) =
      ((tableByDegree n).row (partitionRows μ)).laurent (partitionRows ν) := by
  have hD : 0 < denom μ := (table_checked hn).denominator_pos (table_mem hn μ)
  have hq : (denom μ : ℚ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
  have he := integralEntry_eq _ _ _ (residual_checked hn _ (table_mem hn μ)) (table_mem hn ν)
  rw [Row.laurent, Entry.laurent, he, Expr.extend_scaleBy, ← mul_assoc, ← scalar_mul]
  simp only [denom] at hq
  rw [inv_mul_cancel₀ hq]
  simp [scalar, integralSchur]

theorem integralSchur_blocks {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    HasBlockExpansion n (extendCoeffs (integralSchur μ ν)) := by
  rw [integralSchur_laurent hn]
  exact table_expansion hn μ ν

end Certificate

open Certificate

/-- The earlier draft's block conjecture for all pairs through degree nine. -/
theorem block_through_nine {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n) :
    BlockCase μ ν :=
  ⟨integralSchur μ ν, realize_integralSchur hn μ ν, integralSchur_blocks hn μ ν⟩

/-- Haglund's conjecture (2) for all pairs through degree nine
and every positive integer k, with a natural polynomial witness. -/
theorem haglund_through_nine {n : ℕ} (hn : n ≤ 9) (μ ν : Nat.Partition n)
    (k : ℕ) (hk : 1 ≤ k) : HaglundCase μ ν k :=
  (block_through_nine hn μ ν).haglund k hk

end LeanSF.HKOYEPositivity

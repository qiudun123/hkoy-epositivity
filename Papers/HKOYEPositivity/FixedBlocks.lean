module

public import Papers.HKOYEPositivity.BlockSummary
public import Papers.HKOYEPositivity.BlockSeparation

/-! # Positive certificates with a prescribed multiset of t-exponents

The witness for each coefficient consists solely of positive rational shifts
in q times normalized block products. The verifier checks the t-multiset,
zero t-shift, and equality to the complete degree table after clearing a
common denominator.
-/

public section

namespace LeanSF.HKOYEPositivity.Certificate.Separation

/-- A common denominator and a list of pure q-shifted terms. -/
structure Pure where
  denominator : ℕ
  terms : List Residual

/-- A missing witness stands for the empty sum. -/
@[expose] def emptyPure : Pure := ⟨1, []⟩

/-- Check the weights, block lengths, prescribed leg multiset and zero t-shift. -/
@[expose] def pureValid (n : ℕ) (bs : List ℕ) (l : List Residual) : Bool :=
  l.all fun r =>
    decide (0 < r.weight) && decide (r.t = 0) && decide (totalLength r.extra = n) &&
    decide (((r.extra.flatMap unpack).map Prod.fst).Perm bs)

/-- Sum of the cleared terms in the ordinary polynomial ring. -/
@[expose] noncomputable def pureExpr (l : List Residual) : Expr :=
  Expr.sum (l.map Residual.expr)

/-- A single term of the constrained expansion. -/
theorem pure_single {n D : ℕ} {bs : List ℕ} (r : Residual) (hD : 0 < D)
    (hw : 0 < r.weight) (ht : r.t = 0) (hn : totalLength r.extra = n)
    (hp : ((r.extra.flatMap unpack).map Prod.fst).Perm bs) :
    FixedBlocks n bs (scalar (↑D : ℚ)⁻¹ * extendCoeffs r.expr.poly) := by
  let t : BlockTerm n := {
    weight := (↑D : ℚ)⁻¹ * ↑r.weight
    weight_pos := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hD)) (Nat.cast_pos.mpr hw)
    qShift := (↑r.q : ℤ) + ↑(totalOffset r.extra)
    tShift := 0
    blocks := r.extra
    length_eq := hn }
  refine ⟨[t], ?_, ?_⟩
  · change scalar _ * extendCoeffs ((Expr.atom r.weight r.q r.t).poly *
      (normalizedProduct r.extra).poly) = _
    rw [map_mul, extend_atom, extend_product, List.map_singleton, List.sum_singleton,
      BlockTerm.polynomial, Int.cast_natCast, ht]
    dsimp only [t]
    have h : monomial (↑r.q + ↑(totalOffset r.extra)) 0 =
        monomial ↑r.q 0 * monomial ↑(totalOffset r.extra) 0 := by rw [monomial_mul]
    rw [h]
    simp only [scalar, map_mul]
    ac_rfl
  · intro s hs
    rw [List.mem_singleton] at hs
    subst s
    exact ⟨rfl, hp⟩

/-- Joining two lists of terms preserves both constraints. -/
theorem FixedBlocks.add {n : ℕ} {bs : List ℕ} {P Q : Bivariate}
    (hP : FixedBlocks n bs P) (hQ : FixedBlocks n bs Q) :
    FixedBlocks n bs (P+Q) := by
  obtain ⟨a, rfl, ha⟩ := hP
  obtain ⟨b, rfl, hb⟩ := hQ
  refine ⟨a++b, by rw [List.map_append, List.sum_append], ?_⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (ha t) (hb t)

/-- A valid list always gives a restricted expansion, including the empty case. -/
theorem pure_sound {n D : ℕ} {bs : List ℕ} {l : List Residual}
    (hD : 0 < D) (hv : pureValid n bs l = true) :
    FixedBlocks n bs (scalar (↑D : ℚ)⁻¹ * extendCoeffs (pureExpr l).poly) := by
  induction l with
  | nil => exact ⟨[], by simp [pureExpr, Expr.sum_poly], by simp⟩
  | cons r l ih =>
    have h : (pureExpr (r::l)).poly = r.expr.poly + (pureExpr l).poly := rfl
    rw [h, map_add, mul_add]
    simp only [pureValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hw,ht⟩,hn⟩,hp⟩,hs⟩ := hv
    exact (pure_single r hD hw ht hn hp).add (ih hs)

/-- Check equality with a specific integer expression and all combinatorial constraints. -/
@[expose] noncomputable def Pure.accepts (P : Pure) (n : ℕ) (μ : Shape) (p : Expr) : Bool :=
  decide (0 < P.denominator) && pureValid n (legs μ) P.terms &&
    (pureExpr P.terms).agrees (p.scaleBy P.denominator) 96 (stride μ)

/-- Exact equality and the verified constraints give the required restricted expansion. -/
theorem Pure.sound {P : Pure} {n : ℕ} {μ : Shape} {p : Expr}
    (h : P.accepts n μ p = true) : FixedBlocks n (legs μ) (extendCoeffs p.poly) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hv⟩, he⟩ := h
  have hh := pure_sound hd hv
  have hn : (P.denominator : ℚ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [Expr.eq_of_agrees he, Expr.extend_scaleBy, ← mul_assoc, ← scalar_mul,
    inv_mul_cancel₀ hn] at hh
  simpa only [scalar, map_one, one_mul] using hh

/-- All ordered pairs of genuine partition keys of n. -/
@[expose] def pairs (n : ℕ) : List (Shape × Shape) :=
  (partitionLists n).flatMap fun μ => (partitionLists n).map fun ν => (μ,ν)

/-- No pair of partitions is omitted. -/
theorem pair_mem {n : ℕ} (μ ν : Nat.Partition n) :
    (partitionRows μ, partitionRows ν) ∈ pairs n := by
  exact List.mem_flatMap.mpr ⟨_, partitionRows_mem μ,
    List.mem_map.mpr ⟨_, partitionRows_mem ν, rfl⟩⟩

/-- The two exceptions to the earlier draft's fixed-leg condition, as literal shapes. -/
@[expose] def ExceptionPair (μ ν : Shape) : Prop :=
  (μ = [4,2] ∧ ν = [2,2,2]) ∨ (μ = [3,2,1] ∧ ν = [2,2,1,1])

/-- The decidable version of the exceptional-pair test. -/
@[expose] def exceptionCheck (μ ν : Shape) : Bool :=
  decide ((μ = [4,2] ∧ ν = [2,2,2]) ∨ (μ = [3,2,1] ∧ ν = [2,2,1,1]))

/-- Labeled sparse witnesses. The empty certificate represents every omitted entry. -/
abbrev Catalog := List ((Shape × Shape) × Pure)

/-- A nonzero integer evaluation certifies a nonzero coefficient. -/
theorem value_ne {p : Expr} (h : p.value 4 40 ≠ 0) : p.poly ≠ 0 := by
  intro he
  rw [← p.eval_forward, he, map_zero] at h
  exact h rfl

/-- The extension from integer polynomials to the Laurent ring is injective. -/
theorem extend_injective : Function.Injective extendCoeffs :=
  Polynomial.map_injective _
    (show Function.Injective intLaurent from
      Polynomial.toLaurent_injective.comp
        (Polynomial.map_injective _ (Int.cast_injective (α := ℚ))))

/-- Presence of an entry in the sparse row. -/
@[expose] def stored (n : ℕ) (p : Shape × Shape) : Bool :=
  (((tableByDegree n).row p.1).entries.lookup p.2).isSome

/-- Confirm a unit denominator, exact nonzero support and the supplied witness
on every pair outside the two exceptions. -/
@[expose] noncomputable def pairCheck (W : Catalog) (n : ℕ) (p : Shape × Shape) : Bool :=
  let r := (tableByDegree n).row p.1
  let e := (r.entry p.2).expr
  decide (r.denominator = 1) &&
    (!stored n p || decide (e.value 4 40 ≠ 0)) &&
    (exceptionCheck p.1 p.2 || ((W.lookup p).getD emptyPure).accepts n p.1 e)

/-- On a checked pair the support test agrees exactly with nonvanishing. -/
theorem stored_iff {W : Catalog} {n : ℕ} {μ ν : Shape}
    (h : pairCheck W n (μ,ν) = true) :
    stored n (μ,ν) = true ↔ ((tableByDegree n).row μ).laurent ν ≠ 0 := by
  simp only [pairCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  rw [unit_row h.1.1]
  constructor
  · intro hs he
    have hv := h.1.2.resolve_left (by simp [hs])
    exact value_ne hv (extend_injective (he.trans (map_zero _).symm))
  · intro hn
    cases he : ((tableByDegree n).row μ).entries.lookup ν with
    | some a => simp [stored, he]
    | none => exact (hn (by rw [Row.coeff_missing he, map_zero])).elim

/-- The positive direction, including zero entries. -/
theorem checked_pure {W : Catalog} {n : ℕ} {μ ν : Shape}
    (h : pairCheck W n (μ,ν) = true) (hne : ¬ ExceptionPair μ ν) :
    FixedBlocks n (legs μ) (((tableByDegree n).row μ).laurent ν) := by
  simp only [pairCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [unit_row h.1.1]
  exact Pure.sound (h.2.resolve_left (by simpa only [ExceptionPair, exceptionCheck, decide_eq_true_eq] using hne))

/-- Exhausting all pairs outside the two exceptional cases in a fixed degree. -/
@[expose] noncomputable def allPairsCheck (W : Catalog) (n : ℕ) : Bool :=
  (pairs n).all (pairCheck W n)

end LeanSF.HKOYEPositivity.Certificate.Separation

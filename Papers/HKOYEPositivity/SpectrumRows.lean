module

public import Papers.HKOYEPositivity.SpectrumPairing
public import Papers.HKOYEPositivity.SpectrumIdentity

/-! # Checking the complete elementary table

The transpose index, the hook polynomial and both ranges of summation
are derived from the partition lists. A missing elementary column does
not get a free pass: the lengths must agree before any pairing is used.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum


open IntegerPolynomialKronecker

/-- A code is selected by its position in the canonical enumeration. -/
def selectCode (n : ℕ) (zs : List Code) (lam : Shape) : Code :=
  (zs[(partitionLists n).idxOf lam]?).getD []

theorem map_selectCode (n : ℕ) (zs : List Code)
    (hl : zs.length = (partitionLists n).length) :
    (partitionLists n).map (selectCode n zs) = zs := by
  apply List.ext_getElem
  · simp [hl]
  intro i hi hj
  rw [List.getElem_map, selectCode, (partitionLists_nodup n).idxOf_getElem i,
    List.getElem?_eq_getElem hj]
  rfl

theorem pairing_select (n : ℕ) (hn : n ≤ 11) (w : ℕ) (zs : List Code)
    (hl : zs.length = (partitionLists n).length)
    (ρ : Shape) (hr : ρ ∈ partitionLists n) :
    pairing w zs (weights n ρ) = ((partitionLists n).map fun lam =>
      constant (integerWeight ρ lam) * series w (selectCode n zs lam)).sum := by
  rw [pairing, weights_eq hn hr]
  conv_lhs => arg 1; arg 2; rw [← map_selectCode n zs hl]
  congr 1
  generalize partitionLists n = L
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, ih, List.map_cons]

/-- The leading coefficient has to equal the original hook product. -/
noncomputable def checkLead (μ : Shape) (z : Code) : Bool :=
  let w := width μ
  let b := spacing w
  let e := hookExpr μ
  let u := b * (max w e.qDegree + 1)
  decide (z.length * (w*128) + e.budget < 1 <<< b) &&
    (horner b w u z == e.value b u)

theorem checkLead_sound {μ : Shape} {z : Code} (hc : checkLead μ z = true) :
    series (width μ) z = hooks μ := by
  simp only [checkLead, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rw [← hookExpr_poly]
  apply eq_of_encode_eq (b := (2 : ℤ)^spacing (width μ))
    (stride := max (width μ) (hookExpr μ).qDegree + 1)
    (series_bound _ _) (hookExpr μ).forward (Nat.lt_succ_self _)
  · rw [Int.natAbs_pow]
    have hh := hc.1
    rw [Nat.shiftLeft_eq, one_mul] at hh
    exact hh
  · rw [← atBits_eq, atBits_horner (spacing (width μ)) (width μ) _ _ (le_max_right _ _),
      (hookExpr μ).eval_forward]
    exact hc.2

/-- An admissible row has the right length, bounded codes, triangular
support and the prescribed leading entry. -/
noncomputable def rowForm (n : ℕ) (μ : Shape) (zs : List Code) : Bool :=
  decide (zs.length = (partitionLists n).length) &&
    (zs.all fun z => z.length ≤ height μ + 1) &&
    ((partitionLists n).all fun lam =>
      (selectCode n zs lam).isEmpty || dominatesCheck lam (transposeShape μ)) &&
    checkLead μ (selectCode n zs (transposeShape μ))

/-- The row is tested against every cycle type in the degree. -/
def exchanges (n : ℕ) (μ : Shape) (zs ys : List Code) : Bool :=
  let τ := transposeShape μ
  (partitionLists n).all
    (checkPair n (width μ) (height μ+1) (width τ) (height τ+1) zs ys)

/-- Elementary coordinates decoded from an array of rows. -/
noncomputable def decode (n : ℕ) (T : Shape → List Code) (μ lam : Shape) : Poly :=
  series (width μ) (selectCode n (T μ) lam)

theorem transpose_mem {n : ℕ} {μ : Shape} (hm : μ ∈ partitionLists n) :
    transposeShape μ ∈ partitionLists n := by
  obtain ⟨u, rfl⟩ := exists_partitionRows hm
  rw [transposeShape_rows]
  exact partitionRows_mem _

theorem rowForm_size {n : ℕ} {μ : Shape} {zs : List Code} (hf : rowForm n μ zs = true) :
    zs.length = (partitionLists n).length ∧ ∀ z ∈ zs, z.length ≤ height μ + 1 := by
  simp only [rowForm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  exact hf.1.1


/-- Transposing a row and interchanging the two variables gives an
equivalent check, since the power-product sign squares to one. -/
def EitherOrder (n : ℕ) (μ : Shape) (zs ys : List Code) : Prop :=
  exchanges n μ zs ys = true ∨ exchanges n (transposeShape μ) ys zs = true

theorem transfer_pair (n : ℕ) (ρ : Shape) (P Q : Poly)
    (he : Q = constant (powerSign n ρ) * exchange P) :
    P = constant (powerSign n ρ) * exchange Q := by
  have hh : constant (powerSign n ρ) * constant (powerSign n ρ) = 1 := by
    have hs : powerSign n ρ * powerSign n ρ = 1 := by
      rw [powerSign, ← mul_pow]
      simp
    rw [constant, ← map_mul, ← map_mul, hs, map_one, map_one]
  rw [he, map_mul, exchange_constant, exchange_exchange, ← mul_assoc, hh, one_mul]

theorem transpose_twice {n : ℕ} {μ : Shape} (hm : μ ∈ partitionLists n) :
    transposeShape (transposeShape μ) = μ := by
  obtain ⟨u, rfl⟩ := exists_partitionRows hm
  rw [transposeShape_rows, transposeShape_rows, Nat.Partition.conjugate_conjugate]

theorem identifies_of_rows {n : ℕ} (hn : n ≤ 11) {T : Shape → List Code}
    (hf : ∀ μ ∈ partitionLists n, rowForm n μ (T μ) = true)
    (he : ∀ μ ∈ partitionLists n, EitherOrder n μ (T μ) (T (transposeShape μ))) :
    Identifies n (decode n T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ hm lam hl h
    have hr := hf μ hm
    simp only [rowForm, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.isEmpty_iff] at hr
    rcases hr.1.2 lam hl with hz | hd
    · exact absurd (by rw [decode, hz, series]) h
    · exact dominates_of_check hd
  · intro μ hm
    exact checkLead_sound (Bool.and_eq_true_iff.mp (hf μ hm)).2
  · intro μ hm ρ hr
    have hu := rowForm_size (hf μ hm)
    have ht := rowForm_size (hf _ (transpose_mem hm))
    rcases he μ hm with hf | hb
    · have hc := List.all_eq_true.mp hf ρ hr
      have H := checkPair_sound hu.2 ht.2 (mem_partitionLists.mp hr).1 hc
      rw [pairing_select n hn _ _ hu.1 ρ hr, pairing_select n hn _ _ ht.1 ρ hr] at H
      exact H
    · have hc := List.all_eq_true.mp hb ρ hr
      rw [transpose_twice hm] at hc
      have H := checkPair_sound ht.2 hu.2 (mem_partitionLists.mp hr).1 hc
      rw [pairing_select n hn _ _ ht.1 ρ hr, pairing_select n hn _ _ hu.1 ρ hr] at H
      exact transfer_pair n ρ _ _ H

end LeanSF.HKOYEPositivity.Certificate.Spectrum

module

public import SymmetricFunctions.ModifiedOneMinus
public import SymmetricFunctions.DiagramAlphabet
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.Ring

/-! # Macdonald evaluation from the two multiplication laws of a bilinear pairing

The proof proceeds by induction on the size of a partition. Moments of the
one-box extension coefficients come from the vertex-mode commutator. The
distinct eigenvalues of the diagonal mode separate the individual terms.
-/

@[expose] public section

namespace LeanSF

/-- Distinct eigenvalues separate the terms of a finite relation among eigenfunctions.
The underlying transformation need not be linear. -/
theorem eigenfunction_sum_separate {K V ι : Type*} [Field K] [Fintype ι] (f : V → V)
    (d : ι → K) (hd : Function.Injective d) (u : ι → V → K)
    (hu : ∀ i g, u i (f g) = d i * u i g)
    (a : ι → K) (ha : ∀ g, ∑ i, a i * u i g = 0) (t : ι) (ht : a t ≠ 0) :
    ∀ g, u t g = 0 := by
  classical
  suffices key : ∀ s : Finset ι, t ∉ s → ∀ b : ι → K,
      (∀ g, ∑ i ∈ insert t s, b i * u i g = 0) → b t ≠ 0 → ∀ g, u t g = 0 by
    apply key (Finset.univ.erase t) (Finset.notMem_erase _ _) a _ ht
    rwa [Finset.insert_erase (Finset.mem_univ t)]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ b hb hbt g
    apply (mul_eq_zero.mp _).resolve_left hbt
    simpa only [Finset.insert_empty, Finset.sum_singleton] using hb g
  | @insert j s hj ih =>
    intro h b hb hbt
    have htj : t ≠ j := fun he => h (by rw [he]; exact Finset.mem_insert_self _ _)
    have hts : t ∉ s := fun he => h (Finset.mem_insert_of_mem he)
    apply ih hts (fun i => b i * (d i - d j)) _ (mul_ne_zero hbt (sub_ne_zero.mpr (hd.ne htj)))
    intro g
    have h' : ∑ i ∈ insert t (insert j s), b i * (d i - d j) * u i g = 0 := by
      rw [← sub_self (0 : K)]
      have hv : ∑ i ∈ insert t (insert j s), b i * u i (f g) -
          d j * ∑ i ∈ insert t (insert j s), b i * u i g = 0 - 0 := by
        rw [hb, hb, mul_zero]
      rw [← hv, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hu]
      ring
    rw [Finset.insert_comm, Finset.sum_insert (by simp [hj, htj.symm]), sub_self, mul_zero,
      zero_mul, zero_add] at h'
    exact h'

namespace CoefficientField

open SymmetricFunction
/-- The coefficient of a one-box extension in the product by e₁. -/
noncomputable def modifiedMacdonaldUp {n : ℕ} (μ : Nat.Partition n) (ν : Nat.Partition (n+1)) :
    RationalFunction :=
  modifiedMacdonaldGlobalBasis.repr
    (elementary RationalFunction 1 * modifiedMacdonald μ) ⟨n+1, ν⟩

/-- Every positive-degree modified Macdonald function has a nonzero incoming coefficient. -/
theorem exists_modifiedMacdonaldUp {n : ℕ} (ν : Nat.Partition (n+1)) :
    ∃ μ : Nat.Partition n, modifiedMacdonaldUp μ ν ≠ 0 := by
  obtain ⟨μ, hμ⟩ := exists_modifiedMacdonald_elementary_one_incoming n ν
  rw [← modifiedMacdonaldGlobalBasis_repr_homogeneous,
    homogeneousElementaryOneMultiply_coe] at hμ
  exact ⟨μ, hμ⟩

/-- On a genuine one-box edge the Adams image of the eigenvalue difference
is exactly the power of the new weight multiplied by the shifted denominator. -/
theorem adams_partitionCandidateEigenvalue_up {n : ℕ} (μ : Nat.Partition n)
    (ν : Nat.Partition (n+1)) (h : modifiedMacdonaldUp μ ν ≠ 0) (r : ℕ+) :
    adams r (partitionCandidateEigenvalue ν) =
      adams r (partitionCandidateEigenvalue μ) -
        plethysticDenominator r * (partitionB ν - partitionB μ) ^ (r : ℕ) := by
  obtain ⟨c, hc, hE⟩ := diagram_oneBox_exists
    (modifiedMacdonald_elementary_one_support n μ ν h) (by simp)
  unfold partitionCandidateEigenvalue diagramCandidateEigenvalue partitionB
  rw [diagramB_oneBox hc hE, add_sub_cancel_left, map_sub, map_mul, map_add, adams_M,
    adams_cellParameterWeight, map_sub, map_mul, adams_M]
  ring


variable (B : Symmetric →ₗ[RationalFunction] Symmetric →ₗ[RationalFunction] RationalFunction)
    (hL : ∀ g f, B (elementary RationalFunction 1 * g) f = B g (D0 f))
    (hR : ∀ g f, B g (elementary RationalFunction 1 * f) = B (g - macdonaldD (-1) g) f)
    (h0 : ∀ g, B g 1 = oneAlphabet RationalFunction (omega RationalFunction g))
    (h1 : ∀ f, B 1 f = oneAlphabet RationalFunction f)

include hL in
/-- Any pairing obeying the left multiplication law, tested against a modified Macdonald function, gives an eigenfunctional
for multiplication by e₁. -/
theorem macdonaldPairing_eigen {n : ℕ} (μ : Nat.Partition n) (g : Symmetric) :
    B (elementary RationalFunction 1 * g) (modifiedMacdonald μ) =
      partitionCandidateEigenvalue μ * B g (modifiedMacdonald μ) := by
  rw [hL, modifiedMacdonald_eigenvalue, map_smul, smul_eq_mul]

include hR in
/-- Summing over the one-box extensions applies one minus the negative-index mode. -/
theorem macdonaldPairing_up {n : ℕ} (μ : Nat.Partition n) (g : Symmetric) :
    ∑ ν : Nat.Partition (n+1), modifiedMacdonaldUp μ ν *
        B g (modifiedMacdonald ν) =
      B (g - macdonaldD (-1) g) (modifiedMacdonald μ) := by
  have hh : IsHomogeneous (elementary RationalFunction 1 * modifiedMacdonald μ) (n+1) := by
    rw [mul_comm]
    exact (modifiedMacdonald_isHomogeneous μ).mul (elementary_isHomogeneous RationalFunction 1)
  have h := congrArg (B g) (modifiedMacdonald_sum_repr hh)
  rw [map_sum, hR] at h
  simpa only [modifiedMacdonaldUp, map_smul, smul_eq_mul] using h

/-- A weighted sum over covers of μ, using powers of the added cell weight. -/
noncomputable def macdonaldPairingMoment {n : ℕ} (μ : Nat.Partition n)
    (r : ℕ) (g : Symmetric) : RationalFunction :=
  ∑ ν : Nat.Partition (n+1), modifiedMacdonaldUp μ ν *
    (partitionB ν - partitionB μ)^r * B g (modifiedMacdonald ν)

include hL in
/-- Incrementing the moment order is a first power-sum commutator. -/
theorem macdonaldPairingMoment_step {n : ℕ} (μ : Nat.Partition n) (r : ℕ) (g : Symmetric) :
    M * macdonaldPairingMoment B μ (r+1) g = partitionCandidateEigenvalue μ *
      macdonaldPairingMoment B μ r g -
        macdonaldPairingMoment B μ r (elementary RationalFunction 1 * g) := by
  unfold macdonaldPairingMoment
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ν _
  rw [macdonaldPairing_eigen B hL, pow_succ]
  unfold partitionCandidateEigenvalue diagramCandidateEigenvalue partitionB
  ring

include hL hR

/-- The first moment is the diagonal Macdonald mode on the test function. -/
theorem macdonaldPairingMoment_one {n : ℕ} (μ : Nat.Partition n) (g : Symmetric) :
    macdonaldPairingMoment B μ 1 g = B (macdonaldD 0 g) (modifiedMacdonald μ) := by
  have h0 (f : Symmetric) : macdonaldPairingMoment B μ 0 f =
      B (f - macdonaldD (-1) f) (modifiedMacdonald μ) := by
    simpa only [macdonaldPairingMoment, pow_zero, mul_one] using macdonaldPairing_up B hR μ f
  have h := sub_eq_iff_eq_add.mp (macdonaldD_commutator_elementary_one (-1) g)
  rw [show (-1 : ℤ) + 1 = 0 by decide] at h
  apply mul_left_cancel₀ M_ne_zero
  rw [macdonaldPairingMoment_step B hL μ 0, h0, h0, ← macdonaldPairing_eigen B hL, h, mul_sub]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- All positive moments are vertex modes with alternating signs. -/
theorem macdonaldPairingMoment_succ {n : ℕ} (μ : Nat.Partition n) (r : ℕ) (g : Symmetric) :
    macdonaldPairingMoment B μ (r+1) g =
      (-1)^r * B (macdonaldD (r : ℤ) g) (modifiedMacdonald μ) := by
  induction r generalizing g with
  | zero => rw [pow_zero, one_mul, Nat.cast_zero, macdonaldPairingMoment_one B hL hR]
  | succ r ih =>
    have h := sub_eq_iff_eq_add.mp (macdonaldD_commutator_elementary_one (r : ℤ) g)
    apply mul_left_cancel₀ M_ne_zero
    rw [macdonaldPairingMoment_step B hL, ih, ih, h, Nat.cast_succ, pow_succ, map_add,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      macdonaldPairing_eigen B hL]
    ring

private theorem macdonaldPairing_weighted_up {n : ℕ} (μ : Nat.Partition n)
    (r : ℕ) (g : Symmetric) :
    let k : ℕ+ := ⟨r+1, r.succ_pos⟩
    ∑ ν : Nat.Partition (n+1), modifiedMacdonaldUp μ ν *
        ((-1)^r * adams k (partitionCandidateEigenvalue ν) *
          B g (modifiedMacdonald ν)) =
      (-1)^r * adams k (partitionCandidateEigenvalue μ) *
        B (g - macdonaldD (-1) g) (modifiedMacdonald μ) -
      plethysticDenominator k * B (macdonaldD (r : ℤ) g)
        (modifiedMacdonald μ) := by
  intro k
  have hs : (-1 : RationalFunction)^r * (-1)^r = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have ht : (-1 : RationalFunction)^r * macdonaldPairingMoment B μ (r+1) g =
      B (macdonaldD (r : ℤ) g) (modifiedMacdonald μ) := by
    rw [macdonaldPairingMoment_succ B hL hR, ← mul_assoc, hs, one_mul]
  rw [← macdonaldPairing_up B hR, ← ht, macdonaldPairingMoment, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ν _
  by_cases hc : modifiedMacdonaldUp μ ν = 0
  · simp only [hc, zero_mul, mul_zero, sub_zero]
  rw [adams_partitionCandidateEigenvalue_up μ ν hc]
  change _ * ((-1)^r * (_ - _ * _^(r+1)) * _) = _
  ring

omit hL in
private theorem macdonaldPairing_powerSum_up {n : ℕ} (μ : Nat.Partition n)
    (r : ℕ) (g : Symmetric) :
    let k : ℕ+ := ⟨r+1, r.succ_pos⟩
    ∑ ν : Nat.Partition (n+1), modifiedMacdonaldUp μ ν *
        B (powerSum RationalFunction k * g) (modifiedMacdonald ν) =
      B (powerSum RationalFunction k * (g - macdonaldD (-1) g))
        (modifiedMacdonald μ) -
      plethysticDenominator k * B (macdonaldD (r : ℤ) g)
        (modifiedMacdonald μ) := by
  intro k
  have h := sub_eq_iff_eq_add.mp (macdonaldD_commutator_powerSum (-1) k g)
  rw [show (-1 : ℤ) + ↑(k : ℕ) = (r : ℤ) by change -1 + ↑(r+1) = (r : ℤ); omega] at h
  rw [macdonaldPairing_up B hR, h, mul_sub, add_comm (_ • _), ← sub_sub, map_sub,
    LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

include h0

private theorem macdonaldPairing_powerSum_aux {n : ℕ} (ν : Nat.Partition n)
    (r : ℕ) (g : Symmetric) :
    let k : ℕ+ := ⟨r+1, r.succ_pos⟩
    B (powerSum RationalFunction k * g) (modifiedMacdonald ν) =
      (-1)^r * adams k (partitionCandidateEigenvalue ν) *
        B g (modifiedMacdonald ν) := by
  intro k
  induction n generalizing g with
  | zero =>
    have he : (YoungDiagram.ofPartition ν).cells = ∅ :=
      Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition ν)
    have hv : partitionCandidateEigenvalue ν = 1 := by
      rw [partitionCandidateEigenvalue, diagramCandidateEigenvalue, diagramB_eq_sum, he,
        Finset.sum_empty, mul_zero, sub_zero]
    rw [modifiedMacdonald_zero, h0, h0,
      map_mul, omega_powerSum, map_mul, map_smul, smul_eq_mul, hv, map_one,
      show oneAlphabet RationalFunction (powerSum RationalFunction k) = 1 from
        oneAlphabet_powerSumAux _ k k.property]
    rfl
  | succ n ih =>
    let u := fun (κ : Nat.Partition (n+1)) (h : Symmetric) =>
      B (powerSum RationalFunction k * h) (modifiedMacdonald κ) -
        (-1)^r * adams k (partitionCandidateEigenvalue κ) *
          B h (modifiedMacdonald κ)
    have hu (κ : Nat.Partition (n+1)) (h : Symmetric) :
        u κ (elementary RationalFunction 1 * h) = partitionCandidateEigenvalue κ * u κ h := by
      dsimp only [u]
      rw [mul_left_comm (powerSum RationalFunction k), macdonaldPairing_eigen B hL,
        macdonaldPairing_eigen B hL]
      ring
    obtain ⟨μ, hμ⟩ := exists_modifiedMacdonaldUp ν
    have ha (h : Symmetric) : ∑ κ, modifiedMacdonaldUp μ κ * u κ h = 0 := by
      dsimp only [u]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [macdonaldPairing_powerSum_up B hR μ r, macdonaldPairing_weighted_up B hL hR μ r,
        ih μ, sub_self]
    exact sub_eq_zero.mp (eigenfunction_sum_separate _ _ (partitionCandidateEigenvalue_injective _)
      u hu _ ha ν hμ g)

/-- The pairing at a modified Macdonald function is an eigenfunctional
for multiplication by every power sum. Its eigenvalue is the reflected power sum
on the scalar alphabet given by the Macdonald eigenvalue. -/
theorem macdonaldPairing_powerSum {n : ℕ} (μ : Nat.Partition n)
    (k : ℕ+) (g : Symmetric) :
    B (powerSum RationalFunction k * g) (modifiedMacdonald μ) =
      scalarAlphabet (partitionCandidateEigenvalue μ)
        (omega RationalFunction (powerSum RationalFunction k)) *
      B g (modifiedMacdonald μ) := by
  rw [omega_powerSum, map_smul, smul_eq_mul, scalarAlphabet_powerSum]
  have h := macdonaldPairing_powerSum_aux B hL hR h0 μ ((k : ℕ)-1) g
  dsimp only at h
  have he : (⟨(k : ℕ)-1+1, Nat.succ_pos _⟩ : ℕ+) = k := Subtype.ext
    (Nat.sub_add_cancel k.property)
  rwa [he] at h

include h1 in
/-- The normalized bilinear pairing is precisely the scalar evaluation
on 1 − M Bμ after applying omega. -/
theorem macdonaldPairing_modifiedMacdonald {n : ℕ} (μ : Nat.Partition n) (g : Symmetric) :
    B g (modifiedMacdonald μ) =
      scalarAlphabet (partitionCandidateEigenvalue μ) (omega RationalFunction g) := by
  obtain ⟨p, rfl⟩ := (powerSumAlgEquiv RationalFunction).surjective g
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [powerSumAlgEquiv_C, MvPolynomial.C_eq_smul_one, map_smul, LinearMap.smul_apply,
      h1, oneAlphabet_modifiedMacdonald, map_smul,
      map_one (omega RationalFunction), map_smul, map_one (scalarAlphabet _)]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    let a : ℕ+ := ⟨i+1, i.succ_pos⟩
    rw [map_mul, powerSumAlgEquiv_X, show powerSumAux RationalFunction (i+1) =
      powerSum RationalFunction a by rfl, mul_comm, macdonaldPairing_powerSum B hL hR h0,
      hp, map_mul, map_mul]

end CoefficientField

end LeanSF

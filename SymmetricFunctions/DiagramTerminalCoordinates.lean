module

public import SymmetricFunctions.Stable
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-! # Triangular coordinates for the end of each geometric row -/

@[expose] public section

namespace LeanSF

variable {K : Type*} [Field K] {N : ℕ}

/-- Recover the elementary coordinates of the terminal letters from the diagram
elementaries X and the initial elementary coefficients A. The recurrence is
the coefficient of degree j+1 in E(X) E(terminal) = E(qX) E(initial). -/
noncomputable def terminalElementary (q : K) (A : ℕ → K) (j : Fin N) :
    MvPolynomial (Fin N) K :=
  MvPolynomial.C (A (j.val+1)) + MvPolynomial.C (q^(j.val+1)-1) * MvPolynomial.X j +
    ∑ i : Fin j.val, MvPolynomial.X (i.castLE j.isLt.le) *
      (MvPolynomial.C (q^(i.val+1) * A (j.val-i.val)) -
        terminalElementary q A ⟨j.val-1-i.val, by omega⟩)
termination_by j.val
decreasing_by omega

/-- The triangular substitution has surjective image if all positive powers
of q differ from one. -/
theorem terminalElementary_surjective (q : K) (hq : Function.Injective fun m : ℕ => q^m)
    (A : ℕ → K) :
    Function.Surjective (MvPolynomial.aeval (R := K) (terminalElementary (N := N) q A)) := by
  let U := MvPolynomial.aeval (R := K) (terminalElementary (N := N) q A)
  have hx (j : Fin N) : ∃ p, U p = MvPolynomial.X j := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hk (i : Fin j.val) : ∃ p, U p = MvPolynomial.X (i.castLE j.isLt.le) :=
        ih _ i.isLt
      choose P hP using hk
      let S := ∑ i : Fin j.val, P i * (MvPolynomial.C (q^(i.val+1) * A (j.val-i.val)) -
        MvPolynomial.X (⟨j.val-1-i.val, by omega⟩ : Fin N))
      have hS : U S =
          ∑ i : Fin j.val, MvPolynomial.X (i.castLE j.isLt.le) *
            (MvPolynomial.C (q^(i.val+1) * A (j.val-i.val)) -
              terminalElementary q A ⟨j.val-1-i.val, by omega⟩) := by
        unfold S
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, hP, map_sub]
        simp only [U, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
      have hn : q^(j.val+1)-1 ≠ 0 := by
        apply sub_ne_zero.mpr
        intro he
        exact Nat.succ_ne_zero j.val (hq (he.trans (pow_zero q).symm))
      refine ⟨MvPolynomial.C (q^(j.val+1)-1)⁻¹ * ((MvPolynomial.X j - S) -
        MvPolynomial.C (A (j.val+1))), ?_⟩
      rw [map_mul, map_sub, map_sub, hS]
      simp only [U, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
      rw [terminalElementary, add_sub_cancel_right, add_sub_cancel_left,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ _⟩
  | add p r hp hr =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨r', hr'⟩ := hr
    exact ⟨p'+r', by rw [map_add, hp', hr']⟩
  | mul_X p i hp =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨r', hr'⟩ := hx i
    exact ⟨p'*r', by unfold U at hr'; rw [map_mul, hp', hr']⟩

private theorem coeff_mul_split (P Q : Polynomial K) (hP : P.coeff 0 = 1)
    (hQ : Q.coeff 0 = 1) (j : ℕ) :
    (P * Q).coeff (j+1) = Q.coeff (j+1) + P.coeff (j+1) +
      ∑ i : Fin j, P.coeff (i.val+1) * Q.coeff (j-i.val) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => P.coeff i * Q.coeff k),
    Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, hQ, mul_one, hP, one_mul,
    Nat.sub_zero, add_comm _ (Q.coeff (j+1)), add_right_comm]
  simp only [Nat.succ_sub_succ_eq_sub]
  rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff (i+1) * Q.coeff (j-i))]

/-- The triangular polynomials evaluate to the terminal coefficients whenever
the products of elementary generating polynomials satisfy the shift identity. -/
theorem terminalElementary_eval (q : K) (P Pq A T : Polynomial K)
    (hP : P.coeff 0 = 1) (hA : A.coeff 0 = 1) (hT : T.coeff 0 = 1)
    (hPq : ∀ i, Pq.coeff i = q^i * P.coeff i) (h : P*T = Pq*A) (j : Fin N) :
    MvPolynomial.aeval (fun i : Fin N => P.coeff (i.val+1))
      (terminalElementary q A.coeff j) = T.coeff (j.val+1) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have he := congrArg (fun p : Polynomial K => p.coeff (j.val+1)) h
    have hq0 : Pq.coeff 0 = 1 := by rw [hPq, hP, pow_zero, one_mul]
    rw [coeff_mul_split P T hP hT, coeff_mul_split Pq A hq0 hA] at he
    have hw := eq_sub_of_add_eq he
    have hw' := eq_sub_of_add_eq hw
    rw [hw', terminalElementary, map_add, map_add, map_mul, map_sum]
    simp only [MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self_apply, hPq]
    have hs :
        ∑ i : Fin j.val, MvPolynomial.aeval (fun i : Fin N => P.coeff (i.val+1))
          (MvPolynomial.X (i.castLE j.isLt.le) *
            (MvPolynomial.C (q^(i.val+1) * A.coeff (j.val-i.val)) -
              terminalElementary q A.coeff ⟨j.val-1-i.val, by omega⟩)) =
        (∑ i : Fin j.val, q^(i.val+1) * P.coeff (i.val+1) * A.coeff (j.val-i.val)) -
        (∑ i : Fin j.val, P.coeff (i.val+1) * T.coeff (j.val-i.val)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Algebra.algebraMap_self_apply, ih _ (by rw [Fin.lt_def]; dsimp; omega)]
      simp only [Fin.val_castLE, show j.val-1-i.val+1 = j.val-i.val by omega]
      ring
    rw [hs]
    ring

end LeanSF

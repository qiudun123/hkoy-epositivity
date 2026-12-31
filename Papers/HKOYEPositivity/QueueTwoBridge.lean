module

public import Papers.HKOYEPositivity.ASEPIdentity
public import Papers.HKOYEPositivity.QueueTwoCore
public import Papers.HKOYEPositivity.CyclicExamples

/-! # The two-column checks in the independent-parameter field

Identify both symmetric sums with the finite swapped P polynomials.
Then extract the same four inverse coefficients in two independent
ways, from the three explicit polynomials and from the local rules.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP CoefficientField PathExamples

theorem two_orbit_sum :
    MvPolynomial.rename Fin.val (finiteSwappedP 2 part2) =
      realize (queues q t [2,0]) + realize (queues q t [0,2]) ∧
    MvPolynomial.rename Fin.val (finiteSwappedP 2 part11) = realize (queues q t [1,1]) := by
  have hp := asep_laws.swappedWord_orbit 2 part2
  have hv := asep_laws.swappedWord_orbit 2 part11
  rw [List.sum_toFinset _ (orbitWords_nodup _ _), small_orbits.2.1] at hp
  rw [List.sum_toFinset _ (orbitWords_nodup _ _), small_orbits.1] at hv
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    asep_apply, swappedWord] at hp hv
  rw [← realize_encode, hp, map_add, add_comm, ← realize_encode, hv]
  exact ⟨rfl,rfl⟩

theorem two_macdonald :
    MvPolynomial.rename Fin.val (finiteSwappedP 2 part2) =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
        ((1-q)*(1+t)/(1-q*t)) • (MvPolynomial.X 0 * MvPolynomial.X 1) ∧
    MvPolynomial.rename Fin.val (finiteSwappedP 2 part11) = MvPolynomial.X 0 * MvPolynomial.X 1 :=
  ⟨two_orbit_sum.1.trans (two_sum independent_admissible),
    two_orbit_sum.2.trans (two_polynomials independent_admissible).2.1⟩

theorem two_coefficients_direct :
    ASEP.coeff asep [(2,1),(0,1)] = (q-1)*t/(1-q*t) ∧
    ASEP.coeff asep [(0,1),(2,1)] = (q-1)/(1-q*t) ∧
    ASEP.coeff asep [(1,1),(1,1)] = 1 ∧ ASEP.coeff asep [(2,0),(0,2)] = 0 := by
  obtain ⟨hu,hv,hw⟩ := two_inverse independent_admissible
  simp only [← asep_apply] at hu hv hw
  simp [ASEP.coeff, hu, hv, hw]

theorem two_coefficients_local :
    ASEP.coeff asep [(2,0),(0,2)] = 0 ∧
    ASEP.coeff asep [(1,1),(1,1)] = ASEP.coeff asep [(0,0),(0,0)] ∧
    ASEP.coeff asep [(0,0),(0,0)] = 1 ∧
    ASEP.coeff asep [(0,1),(2,1)] =
      q * ASEP.coeff asep [(2,1),(0,1)] + (q-1) * ASEP.coeff asep [(1,1),(1,1)] ∧
    ASEP.coeff asep [(2,1),(0,1)] = t * ASEP.coeff asep [(0,1),(2,1)] := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := three_three_local asep_rules
  exact ⟨h₁,h₂,h₃,by rw [h₂,h₃]; exact h₄,h₅⟩

theorem two_coefficients_solve :
    (1-q*t) * ASEP.coeff asep [(0,1),(2,1)] = q-1 ∧
    ASEP.coeff asep [(2,1),(0,1)] = (q-1)*t/(1-q*t) ∧
    ASEP.coeff asep [(0,1),(2,1)] = (q-1)/(1-q*t) ∧
    ASEP.coeff asep [(1,1),(1,1)] = 1 ∧ ASEP.coeff asep [(2,0),(0,2)] = 0 := by
  have h := three_three asep_rules (two_nonzero independent_admissible)
  exact ⟨by rw [h.2.1,mul_div_cancel₀ _ (two_nonzero independent_admissible)],h⟩


end LeanSF.HKOYEPositivity.MLQ

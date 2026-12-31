module

public import SymmetricFunctions.DiagramNodeDensity
public import SymmetricFunctions.DiagramTerminalCoordinates
public import SymmetricFunctions.DiagramProductSeries

/-! # Diagram-alphabet density over arbitrary fields -/

@[expose] public section

namespace LeanSF

open SymmetricFunction

variable {K : Type*} [Field K] {N : ℕ}

/-- The elementary coordinates of the terminal letters are polynomials in the elementary
coordinates of the diagram, uniformly over all decreasing sequences of row lengths. -/
theorem diagramEvaluation_terminalElementary (q t : K) (a : Fin N → ℕ)
    (ha : Antitone a) (j : Fin N) :
    diagramEvaluation q t (paddedRowDiagram a ha)
      (includeGenerators K N (terminalElementary q
        (finiteElementarySeries (fun i : Fin N => t^i.val)).coeff j)) =
      MvPolynomial.aeval (fun i => q ^ a i * t ^ i.val)
        (MvPolynomial.esymm (Fin N) K (j.val + 1)) := by
  let D := paddedRowDiagram a ha
  have h := diagramElementarySeries_terminal q t D N (paddedRowDiagram_length a ha)
  let T := finiteElementarySeries fun i : Fin N => q ^ a i * t ^ i.val
  have he : finiteElementarySeries (fun i : Fin N => q ^ D.rowLen i * t ^ i.val) = T := by
    simp only [D, T, paddedRowDiagram_row]
  rw [he] at h
  rw [← finiteElementarySeries_coeff, diagramEvaluation, includeGenerators,
    MvPolynomial.aeval_rename]
  exact terminalElementary_eval q _ _ _ T (diagramElementarySeries_zero q t D)
    (finiteElementarySeries_zero _) (finiteElementarySeries_zero _) (coeff_rescale_letter _ _) h j

/-- Evaluating a polynomial in the terminal coordinates is ordinary elementary
specialization at the terminal letters. -/
theorem diagramEvaluation_terminalPolynomial (q t : K) (a : Fin N → ℕ)
    (ha : Antitone a) (p : MvPolynomial (Fin N) K) :
    diagramEvaluation q t (paddedRowDiagram a ha)
      (includeGenerators K N (MvPolynomial.aeval (R := K) (terminalElementary q
        (finiteElementarySeries (fun i : Fin N => t^i.val)).coeff) p)) =
      MvPolynomial.aeval (fun j : Fin N => MvPolynomial.aeval
        (fun i => q ^ a i * t ^ i.val) (MvPolynomial.esymm (Fin N) K (j.val+1))) p := by
  let T := terminalElementary (N := N) q
    (finiteElementarySeries (fun i : Fin N => t^i.val)).coeff
  have he : ((diagramEvaluation q t (paddedRowDiagram a ha)).comp (includeGenerators K N)).comp
      (MvPolynomial.aeval (R := K) T) =
      MvPolynomial.aeval (fun j : Fin N => MvPolynomial.aeval
        (fun i => q ^ a i * t ^ i.val) (MvPolynomial.esymm (Fin N) K (j.val+1))) := by
    ext j : 1
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact diagramEvaluation_terminalElementary q t a ha j
  exact DFunLike.congr_fun he p

/-- All diagrams above any fixed lower bound detect every nonzero symmetric function,
provided the horizontal parameter has distinct powers and the vertical parameter is nonzero. -/
theorem diagramEvaluation_dense (q t : K) (hq : Function.Injective fun m : ℕ => q^m)
    (ht : t ≠ 0) (b : ℕ) (f : SymmetricFunction K)
    (h : ∀ D : YoungDiagram, b ≤ D.card → diagramEvaluation q t D f = 0) :
    f = 0 := by
  obtain ⟨m, hm⟩ := exists_support_bound f
  let N := m+1
  obtain ⟨p, rfl⟩ := exists_includeGenerators (supportedBelow_mono (Nat.le_succ m) hm)
  obtain ⟨g, rfl⟩ := terminalElementary_surjective q hq
    (finiteElementarySeries (fun i : Fin N => t^i.val)).coeff p
  have hg : g = 0 := by
    apply ordered_geometric_esymm_dense q hq (fun i => t^i.val) (fun i => pow_ne_zero _ ht) b
    intro a ha hb
    rw [← diagramEvaluation_terminalPolynomial q t a ha g]
    apply h
    rw [paddedRowDiagram_card]
    exact (hb 0).trans (Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ 0))
  rw [hg, map_zero, map_zero]

/-- The same separation argument holds after transposition, allowing either
parameter to have infinite multiplicative order. -/
theorem diagramEvaluation_dense_either (q t : K) (hq : q ≠ 0) (ht : t ≠ 0)
    (hi : (Function.Injective fun m : ℕ => q^m) ∨ (Function.Injective fun m : ℕ => t^m))
    (b : ℕ) (f : SymmetricFunction K)
    (h : ∀ D : YoungDiagram, b ≤ D.card → diagramEvaluation q t D f = 0) :
    f = 0 := by
  rcases hi with hi | hi
  · exact diagramEvaluation_dense q t hi ht b f h
  apply diagramEvaluation_dense t q hi hq b f
  intro D hD
  rw [← diagramEvaluation_transpose]
  exact h D.transpose (by simpa using hD)

end LeanSF

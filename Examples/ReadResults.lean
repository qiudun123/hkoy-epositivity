import Papers.HKOYEPositivity.Main

open LeanSF LeanSF.SymmetricFunction LeanSF.CoefficientField LeanSF.HKOYEPositivity

-- Count distinct multiline queues of the six-letter type in Section 2.
example : (MLQ.displaySet [0,2,2,3,0,1]).card = 84 :=
  MLQ.displaySet_eighty_four

-- Specializing the horizontal parameter to one recovers a single monomial.
example (w : List ℕ) : MLQ.queues 1 t w = ASEP.Z w :=
  MLQ.queue_monomial w

-- The degree-nine count includes every ordered pair of shapes.
example : (∑ μ : Nat.Partition 9, ∑ ν : Nat.Partition 9, (pairPaths μ ν).length) = 6773684 :=
  PathCount.nine

variable {n k : ℕ}

-- Compute an elementary coefficient with both parameters independent.
example (μ ν : Nat.Partition n) :
    let D := YoungDiagram.ofPartition μ
    (elementaryBasis RationalFunction n).repr ⟨macdonaldJ μ, macdonaldJ_isHomogeneous μ⟩ ν =
      pathSum q t D wordRow (orbitWords (D.rowLen 0) ν) :=
  elementary_pathSum μ ν

-- Obtain a natural polynomial and interpret every coefficient by marked paths.
example (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    ∃ p : Polynomial ℕ,
      naturalAt q p = (elementaryBasis RationalFunction n).repr (normalizedF μ k q) ν ∧
      ∀ j : ℕ, p.coeff j =
        Fintype.card {v : MarkedPath D k wordRow (orbitWords (D.rowLen 0) ν) // markWeight v.2 = j} := by
  obtain ⟨p, hp, _⟩ := hkoy μ ν hk
  exact ⟨p, hp, normalizedF_marks μ ν hk hp⟩

-- In the Schur basis the normalized coefficient also has a unique representative.
example (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    ∃! p : Polynomial ℕ, naturalAt q p =
      hallForm RationalFunction (normalizedF μ k q).val (schur RationalFunction ν) :=
  wilson μ ν hk

-- Recover the negative specialization from the Jack vector at minus one over k.
example (μ : Nat.Partition n) (hk : 1 ≤ k) :
    jackHat μ k = (k : ℝ)^n • jackJ μ (-1 / (k : ℝ)) :=
  jackHat_scale μ hk

-- Earlier draft supplement. In degree nine choose one integral lift and use it for every positive exponent.
example (μ ν : Nat.Partition 9) :
    ∃ p : Certificate.Poly,
      Certificate.realize p = hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ∧
      HasBlockExpansion 9 (extendCoeffs p) ∧
      ∀ r : ℕ, 1 ≤ r → ∃ w : Polynomial ℕ, p.eval (Polynomial.X ^ r) =
        (1 - Polynomial.X) ^ 9 * w.map (Nat.castRingHom ℤ) :=
  through_nine (n := 9) le_rfl μ ν

-- In every degree either Kostka condition gives the positive-power quotient.
example (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (h : kostkaNumber μ ν = 1 ∨ kostkaNumber ν.conjugate μ.conjugate = 1) :
    ∃ w : Polynomial ℕ, naturalAt q w =
      hallForm RationalFunction (macdonaldJAt μ q (q^k)) (schur RationalFunction ν) / (1-q)^n :=
  (haglund_iff μ ν k).mp (HaglundCase.kostka_one μ ν h k hk)

-- This degree-six pair has a block expansion. Fixed leg multiplicities are impossible.
example : BlockCase Six.part321 Six.part2211 ∧ ¬ FixedCase Six.part321 Six.part2211 := by
  refine ⟨block_through_nine (by decide) _ _, ?_⟩
  exact fun h => (Six.fixed_six_iff _ _).mp h (Or.inr ⟨rfl, rfl⟩)

-- Lemma 5.1 also recovers a permutation from equality.
example (μ ν : Nat.Partition n) (hk : 1 ≤ k)
    (he : normalizedF μ k q = normalizedF ν k q) :
    ∃ e : Equiv.Perm (Fin (n+1)), shifted ν k = shifted μ k ∘ e :=
  (normalizedF_eq_iff_shifted μ ν hk).mp he

-- Lemma 5.3 recovers every row gap from the cell inequalities.
example (D : YoungDiagram) (ha : ∀ u ∈ D, cellArm D u < k * cellHeight D u) (i : ℕ) :
    D.rowLen i ≤ D.rowLen (i+1) + k :=
  (row_gap_iff_arm_lt D k).mpr ha i

-- The first and last coefficients agree even when both vanish.
example (μ ν : Nat.Partition n) (hk : 1 ≤ k) :
    (positiveElementary μ ν hk).coeff 0 =
      (positiveElementary μ ν hk).coeff (reciprocitySpan μ k) := by
  simpa only [Nat.sub_zero] using positiveElementary_reciprocal μ ν hk 0 (Nat.zero_le _)

-- Use the boundary of both finite ranges from Section 6.
example (μ ν : Nat.Partition 11) :
    Certificate.Spectrum.Unimodal (positiveElementary μ ν (k := 5) (by decide)) :=
  positiveElementary_unimodal (by decide) μ ν (by decide) (by decide)

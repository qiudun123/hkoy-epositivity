module

public import Papers.HKOYEPositivity.ASEPIdentity
public import Papers.HKOYEPositivity.QueueDisplays

/-! # The actual finite ASEP basis and its unique inverse coefficients

All sums here are over words of the specified length and total size.
The inverse expansion is in the polynomial ring, retaining trailing
zeroes by recovering word vectors at a fixed length.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.MLQ

open ASEP CoefficientField

/-- The homogeneous polynomial basis over the two independent parameters. -/
noncomputable def queueBasis (n s : ℕ) :
    Module.Basis (Index n s) RationalFunction
      (MvPolynomial.homogeneousSubmodule (Fin s) RationalFunction n) :=
  finiteBasis asep_laws.homogeneous n s

theorem queueBasis_apply {n s : ℕ} (i : Index n s) :
    (queueBasis n s i).val = decode s (queues q t i.val) := by
  exact (finiteBasis_apply asep_laws.homogeneous i).trans (congrArg (decode s) (asep_apply _))

theorem queueBasis_polynomial {n s : ℕ} (i : Index n s) :
    MvPolynomial.rename Fin.val (queueBasis n s i).val =
      ((catalog i.val).map fun D =>
        displayWeight q t i.val D • mon (displayCounts i.val D)).sum := by
  rw [queueBasis_apply, rename_decode, realize_queues_catalog independent_admissible]
  exact fun _ hw => ((queues_homogeneous q t _ _ hw).1.trans (mem_block.mp i.property).1)

theorem coeff_zip {u v : List ℕ} (h : u.length = v.length) :
    ASEP.coeff asep (u.zip v) = asep.coord v (Z u) := by
  rw [ASEP.coeff, List.map_fst_zip h.le,
    List.map_snd_zip h.symm.le]

/-- Equation (17) for the actual queue polynomials. -/
theorem monomial_expansion (w : List ℕ) :
    mon w = ∑ i : Index w.sum w.length,
      ASEP.coeff asep (w.zip i.val) • realize (queues q t i.val) := by
  have hs : (Z w : Space RationalFunction).support ⊆ block w.sum w.length := by
    simp [Z,mem_block]
  have he := expand_block asep_laws.homogeneous hs
  rw [Finset.sum_subtype (p := fun v => v ∈ block w.sum w.length) _ (fun _ => Iff.rfl)] at he
  have hm := congrArg realize he.symm
  rw [realize_Z, map_sum] at hm
  refine hm.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [map_smul,asep_apply,coeff_zip (mem_block.mp i.property).1.symm]

theorem monomial_coefficients (w : List ℕ) (c : Index w.sum w.length → RationalFunction)
    (h : mon w = ∑ i : Index w.sum w.length, c i • realize (queues q t i.val)) :
    c = fun i => ASEP.coeff asep (w.zip i.val) := by
  have he := congrArg (recover w.length) h
  rw [recover_mon rfl, map_sum] at he
  have hv (i : Index w.sum w.length) :
      recover w.length (realize (queues q t i.val)) = asep i.val := by
    rw [asep_apply, recover_realize]
    exact fun _ hw => ((queues_homogeneous q t _ _ hw).1.trans (mem_block.mp i.property).1)
  funext i
  rw [coeff_zip (mem_block.mp i.property).1.symm,he,map_sum]
  simp only [map_smul,hv,coord_self,smul_eq_mul,← Subtype.ext_iff]
  simp

theorem monomial_unique (w : List ℕ) :
    ∃! c : Index w.sum w.length → RationalFunction,
      mon w = ∑ i : Index w.sum w.length, c i • realize (queues q t i.val) :=
  ⟨_,monomial_expansion w,monomial_coefficients w⟩

/-- All three exchange cases on the polynomial of queues. -/
theorem queue_exchange (L R : List ℕ) (a b : ℕ) :
    T q L.length (realize (queues q t (L ++ a :: b :: R))) =
      if b < a then realize (queues q t (L ++ b :: a :: R))
      else if a = b then q • realize (queues q t (L ++ a :: b :: R))
      else (q-1) • realize (queues q t (L ++ a :: b :: R)) +
        q • realize (queues q t (L ++ b :: a :: R)) := by
  simp only [← asep_apply]
  split
  · exact asep_laws.descending L R a b (by assumption)
  split
  · rename_i he
    subst b
    exact asep_laws.equal _ _ _
  · exact asep_laws.ascending _ _ _ _ (by omega)

theorem queue_cycle (L : List ℕ) (a : ℕ) :
    MvPolynomial.aeval (rotatedVar t L.length) (realize (queues q t (a :: L))) =
      t^a • realize (queues q t (L ++ [a])) := by
  simpa only [asep_apply] using asep_laws.polynomial_cycle L a

theorem queue_delete (L R : List ℕ) (a : ℕ) :
    MvPolynomial.aeval (deletedVar L.length) (realize (queues q t (L ++ a :: R))) =
      if a = 0 then realize (queues q t (L ++ R)) else 0 := by
  simpa only [asep_apply] using asep_laws.polynomial_delete L R a

theorem queue_lower {w : List ℕ} (h : ∀ a ∈ w, 0 < a) :
    realize (queues q t w) =
      (∏ i ∈ Finset.range w.length, MvPolynomial.X i) * realize (queues q t (w.map Nat.pred)) := by
  simpa only [asep_apply] using asep_laws.polynomial_lower h


end LeanSF.HKOYEPositivity.MLQ

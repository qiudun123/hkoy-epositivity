module

public import Papers.HKOYEPositivity.SpectrumRows
public import Papers.HKOYEPositivity.SpectrumRising

/-! # From the finite checks to unimodality of the actual elementary coordinates

The first two tests identify the table at independent parameters. The last
test is applied to every entry, including every identically zero entry.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Spectrum


/-- Complete checks for one row of a table of degree n. -/
def CheckedRow (n : ℕ) (μ : Shape) (zs ys : List Code) : Prop :=
  rowForm n μ zs = true ∧ EitherOrder n μ zs ys ∧
    zs.all (checkRising n μ) = true

/-- Every partition in the degree is tested, together with the
conjugate row from the same table. -/
def Complete (n : ℕ) (T : Shape → List Code) : Prop :=
  ∀ μ ∈ partitionLists n, CheckedRow n μ (T μ) (T (transposeShape μ))

theorem Complete.identifies {n : ℕ} {T : Shape → List Code} (h : Complete n T)
    (hn : n ≤ 11) : Identifies n (decode n T) :=
  identifies_of_rows hn (fun μ hm => (h μ hm).1) (fun μ hm => (h μ hm).2.1)

theorem Complete.unimodal {n k : ℕ} {T : Shape → List Code} (h : Complete n T)
    (hn : n ≤ 11) (μ ν : Nat.Partition n) (hk : 1 ≤ k) (hk' : k ≤ 5) :
    Unimodal (positiveElementary μ ν hk) := by
  have hc := h _ (partitionRows_mem μ)
  refine checkRising_sound μ ν hk hk' _ ((h.identifies hn).eq hn μ ν) ?_
  apply List.all_eq_true.mp hc.2.2
  have hm := List.mem_map_of_mem (f := selectCode n (T (partitionRows μ))) (partitionRows_mem ν)
  rw [map_selectCode _ _ (rowForm_size hc.1).1] at hm
  exact hm

end LeanSF.HKOYEPositivity.Certificate.Spectrum

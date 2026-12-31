module

public import Papers.HKOYEPositivity.WordPolynomial
public import SymmetricFunctions.Core.Macdonald

/-! # Shapes of finite words

Read a homogeneous monomial as a word, including all zero entries.
The partition of its exponent is exactly the multiset of nonzero
letters. This realizes the orbit sum for the monomial symmetric basis.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.ASEP

variable {n s : ℕ} {K : Type*} [Field K]

theorem ofFn_shape (d : Fin s →₀ ℕ) (hd : d.degree = n) :
    ((List.ofFn d : List ℕ) : Multiset ℕ).filter (· ≠ 0) =
      (Nat.Partition.ofSym (exponentSym d hd)).parts := by
  rw [exponentSym_partition_parts, ← Fin.univ_val_map, Multiset.filter_map]
  have he : (Finset.univ : Finset (Fin s)).val.filter (fun j => d j ≠ 0) = d.support.val := by
    rw [← Finset.filter_val]
    congr 1
    ext i
    simp
  exact congrArg (Multiset.map (fun j => d j)) he

theorem ofFn_orbit (d : Fin s →₀ ℕ) (hd : d.degree = n) (μ : Nat.Partition n) :
    List.ofFn d ∈ orbitWords s μ ↔ Nat.Partition.ofSym (exponentSym d hd) = μ := by
  rw [mem_orbitWords, List.length_ofFn, sum_ofFn, hd, ofFn_shape _ hd]
  simp only [true_and, Nat.Partition.ext_iff]

theorem orbit_unique {w : List ℕ} {μ ν : Nat.Partition n} (h : w ∈ orbitWords s μ)
    (h' : w ∈ orbitWords s ν) : μ = ν :=
  Nat.Partition.ext ((mem_orbitWords.mp h).2.2.symm.trans (mem_orbitWords.mp h').2.2)

theorem orbit_block {w : List ℕ} {μ : Nat.Partition n} (h : w ∈ orbitWords s μ) :
    w ∈ block n s := mem_block.mpr ⟨(mem_orbitWords.mp h).1, (mem_orbitWords.mp h).2.1⟩

theorem block_orbit {w : List ℕ} (h : w ∈ block n s) : ∃ μ : Nat.Partition n, w ∈ orbitWords s μ := by
  obtain ⟨hl,hs⟩ := mem_block.mp h
  have hd := (exponent_degree hl).trans hs
  exact ⟨Nat.Partition.ofSym (exponentSym _ hd),
    by simpa only [ofFn_exponent hl] using (ofFn_orbit _ hd _).mpr rfl⟩

theorem encode_msymm_apply (μ : Nat.Partition n) (w : List ℕ) :
    encode s (MvPolynomial.msymm (Fin s) K μ) w =
      if w ∈ orbitWords s μ then 1 else 0 := by
  classical
  by_cases hw : w ∈ block n s
  · obtain ⟨hl,hs⟩ := mem_block.mp hw
    have hd := (exponent_degree hl).trans hs
    have ho := ofFn_orbit _ hd μ
    rw [ofFn_exponent hl] at ho
    have he := encode_apply (MvPolynomial.msymm (Fin s) K μ) (exponent s w)
    rw [ofFn_exponent hl] at he
    rw [he]
    have hc := coeff_msymm_of_sym (R := K) (exponentSym _ hd) μ
    rw [exponentSym_exponent] at hc
    simpa only [ho] using hc
  · rw [ite_eq_right (fun h => hw (orbit_block h))]
    exact Finsupp.notMem_support_iff.mp fun h => hw (encode_homogeneous (msymm_isHomogeneous μ) h)

theorem encode_msymm (s : ℕ) (μ : Nat.Partition n) :
    encode s (MvPolynomial.msymm (Fin s) K μ) = ∑ w ∈ (orbitWords s μ).toFinset, Z w := by
  ext w
  rw [encode_msymm_apply, Finsupp.finsetSum_apply]
  simp only [Z, Finsupp.single_apply, Finset.sum_ite_eq', List.mem_toFinset]

theorem msymm_orbit (s : ℕ) (μ : Nat.Partition n) :
    MvPolynomial.msymm (Fin s) K μ =
      ∑ w ∈ (orbitWords s μ).toFinset, MvPolynomial.monomial (exponent s w) 1 := by
  rw [← decode_encode (MvPolynomial.msymm (Fin s) K μ), encode_msymm, map_sum]
  exact Finset.sum_congr rfl fun _ _ => decode_Z _ _


end LeanSF.HKOYEPositivity.ASEP

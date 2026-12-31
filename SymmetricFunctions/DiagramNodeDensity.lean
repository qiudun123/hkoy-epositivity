module

public import SymmetricFunctions.Stable
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring

/-! # Density of ordered geometric nodes over an arbitrary field -/

@[expose] public section

namespace LeanSF

variable {K : Type*} [Field K]

/-- A polynomial which vanishes on infinitely many single-coordinate updates
also vanishes at the original point. -/
theorem mvPolynomial_zero_of_updates {ι : Type*} [DecidableEq ι] (p : MvPolynomial ι K)
    (x : ι → K) (i : ι) {s : Set K} (hs : s.Infinite)
    (h : ∀ z ∈ s, MvPolynomial.aeval (Function.update x i z) p = 0) :
    MvPolynomial.aeval x p = 0 := by
  let y : ι → Polynomial K := Function.update (fun j => Polynomial.C (x j)) i Polynomial.X
  let P := MvPolynomial.aeval y p
  have he (z : K) : P.eval z = MvPolynomial.aeval (Function.update x i z) p := by
    have hg : (Polynomial.aeval z).comp (MvPolynomial.aeval y) =
        MvPolynomial.aeval (Function.update x i z) := by
      ext j : 1
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      by_cases hj : j = i <;> simp [y, hj]
    exact (congrFun (Polynomial.coe_aeval_eq_eval z).symm _).trans (DFunLike.congr_fun hg p)
  have hp : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hs.mono
    intro z hz
    change P.eval z = Polynomial.eval z 0
    rw [he, h z hz, Polynomial.eval_zero]
  have hx := he (x i)
  rw [Function.update_eq_self, hp, Polynomial.eval_zero] at hx
  exact hx.symm

/-- Even under the decreasing-order and common lower-bound restrictions
on the exponents, geometric points form a Zariski-dense grid. -/
theorem ordered_geometric_nodes_dense {N : ℕ} (q : K)
    (hq : Function.Injective fun m : ℕ => q^m)
    (w : Fin N → K) (hw : ∀ i, w i ≠ 0) (b : ℕ) (p : MvPolynomial (Fin N) K)
    (h : ∀ a : Fin N → ℕ, Antitone a → (∀ i, b ≤ a i) →
      MvPolynomial.aeval (fun i => q ^ a i * w i) p = 0) :
    p = 0 := by
  have key (k : ℕ) (a : Fin N → ℕ) (ha : AntitoneOn a {i | k ≤ i.val})
      (hb : ∀ i, b ≤ a i) (x : Fin N → K) (hx : ∀ i, k ≤ i.val → x i = q ^ a i * w i) :
      MvPolynomial.aeval x p = 0 := by
    induction k generalizing a x with
    | zero =>
      have he : x = (fun i => q ^ a i * w i) := funext fun i => hx i (Nat.zero_le _)
      rw [he]
      exact h a (fun i j hij => ha (Nat.zero_le i.val) (Nat.zero_le j.val) hij) hb
    | succ k ih =>
      by_cases hk : k < N
      · let i : Fin N := ⟨k, hk⟩
        let c := b + ∑ j, a j
        have hi : Function.Injective fun m : ℕ => q^(c+m) * w i := by
          intro u v huv
          exact Nat.add_left_cancel (hq (mul_right_cancel₀ (hw i) huv))
        apply mvPolynomial_zero_of_updates p x i (Set.infinite_range_of_injective hi)
        rintro _ ⟨m,rfl⟩
        refine ih (Function.update a i (c+m)) ?_ ?_ _ ?_
        · intro j hj l hl hjl
          change k ≤ j.val at hj
          change k ≤ l.val at hl
          by_cases hl' : l = i
          · have hj' : j = i := Fin.ext (le_antisymm
              (hl' ▸ (Fin.le_def.mp hjl)) hj)
            rw [hj', hl']
          rw [Function.update_of_ne hl']
          by_cases hj' : j = i
          · rw [hj', Function.update_self]
            have hle : a l ≤ ∑ u, a u :=
              Finset.single_le_sum (fun u _ => Nat.zero_le (a u)) (Finset.mem_univ l)
            unfold c
            omega
          rw [Function.update_of_ne hj']
          exact ha (show k+1 ≤ j.val by
            have : j.val ≠ k := fun h' => hj' (Fin.ext h')
            omega) (show k+1 ≤ l.val by
            have : l.val ≠ k := fun h' => hl' (Fin.ext h')
            omega) hjl
        · intro j
          by_cases hj : j = i
          · rw [hj, Function.update_self]
            unfold c
            omega
          rw [Function.update_of_ne hj]
          exact hb j
        · intro j hj
          by_cases hj' : j = i
          · rw [hj', Function.update_self, Function.update_self]
          rw [Function.update_of_ne hj', Function.update_of_ne hj']
          have : j.val ≠ k := fun h' => hj' (Fin.ext h')
          exact hx j (by omega)
      · exact ih a (fun i hi => by change k ≤ i.val at hi; omega) hb x
          (fun i hi => by omega)
  let : Infinite K := Infinite.of_injective _ hq
  apply MvPolynomial.funext
  intro x
  rw [map_zero, ← MvPolynomial.aeval_eq_eval]
  exact key N (fun _ => b) (fun _ _ _ _ _ => le_rfl) (fun _ => le_rfl) x (fun i hi => by omega)

/-- Elementary symmetric coordinates at the ordered geometric nodes are dense,
including over fields of positive characteristic. -/
theorem ordered_geometric_esymm_dense {N : ℕ} (q : K)
    (hq : Function.Injective fun m : ℕ => q^m)
    (w : Fin N → K) (hw : ∀ i, w i ≠ 0) (b : ℕ) (p : MvPolynomial (Fin N) K)
    (h : ∀ a : Fin N → ℕ, Antitone a → (∀ i, b ≤ a i) →
      MvPolynomial.aeval (fun j : Fin N => MvPolynomial.aeval (fun i => q ^ a i * w i)
        (MvPolynomial.esymm (Fin N) K (j.val+1))) p = 0) :
    p = 0 := by
  apply MvPolynomial.esymmAlgHom_fin_injective K (m := N) le_rfl
  rw [map_zero]
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgHom_apply]
  apply ordered_geometric_nodes_dense q hq w hw b
  intro a ha hb
  let y := fun i => q ^ a i * w i
  have he : (MvPolynomial.aeval y).comp
      (MvPolynomial.aeval fun j : Fin N => MvPolynomial.esymm (Fin N) K (j.val+1)) =
      MvPolynomial.aeval (fun j : Fin N =>
        MvPolynomial.aeval y (MvPolynomial.esymm (Fin N) K (j.val+1))) := by
    ext j : 1
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  exact (DFunLike.congr_fun he p).trans (h a ha hb)

end LeanSF

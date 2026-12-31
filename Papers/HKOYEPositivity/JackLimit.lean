module

public import Papers.HKOYEPositivity.JackTerm
public import Papers.HKOYEPositivity.Marked
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The two Jack limits and their change of variable

All limits are over punctured real neighborhoods.  Near one the real
power and the negative integer power give inverse substitutions.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity

open Filter Topology Finset FiniteGeometric

namespace Jack

theorem eventually_positive : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), 0 < x :=
  (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds

theorem eventually_not_one : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), x ≠ 1 :=
  eventually_mem_nhdsWithin

theorem negative_power (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ (-(k : ℤ))) (𝓝[≠] 1) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[≠] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [zpow_neg, zpow_natCast, one_pow, inv_one] using
    (h.pow k).inv₀ (pow_ne_zero k one_ne_zero)

theorem negative_power_ne {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) (h : x ≠ 1) :
    x ^ (-(k : ℤ)) ≠ 1 := by
  rw [zpow_neg, zpow_natCast, inv_ne_one]
  intro he
  exact h ((pow_left_inj₀ hx.le zero_le_one (by omega : k ≠ 0)).mp
    (he.trans (one_pow k).symm))

theorem negative_power_punctured {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ => x ^ (-(k : ℤ))) (𝓝[≠] 1) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨negative_power k, ?_⟩
  filter_upwards [eventually_positive, eventually_not_one] with x hx hn
  exact negative_power_ne hk hx hn

theorem change_variable {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    (x ^ (-(k : ℤ))) ^ (-1 / (k : ℝ)) = x := by
  have hn : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [← Real.rpow_neg_natCast, ← Real.rpow_mul hx.le, neg_mul, mul_div_cancel₀ _ hn,
    neg_neg, Real.rpow_one]

/-- The exact ratio at every nonsingular value of q. -/
theorem scale_ratio (k : ℕ) {q : ℝ} (hq : q ≠ 0) (hn : q ≠ 1) :
    (1 - q ^ (-(k : ℤ))) / (q-1) = q ^ (-(k : ℤ)) * qInteger q k := by
  rw [div_eq_iff (sub_ne_zero.mpr hn), mul_assoc, qInteger, geom_sum_mul, zpow_neg,
    zpow_natCast, mul_sub, inv_mul_cancel₀ (pow_ne_zero k hq), mul_one]

theorem qInteger_limit (k : ℕ) :
    Tendsto (fun x : ℝ => qInteger x k) (𝓝[≠] 1) (𝓝 (k : ℝ)) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[≠] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [one_pow, Finset.sum_const, card_range, nsmul_eq_mul, mul_one, qInteger] using
    tendsto_finsetSum (f := fun i (x : ℝ) => x ^ i) (a := fun i => (1 : ℝ) ^ i)
      (Finset.range k) (fun i _ => h.pow i)

theorem scale_ratio_limit (k : ℕ) :
    Tendsto (fun x : ℝ => (1 - x ^ (-(k : ℤ))) / (x-1)) (𝓝[≠] 1) (𝓝 (k : ℝ)) := by
  have hs := (negative_power k).mul (qInteger_limit k)
  rw [one_mul] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_positive, eventually_not_one] with x hx hn
  exact (scale_ratio k hx.ne' hn).symm

/-- Transfer a limit along t=q⁻ᵏ without evaluating at the puncture. -/
theorem transfer {k n : ℕ} (hk : 1 ≤ k) (F : ℝ → ℝ → ℝ) (v : ℝ)
    (h : Tendsto (fun t : ℝ => F (t ^ (-1 / (k : ℝ))) t / (1-t)^n)
      (𝓝[≠] 1) (𝓝 v)) :
    Tendsto (fun q : ℝ => F q (q ^ (-(k : ℤ))) / (q-1)^n)
      (𝓝[≠] 1) (𝓝 ((k : ℝ)^n * v)) := by
  refine (((scale_ratio_limit k).pow n).mul (h.comp (negative_power_punctured hk))).congr' ?_
  filter_upwards [eventually_positive, eventually_not_one] with q hq hn
  dsimp only [Function.comp_apply]
  rw [change_variable hk hq, div_pow, mul_comm, div_mul_div_cancel₀
    (pow_ne_zero _ (sub_ne_zero.mpr (negative_power_ne hk hq hn).symm))]

end Jack

/-- When the gaps are bounded, the signed formula is literally the
natural cardinality of marked paths. -/
theorem scale_jack_marked {α : Type*} (D : YoungDiagram) {k : ℕ} (hk : 1 ≤ k)
    (toRow : α → ℕ → ℕ) {orbit : List α} (ho : orbit.Nodup)
    (gap : ∀ u ∈ D, cellArm D u ≤ k * cellHeight D u) :
    (k : ℝ) ^ D.card * jackPathSum (-1 / (k : ℝ)) D toRow orbit =
      Fintype.card (MarkedPath D k toRow orbit) := by
  have hn : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have ha : (k : ℝ) * (-1 / (k : ℝ)) = -1 := mul_div_cancel₀ _ hn
  rw [scale_jackPathSum _ _ ha, marked_card D k toRow ho]
  simp only [Nat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro u hu
  have hg := gap u (Finset.mem_sdiff.mp hu).1
  rw [Nat.cast_sub hg, Nat.cast_mul]

namespace Jack

/-- The unused cell limit, with an arbitrary real exponent. -/
theorem real_power_limit (a : ℝ) :
    Tendsto (fun t : ℝ => (1 - t ^ a) / (1-t)) (𝓝[≠] 1) (𝓝 a) := by
  have hd : HasDerivAt (fun t : ℝ => t ^ a) a 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := a) (x := 1) (Or.inl one_ne_zero)
  apply (hasDerivAt_iff_tendsto_slope.mp hd).congr
  intro t
  rw [slope_def_field, Real.one_rpow, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- The single factor of a used cell, in the form displayed in Remark 5.7. -/
theorem real_exit_limit (a b : ℝ) :
    Tendsto (fun t : ℝ => (t ^ a - 1) * t ^ b / (1-t)) (𝓝[≠] 1) (𝓝 (-a)) := by
  have he : Tendsto (fun t : ℝ => t ^ b) (𝓝[≠] 1) (𝓝 1) := by
    simpa only [Real.one_rpow] using (Real.hasDerivAt_rpow_const (p := b) (x := 1)
      (Or.inl one_ne_zero)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(1 : ℝ)}ᶜ))
  have ht := (real_power_limit a).neg.mul he
  rw [mul_one] at ht
  apply ht.congr
  intro t
  rw [← neg_div, neg_sub, div_mul_eq_mul_div]

theorem hook_limit (a : ℝ) (D : YoungDiagram) (u : ℕ × ℕ) :
    Tendsto (fun t : ℝ => hookFactor (t ^ a) t D u / (1-t)) (𝓝[≠] 1)
      (𝓝 (a * (cellArm D u : ℝ) + (cellHeight D u : ℝ))) := by
  apply (real_power_limit _).congr'
  filter_upwards [eventually_positive] with t ht
  rw [Real.rpow_add ht, Real.rpow_mul_natCast ht.le, Real.rpow_natCast, hookFactor]

theorem exit_limit (a : ℝ) (e : Exit) :
    Tendsto (fun t : ℝ => exitFactor (t ^ a) t e / (1-t)) (𝓝[≠] 1) (𝓝 (-a)) := by
  apply (real_exit_limit a (a * e.beta + ↑(e.epsilon * e.h))).congr'
  filter_upwards [eventually_positive] with t ht
  rw [Real.rpow_add ht, Real.rpow_mul_natCast ht.le, Real.rpow_natCast, exitFactor, mul_assoc]

theorem used_limit (a : ℝ) (es : List Exit) :
    Tendsto (fun t : ℝ => pathWeight (exitFactor (t ^ a) t) es / (1-t)^es.length)
      (𝓝[≠] 1) (𝓝 ((-a)^es.length)) := by
  induction es with
  | nil => simp [pathWeight]
  | cons e es ih =>
    simp only [pathWeight, List.map_cons, List.prod_cons, List.length_cons, pow_succ',
      mul_div_mul_comm] at ih ⊢
    exact (exit_limit a e).mul ih

theorem unused_limit (a : ℝ) (D : YoungDiagram) (es : List Exit) :
    Tendsto (fun t : ℝ =>
      (∏ u ∈ unused D es, hookFactor (t ^ a) t D u) / (1-t)^(unused D es).card)
      (𝓝[≠] 1) (𝓝 (∏ u ∈ unused D es, (a * (cellArm D u : ℝ) + (cellHeight D u : ℝ)))) := by
  have ht := tendsto_finsetProd
    (f := fun u (t : ℝ) => hookFactor (t ^ a) t D u / (1-t))
    (a := fun u => a * (cellArm D u : ℝ) + (cellHeight D u : ℝ)) (unused D es)
    (fun u _ => hook_limit a D u)
  simpa only [Finset.prod_div_distrib, Finset.prod_const] using ht

end Jack

theorem Trace.jack_limit (a : ℝ) {D : YoungDiagram} {b : Bool} {m : ℕ}
    {W : Columns} {es : List Exit} (p : Trace b m W es) (s : Profile D m W) :
    Tendsto (fun t : ℝ => pathTerm (t ^ a) t D es / (1-t)^D.card)
      (𝓝[≠] 1) (𝓝 (jackPathTerm a D es)) := by
  rw [jackPathTerm, mul_comm]
  simp only [pathTerm, ← p.unused_add_length s, pow_add, mul_div_mul_comm]
  exact (Jack.unused_limit a D es).mul (Jack.used_limit a es)

/-- Remark 5.7. The limiting parameter may be any real number. -/
theorem jack_limit {α : Type*} (a : ℝ) (D : YoungDiagram)
    (toRow : α → ℕ → ℕ) (orbit : List α) :
    Tendsto (fun t : ℝ => pathSum (t ^ a) t D toRow orbit / (1-t)^D.card)
      (𝓝[≠] 1) (𝓝 (jackPathSum a D toRow orbit)) := by
  have h := tendsto_list_sum
    (f := fun (p : α × List Exit) (t : ℝ) => pathTerm (t ^ a) t D p.2 / (1-t)^D.card)
    (a := fun p => jackPathTerm a D p.2) (orbitPaths D toRow orbit)
    (fun ⟨w,es⟩ hp => Trace.jack_limit a (mem_orbitPaths.mp hp).2
      (initialColumns_profile D (toRow w)))
  simpa only [pathSum, jackPathSum, div_eq_mul_inv, List.sum_map_mul_right] using h

/-- The negative power limit and the usual Jack normalization agree
after multiplication by k to the size of the diagram. -/
theorem jack_negative_limit {α : Type*} {k : ℕ} (hk : 1 ≤ k) (D : YoungDiagram)
    (toRow : α → ℕ → ℕ) (orbit : List α) :
    Tendsto (fun q : ℝ => pathSum q (q ^ (-(k : ℤ))) D toRow orbit / (q-1)^D.card)
      (𝓝[≠] 1) (𝓝 ((k : ℝ)^D.card * jackPathSum (-1 / (k : ℝ)) D toRow orbit)) :=
  Jack.transfer hk (fun q t => pathSum q t D toRow orbit) _
    (jack_limit (-1 / (k : ℝ)) D toRow orbit)

/-- The signed expression before replacing the diagram by its sorted one. -/
theorem jack_signed_limit {α : Type*} {k : ℕ} (hk : 1 ≤ k) (D : YoungDiagram)
    (toRow : α → ℕ → ℕ) (orbit : List α) :
    Tendsto (fun q : ℝ => pathSum q (q ^ (-(k : ℤ))) D toRow orbit / (q-1)^D.card)
      (𝓝[≠] 1) (𝓝 ((orbitPaths D toRow orbit).map (fun p =>
        ∏ u ∈ unused D p.2, ((k : ℝ) * cellHeight D u - (cellArm D u : ℝ)))).sum) := by
  have hn : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have ha : (k : ℝ) * (-1 / (k : ℝ)) = -1 := mul_div_cancel₀ _ hn
  rw [← scale_jackPathSum _ _ ha]
  exact jack_negative_limit hk D toRow orbit

/-- The sorted diagram yields an actual count, including the empty orbit. -/
theorem jack_marked_limit {α : Type*} {n k : ℕ} (μ : Nat.Partition n)
    (hk : 1 ≤ k) (toRow : α → ℕ → ℕ) {orbit : List α} (ho : orbit.Nodup) :
    let D := YoungDiagram.ofPartition (sigma μ hk)
    Tendsto (fun q : ℝ => pathSum q (q ^ (-(k : ℤ))) D toRow orbit / (q-1)^n)
      (𝓝[≠] 1) (𝓝 (Fintype.card (MarkedPath D k toRow orbit) : ℝ)) := by
  let D := YoungDiagram.ofPartition (sigma μ hk)
  have hg : ∀ u ∈ D, cellArm D u ≤ k * cellHeight D u :=
    fun u hu => (sigma_arm_lt μ hk u hu).le
  have ht := jack_negative_limit hk D toRow orbit
  rw [scale_jack_marked D hk toRow ho hg, show D.card = n from YoungDiagram.card_ofPartition _] at ht
  exact ht

/-- The factor q to kN in F tends to one. Thus the normalized
negative-power limit is the value at one of any polynomial witness for
the normalized coefficient. -/
theorem jack_of_polynomial {k n N : ℕ} (F : ℝ → ℝ → ℝ)
    (P : Polynomial ℝ)
    (he : ∀ᶠ q : ℝ in 𝓝[≠] 1, q ^ (k*N) * F q (q ^ (-(k : ℤ))) = (q-1)^n * P.eval q) :
    Tendsto (fun q : ℝ => F q (q ^ (-(k : ℤ))) / (q-1)^n) (𝓝[≠] 1) (𝓝 (P.eval 1)) := by
  have hv := (P.continuous.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {(1 : ℝ)}ᶜ))
  have ht := (Jack.negative_power (k*N)).mul hv
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [he, Jack.eventually_positive, Jack.eventually_not_one] with q h hp hne
  have hn : q^(k*N) ≠ 0 := pow_ne_zero _ hp.ne'
  have hd : (q-1)^n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
  rw [zpow_neg, zpow_natCast, ← div_eq_inv_mul, div_eq_div_iff hn hd,
    mul_comm, ← h, mul_comm]

/-- A normalized equality with the sorted diagram suffices to pass
from its marked count to the original, unsorted coefficient. -/
theorem jack_sorted_count {α : Type*} {n k : ℕ} (μ : Nat.Partition n) (hk : 1 ≤ k)
    (F : ℝ → ℝ → ℝ) (toRow : α → ℕ → ℕ) {orbit : List α} (ho : orbit.Nodup)
    (he : let D := YoungDiagram.ofPartition (sigma μ hk)
      ∀ᶠ q : ℝ in 𝓝[≠] 1,
        q ^ (k * rowWeight (YoungDiagram.ofPartition μ)) * F q (q ^ (-(k : ℤ))) =
        q ^ (k * rowWeight D) * pathSum q (q ^ (-(k : ℤ))) D toRow orbit) :
    Tendsto (fun q : ℝ => F q (q ^ (-(k : ℤ))) / (q-1)^n)
      (𝓝[≠] 1) (𝓝 (Fintype.card (MarkedPath
        (YoungDiagram.ofPartition (sigma μ hk)) k toRow orbit) : ℝ)) := by
  let D := YoungDiagram.ofPartition (sigma μ hk)
  let N := k * rowWeight (YoungDiagram.ofPartition μ)
  have hq : Tendsto (fun x : ℝ => x) (𝓝[≠] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (Jack.negative_power N).mul
    ((hq.pow (k*rowWeight D)).mul (jack_marked_limit μ hk toRow ho))
  rw [one_pow, one_mul, one_mul] at h
  apply h.congr'
  filter_upwards [he, Jack.eventually_positive] with q hq' hp
  rw [zpow_neg, zpow_natCast, ← mul_div_assoc, ← mul_div_assoc,
    show q ^ (k*rowWeight D) * pathSum q (q ^ (-(k : ℤ))) D toRow orbit =
      q ^ N * F q (q ^ (-(k : ℤ))) from hq'.symm, inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]

end LeanSF.HKOYEPositivity

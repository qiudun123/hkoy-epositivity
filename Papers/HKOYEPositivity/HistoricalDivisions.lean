module

public import Papers.HKOYEPositivity.InitialPieces

/-! # The earlier draft's two stages of division through degree nine

First take the common binomials to exhaustion subject to grouping. Then
restore the specified ordinary factors, retaining the same positive part.
The final equation is the checked residual equation. The generic statement
also covers the direct cases with no restoration or residual search.
-/

@[expose] public section

namespace LeanSF.HKOYEPositivity.Certificate.Statistics

open SymmetricFunction CoefficientField

/-- The ordinary binomial represented by (e,b) is eligible as a divisor. -/
def Eligible (e : ℤ) (b : ℕ) : Prop :=
  0 < b ∧ (0 ≤ e → Nat.Coprime e.toNat b)

/-- The numerical test describes exactly the two families in the earlier draft. -/
theorem eligible_iff (e : ℤ) (b : ℕ) : Eligible e b ↔ divisorTest (e,b) = true := by
  simp only [Eligible, divisorTest, decide_eq_true_eq, Nat.Coprime]
  by_cases he : 0 ≤ e
  · simp [he]
  · simp [he, lt_of_not_ge he]

/-- An exact division with no further eligible divisor compatible with
regrouping the entire multiset into blocks. -/
def Exhaustive (p : Poly) (l : List Block) (r : Poly) : Prop :=
  p = (normalizedProduct l).poly * r ∧
  (∀ a ∈ divisors l, Eligible a.1 a.2) ∧
  ∀ (e : ℤ) (b : ℕ), Eligible e b → ∀ L : List Block,
    ((e,b) :: divisors l).Perm (divisors L) → ¬ (factor b e).poly ∣ r

/-- For each final split, the initial grouping and quotient are recovered
together with both restoration identities and the exhaustion property. -/
theorem split_initial {n : ℕ} (μ ν : Nat.Partition n) (s : Split)
    (hk : (shapeKey μ ν, s) ∈ splits) :
    ∃ u : Initial,
      Exhaustive (schurPolynomial μ ν) u.blocks (u.quotient s).poly ∧
      (∀ a ∈ u.restored, 0 < a) ∧
      (divisors u.blocks).Perm (divisors (entry (shapeKey μ ν)).common ++ u.putBack) ∧
      (sparse s.signed).poly = u.restoreProduct.poly * (sparse u.signed).poly ∧
      (multiplier s.positive).poly * (sparse s.signed).poly =
        u.restoreProduct.poly * (u.quotient s).poly ∧
      totalLength u.blocks =
        totalLength (entry (shapeKey μ ν)).common + u.restored.length := by
  have hs : shapeKey μ ν ∈ residuals := by
    rw [← split_keys]
    exact List.mem_map.mpr ⟨_,hk,rfl⟩
  have hm := hk
  rw [← initial_keys] at hm
  obtain ⟨⟨p,u⟩,hu,he⟩ := List.mem_map.mp hm
  change p = _ at he
  subst p
  have hc := List.all_eq_true.mp initial_checked _ hu
  have hq := List.all_eq_true.mp exhausted_checked _ hu
  have hp := Initial.initial_eq μ ν hk hc
  have hn : (u.quotient s).poly ≠ 0 := fun hz =>
    selected_ne_zero μ ν (List.mem_filter.mp hs).1 (hp.trans (by rw [hz, mul_zero]))
  simp only [Initial.checkInitial, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have ht : (sparse s.signed).poly = u.restoreProduct.poly * (sparse u.signed).poly :=
    (Expr.eq_of_agrees hc.2).symm
  refine ⟨u, ⟨hp, fun a ha => (eligible_iff _ _).mpr (hc.1.1.1 a ha),
    fun e b h _ hg => Initial.exhausted hq hn ((eligible_iff e b).mp h) hg⟩,
    hc.1.1.2, hc.1.2, ht, ?_, ?_⟩
  · rw [ht]
    exact mul_left_comm _ _ _
  · have hl : u.putBack.length = u.restored.length := by
      simp [Initial.putBack]
    simpa only [List.length_append, divisors_length, hl] using hc.1.2.length_eq

/-- Direct division already exhausts all possible factors and has no
remaining length to allocate to a linear program. -/
theorem direct_initial {n : ℕ} (μ ν : Nat.Partition n)
    (hk : shapeKey μ ν ∈ selected.filter direct) :
    let E := entry (shapeKey μ ν)
    totalLength E.common = n ∧
      Exhaustive (schurPolynomial μ ν) E.common (fromNatural (naturalMultiplier E.scale)) := by
  refine ⟨of_decide_eq_true (List.mem_filter.mp hk).2, (direct_remainder μ ν hk).2,
    fun a ha => (eligible_iff _ _).mpr ?_, fun e b _ _ _ => direct_exhausted μ ν hk b e⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp divisors_checked _
    (List.mem_filter.mp hk).1) a ha

/-- Every nonzero coefficient in degrees two through nine has an initial
division exhausted under the grouping condition. -/
theorem initial_division {n : ℕ} (h₂ : 2 ≤ n) (h₉ : n ≤ 9) (μ ν : Nat.Partition n)
    (hne : hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ≠ 0) :
    ∃ l r, Exhaustive (schurPolynomial μ ν) l r := by
  have hs : shapeKey μ ν ∈ selected := selected_iff.mpr
    ⟨h₂,h₉,Separation.pair_mem μ ν,(schur_zero_iff h₉ μ ν).not.mp hne⟩
  by_cases hd : direct (shapeKey μ ν) = true
  · exact ⟨_,_,(direct_initial μ ν (List.mem_filter.mpr ⟨hs,hd⟩)).2⟩
  have hr : shapeKey μ ν ∈ residuals := List.mem_filter.mpr ⟨hs,by simp [hd]⟩
  rw [← split_keys] at hr
  obtain ⟨⟨k,s⟩,hk,he⟩ := List.mem_map.mp hr
  change k = _ at he
  subst k
  obtain ⟨u,hu,_⟩ := split_initial μ ν s hk
  exact ⟨_,_,hu⟩

/-- Exactly the actual nonzero coefficients in the specified degrees are selected. -/
theorem selected_actual {n : ℕ} (μ ν : Nat.Partition n) :
    shapeKey μ ν ∈ selected ↔ 2 ≤ n ∧ n ≤ 9 ∧
      hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ≠ 0 := by
  constructor
  · intro hk
    obtain ⟨hl,hu,_,hn⟩ := selected_iff.mp hk
    exact ⟨hl,hu,(schur_zero_iff hu μ ν).not.mpr hn⟩
  · rintro ⟨hl,hu,hn⟩
    exact selected_iff.mpr ⟨hl,hu,Separation.pair_mem μ ν,(schur_zero_iff hu μ ν).not.mp hn⟩

/-- Unconditional audit of the divisions. Each of the 900 distinct keys
comes from genuine partitions with a nonzero Hall coordinate. Their initial
quotients are nonzero and exhausted. The two branch counts refer to this
same list. -/
theorem all_initial_divisions :
    selected.Nodup ∧ selected.length = 900 ∧ (selected.filter direct).length = 707 ∧
    residuals.length = 193 ∧
    ∀ k ∈ selected, ∃ μ ν : Nat.Partition k.1, shapeKey μ ν = k ∧
      hallForm RationalFunction (macdonaldJ μ) (schur RationalFunction ν) ≠ 0 ∧
      ∃ l r, r ≠ 0 ∧ Exhaustive (schurPolynomial μ ν) l r := by
  refine ⟨selected_nodup, split_counts.1, split_counts.2.1, split_counts.2.2, ?_⟩
  rintro ⟨n,x,y⟩ hk
  obtain ⟨hl,hu,hp,_⟩ := selected_iff.mp hk
  obtain ⟨x',hx,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨y',hy,he⟩ := List.mem_map.mp hm
  cases he
  obtain ⟨μ,hμ⟩ := exists_partitionRows hx
  obtain ⟨ν,hν⟩ := exists_partitionRows hy
  have hk' : shapeKey μ ν ∈ selected := by simpa only [shapeKey,hμ,hν] using hk
  have hne := ((selected_actual μ ν).mp hk').2.2
  obtain ⟨l,r,hr⟩ := initial_division hl hu μ ν hne
  refine ⟨μ,ν,by simp only [shapeKey,hμ,hν],hne,l,r,?_,hr⟩
  exact fun hz => selected_ne_zero μ ν hk' (hr.1.trans (by rw [hz,mul_zero]))

end LeanSF.HKOYEPositivity.Certificate.Statistics

module

public import NestedRollouts.Statistics.Estimation.NestedMinimax
public import NestedRollouts.Statistics.Estimation.NestedFeasible
public import NestedRollouts.Statistics.Estimation.NestedOptimalStatement

@[expose] public section

/-! # Attaining the limiting optimum

The threshold theorems close the set of asymptotically achievable budgets.
This gives an attained minimum and a population threshold for each strict
lower bound, with no spacing condition on competing schedules. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {k d n : ℕ} {p w : Fin k → ℝ} {q C : ℝ}

theorem above_iff : Above n p w C ↔ ¬ZeroBudget n p w C := by
  unfold Above ZeroBudget
  push Not
  rfl

theorem price_nonneg (hp : Schedule q p) (hq : q < 1) (w : Fin k → ℝ) :
    0 ≤ price p w := by
  unfold price energy
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  have hi := hp.mem_unit hq.le i
  have hj := hp.mem_unit hq.le j
  exact mul_nonneg (by positivity) (corr_nonneg hi.1 hi.2 hj.1 hj.2)

private theorem attain (d : ℕ) (q : ℝ) (S : Set (Fin k → ℝ)) (hq : q < 1)
    (hvalid : ∃ p ∈ S, Schedule q p ∧ ∃ w, ExactWeights d p w)
    (hlim : ∀ C : ℝ, (∀ ε > 0, ∀ m : ℕ, ∃ n ≥ m, ∃ t ∈ S,
        Schedule q t ∧ ∃ u, ExactWeights d t u ∧ ZeroBudget n t u (C + ε)) →
      ∃ p ∈ S, Schedule q p ∧ ∃ w, ExactWeights d p w ∧ price p w ≤ C) :
    ∃ p w : Fin k → ℝ, Optimal d q S p w := by
  let T : Set ℝ := {r | ∃ p ∈ S, Schedule q p ∧ ∃ w, ExactWeights d p w ∧ price p w = r}
  have hne : T.Nonempty := by
    obtain ⟨p, hs, hp, w, hw⟩ := hvalid
    exact ⟨price p w, p, hs, hp, w, hw, rfl⟩
  have hb : BddBelow T := by
    refine ⟨0, ?_⟩
    rintro r ⟨p, _, hp, w, _, rfl⟩
    exact price_nonneg hp hq w
  have hr : ∃ p ∈ S, Schedule q p ∧ ∃ w, ExactWeights d p w ∧ price p w ≤ sInf T := by
    apply hlim
    intro ε hε m
    obtain ⟨_, ⟨p, hs, hp, w, hw, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf T) hε)
    have hh : RoundBudget m d p w (sInf T + ε) := roundBudget_of_price hp hq hlt.le
    exact ⟨m, le_rfl, p, hs, hp, w, hw, hh.zero hp hq⟩
  obtain ⟨p, hs, hp, w, hw, hprice⟩ := hr
  have hmin (t) (ht : t ∈ S) (ht' : Schedule q t) (u) (hu : ExactWeights d t u) :
      price p w ≤ price t u :=
    hprice.trans (csInf_le hb ⟨t, ht, ht', u, hu, rfl⟩)
  refine ⟨p, w, hs, hp, hw, fun _ => roundBudget_of_price hp hq le_rfl, hmin, ?_⟩
  intro C hC
  by_contra! hc
  have hbound : ∀ ε > 0, ∀ m : ℕ, ∃ n ≥ m, ∃ t ∈ S, Schedule q t ∧
      ∃ u, ExactWeights d t u ∧ ZeroBudget n t u (C + ε) := by
    intro ε hε m
    obtain ⟨n, hn, t, ht, ht', u, hu, hlow⟩ := hc m
    have htst : ZeroBudget n t u C := not_not.mp (mt above_iff.mpr hlow)
    exact ⟨n, hn, t, ht, ht', u, hu, fun f hf hv =>
      (htst f hf hv).trans (le_add_of_nonneg_right hε.le)⟩
  obtain ⟨t, ht, ht', u, hu, hz⟩ := hlim _ hbound
  exact (not_le_of_gt hC) ((hmin t ht ht' u hu).trans hz)

theorem optimalRollout : OptimalRollout := by
  intro d k q hk hd hq hq'
  have hp := lobatto_valid hk hq
  refine attain d q Set.univ hq' ⟨_, Set.mem_univ _, hp, exists_exact hd hp⟩ ?_
  intro C hC
  have h : Approachable d k q C := by
    intro ε hε m
    obtain ⟨n,hn,t,_,ht,u,hu,h⟩ := hC ε hε m
    exact ⟨n,hn,t,u,ht,hu,h⟩
  obtain ⟨t,u,ht,hu,hp',_⟩ := (nestedMinimax hq hq').mp h
  exact ⟨t,Set.mem_univ _,ht,u,hu,hp'⟩

theorem optimalGrid : OptimalGrid := by
  intro d k q p hd hp hq
  have h : ∃ t w : Fin k → ℝ, Optimal d q {p} t w := by
    refine attain d q {p} hq ⟨p, rfl, hp, exists_exact hd hp⟩ ?_
    intro C hC
    have ha : ApproachableOn d p C := by
      intro ε hε m
      obtain ⟨n, hn, t, ht, _, u, hu, h⟩ := hC ε hε m
      obtain rfl : t = p := ht
      exact ⟨n, hn, u, hu, h⟩
    obtain ⟨u, hu, hprice, _⟩ := (nestedGridMinimax hp hq).mp ha
    exact ⟨p, rfl, hp, u, hu, hprice⟩
  obtain ⟨t, w, ht⟩ := h
  have he : t = p := ht.1
  exact ⟨w, he ▸ ht⟩

end

end NestedRollouts.Statistics.Estimation.NestedRollout

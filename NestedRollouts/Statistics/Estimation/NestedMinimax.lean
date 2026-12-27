module

public import NestedRollouts.Statistics.Estimation.NestedTransfer

@[expose] public section

/-! # Exact limiting thresholds for nested rollout designs

Matching every proposed budget simultaneously proves that the small and large
response classes have the same limiting value, with minimizing designs attained. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open Filter

variable {k n d : ℕ} {q C : ℝ} {p w : Fin k → ℝ}

theorem Approachable.of_price (hp : Schedule q p) (hq : q < 1) (hw : ExactWeights d p w)
    (hprice : price p w ≤ C) : Approachable d k q C := by
  intro ε hε m
  exact ⟨m, le_rfl, p, w, hp, hw,
    (roundBudget_of_price (d := d) hp hq (hprice.trans (le_add_of_nonneg_right hε.le))).zero hp hq⟩

theorem ApproachableOn.of_price (hp : Schedule q p) (hq : q < 1) (hw : ExactWeights d p w)
    (hprice : price p w ≤ C) : ApproachableOn d p C := by
  intro ε hε m
  exact ⟨m, le_rfl, w, hw,
    (roundBudget_of_price (d := d) hp hq (hprice.trans (le_add_of_nonneg_right hε.le))).zero hp hq⟩

theorem nestedMinimax : NestedMinimax := by
  intro d k q C hq hq'
  constructor
  · intro h
    have ha (n : ℕ) : ∃ p w : Fin k → ℝ, Schedule q p ∧ ExactWeights d p w ∧
        ZeroBudget (n+2) p w (C + slack n) := by
      obtain ⟨_, hm, p, w, hp, hw, hb⟩ := h _ (slack_pos n) (n+2)
      exact ⟨p, w, hp, hw, hb.mono hm⟩
    choose P W hP hW hb using ha
    obtain ⟨p, w, hp, hw, ht⟩ := scheduleCompactness hq hq' P W hP hW
      (fun n => bridge_bound (hP n) hq' (hb n))
    have hprice := price_after_compactness hq' hp hP hb ht
    exact ⟨p, w, hp, hw, hprice, fun _ => roundBudget_of_price hp hq' hprice⟩
  · rintro ⟨p, w, hp, hw, hprice, _⟩
    exact Approachable.of_price hp hq' hw hprice

theorem nestedGridMinimax : NestedGridMinimax := by
  intro d k q C p hp hq
  constructor
  · intro h
    have ha (n : ℕ) : ∃ w : Fin k → ℝ, ExactWeights d p w ∧
        ZeroBudget (n+2) p w (C + slack n) := by
      obtain ⟨_, hm, w, hw, hb⟩ := h _ (slack_pos n) (n+2)
      exact ⟨w, hw, hb.mono hm⟩
    choose W hW hb using ha
    obtain ⟨w, hw, ht⟩ := fixed_compactness hp hq W hW
      (fun n => bridge_bound hp hq (hb n))
    have hprice : price p w ≤ C :=
      price_after_compactness (P := fun _ => p) hq hp (fun _ => hp) hb (fun b _ _ => ht b)
    exact ⟨w, hw, hprice, fun _ => roundBudget_of_price hp hq hprice⟩
  · rintro ⟨w, hw, hprice, _⟩
    exact ApproachableOn.of_price hp hq hw hprice

end

end NestedRollouts.Statistics.Estimation.NestedRollout

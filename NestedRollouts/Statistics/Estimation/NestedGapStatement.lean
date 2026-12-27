module

public import NestedRollouts.Statistics.Estimation.NestedOptimalStatement

@[expose] public section

/-! # Comparing full rollout problems at two measurement counts

One fixed rule at the new count beats even the smallest response class
at the old count, uniformly over all sufficiently large populations. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

/-- One exact rule at the new measurement count has a uniform upper
bound strictly below the lower threshold forced on every competing
rule with old schedule in the set S. -/
def StrictGap {k : ℕ} (d : ℕ) (q : ℝ) (S : Set (Fin k → ℝ)) (l : ℕ) : Prop :=
  ∃ (p w : Fin l → ℝ) (C : ℝ), Schedule q p ∧ ExactWeights d p w ∧ price p w < C ∧
    (∀ n, RoundBudget n d p w (price p w)) ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S, Schedule q t → ∀ u, ExactWeights d t u → Above n t u C

/-- Every extra round strictly improves the minimax value for all
sufficiently large populations, except in the low-cap linear regime. -/
def MoreMeasurements : Prop :=
  ∀ {k d : ℕ} {q : ℝ}, 1 ≤ d → d ≤ k → 0 < q → q < 1 → (2 ≤ d ∨ 1/2 < q) →
    StrictGap d q (Set.univ : Set (Fin k → ℝ)) (k+1)

/-- Optimal designs in the strictly improving regime use all available rounds. -/
def AllRoundsActive : Prop :=
  ∀ {k d : ℕ} {q : ℝ} {p w : Fin k → ℝ}, 1 ≤ d → 2 ≤ k →
    0 < q → q < 1 → (2 ≤ d ∨ 1/2 < q) →
    Optimal d q Set.univ p w → ∀ i, w i ≠ 0

end

end NestedRollouts.Statistics.Estimation.NestedRollout

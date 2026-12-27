module

public import NestedRollouts.Statistics.Estimation.NestedMinimaxStatement

@[expose] public section

/-! # Attainment and two-sided approximations of optimal rollout variance

The upper certificate uses one design at all sizes. The matching lower
statement quantifies over every sufficiently large population and all competing
weights and schedules in the prescribed class. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {k : ℕ}

/-- A witness to a strict violation of a proposed variance bound, with a
zero mean and variance at most one at every rate. -/
def Above (n : ℕ) (p w : Fin k → ℝ) (C : ℝ) : Prop :=
  ∃ f : Response n, (∀ t ∈ Set.Icc (0 : ℝ) 1, atMean f t = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, atVar f t ≤ 1) ∧ C < risk f p w

/-- A limiting optimum over the schedules in a given set. -/
def Optimal (d : ℕ) (q : ℝ) (S : Set (Fin k → ℝ)) (p w : Fin k → ℝ) : Prop :=
  p ∈ S ∧ Schedule q p ∧ ExactWeights d p w ∧
    (∀ n, RoundBudget n d p w (price p w)) ∧
    (∀ t ∈ S, Schedule q t → ∀ u, ExactWeights d t u → price p w ≤ price t u) ∧
    ∀ C < price p w, ∃ m : ℕ, ∀ n ≥ m,
      ∀ t ∈ S, Schedule q t → ∀ u, ExactWeights d t u → Above n t u C

/-- Attainment over all schedules when the degree does not exceed the
number of nonbaseline observations. -/
def OptimalRollout : Prop :=
  ∀ {d k : ℕ} {q : ℝ}, 1 ≤ k → d ≤ k → 0 < q → q < 1 →
    ∃ p w : Fin k → ℝ, Optimal d q Set.univ p w

/-- Attainment with a fixed schedule, including uniform large-population
lower bounds over rules whose coefficients depend on population size. -/
def OptimalGrid : Prop :=
  ∀ {d k : ℕ} {q : ℝ} {p : Fin k → ℝ}, d ≤ k → Schedule q p → q < 1 →
    ∃ w, Optimal d q {p} p w

end

end NestedRollouts.Statistics.Estimation.NestedRollout

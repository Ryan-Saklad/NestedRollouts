module

public import NestedRollouts.Statistics.Estimation.NestedPairStatement

@[expose] public section

/-! # A threshold at one half for exact estimation of a linear mean -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

/-- At or below a half rollout, every estimator exact for degree one has
risk at least the terminal-only price on some response of identically zero
mean with variance at most one at every measured round. -/
def LinearProbeLower : Prop :=
  ∀ {n k : ℕ} {q : ℝ} {p w : Fin k → ℝ},
    2 ≤ n → Schedule q p → q ≤ 1/2 → ExactWeights 1 p w →
    ∃ f : Response n, (∀ t, atMean f t = 0) ∧ RoundCap 1 p f ∧ 1 / q^2 ≤ risk f p w

/-- On every schedule ending below one, the estimator using just the
terminal round exists and its exact correlation price is the inverse square
of the cap. -/
def TerminalPrice : Prop :=
  ∀ {k : ℕ} {q : ℝ} {p : Fin k → ℝ}, Schedule q p → q < 1 →
    (∃ w : Fin k → ℝ, ExactWeights 1 p w ∧ ∀ i, p i < q → w i = 0) ∧
    ∀ w : Fin k → ℝ, ExactWeights 1 p w → (∀ i, p i < q → w i = 0) → price p w = 1 / q^2

/-- Above a half rollout, adding the round at probability one half strictly
improves on the terminal-only price even with nonnegative weights. -/
def EarlierImprovement : Prop :=
  ∀ {k : ℕ} {q : ℝ}, 2 ≤ k → 1/2 < q → q < 1 →
    ∃ p w : Fin k → ℝ, Schedule q p ∧ ExactWeights 1 p w ∧ (∀ i, 0 ≤ w i) ∧
      (∃ i, p i = 1/2 ∧ 0 < w i) ∧ price p w < 1 / q^2

end NestedRollouts.Statistics.Estimation.NestedRollout

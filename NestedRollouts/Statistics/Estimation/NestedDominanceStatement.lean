module

public import NestedRollouts.Statistics.Estimation.NestedGapStatement

@[expose] public section

/-! # Separation of fixed Chebyshev grids from the unrestricted design

The comparison is uniform in all exact weights on the shifted grid,
which may vary with population size. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

/-- Every rule on the shifted grid has strictly higher price than some
competitor for the same number of positive rounds and the same cap. -/
def LobattoImprovement : Prop :=
  ∀ {d k : ℕ} {q : ℝ}, 1 ≤ d → 2*d ≤ k → 0 < q → q < 1 → (2 ≤ d ∨ 1/2 < q) →
    ∀ w, ExactWeights d (lobatto k q) w →
      ∃ t u : Fin k → ℝ, Schedule q t ∧ ExactWeights d t u ∧ price t u < price (lobatto k q) w

/-- For all sufficiently large populations, one exact rule beats every
exact rule on the shifted Chebyshev grid by a uniform margin. -/
def LobattoGap : Prop :=
  ∀ {d k : ℕ} {q : ℝ}, 1 ≤ d → 2*d ≤ k → 0 < q → q < 1 → (2 ≤ d ∨ 1/2 < q) →
    StrictGap d q {lobatto k q} k

end

end NestedRollouts.Statistics.Estimation.NestedRollout

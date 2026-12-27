module

public import NestedRollouts.Statistics.Estimation.NestedRolloutStatement

@[expose] public section

/-! # Zero weights in the limiting nested rollout design

The design and positive-order moment equations are those of CausalSmith
CSWP-2026-004v2 §4.1 (doi:10.5281/zenodo.22882630). These strict comparisons
concern the absolute-weight correlation criterion at fixed degree and round count.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

/-- At positive degree, a zero-weight round can be used to strictly reduce
the price whenever a positive rate below the cap has nonzero weight. -/
def NestedInactiveOfInterior : Prop :=
  ∀ {d k : ℕ} {q : ℝ} {p w : Fin k → ℝ}, 1 ≤ d → 0 < q → q < 1 →
    Schedule q p → ExactWeights d p w → (∃ i, w i = 0) →
    (∃ i, p i < q ∧ w i ≠ 0) →
    ∃ p' w' : Fin k → ℝ, Schedule q p' ∧ ExactWeights d p' w' ∧ price p' w' < price p w

/-- With at least the first two moment equations, every design with an
unused round can be strictly improved using the same number of rounds. -/
def NestedInactive : Prop :=
  ∀ {d k : ℕ} {q : ℝ} {p w : Fin k → ℝ}, 2 ≤ d → 0 < q → q < 1 →
    Schedule q p → ExactWeights d p w → (∃ i, w i = 0) →
    ∃ p' w' : Fin k → ℝ, Schedule q p' ∧ ExactWeights d p' w' ∧ price p' w' < price p w

end NestedRollouts.Statistics.Estimation.NestedRollout

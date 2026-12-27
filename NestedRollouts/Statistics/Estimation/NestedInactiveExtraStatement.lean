module

public import NestedRollouts.Statistics.Estimation.NestedRolloutStatement

@[expose] public section

/-! # A strict return to an additional positive round

The comparison concerns the absolute-weight correlation price. It
preserves all original rates, with freedom to change the weights.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

/-- At degree at least two every feasible design admits an exact
extension with one extra positive round and strictly smaller price. -/
def NestedExtra : Prop :=
  ∀ {d k : ℕ} {q : ℝ} {p w : Fin k → ℝ}, 2 ≤ d → 0 < q → q < 1 →
    Schedule q p → ExactWeights d p w →
    ∃ p' w' : Fin (k + 1) → ℝ, Schedule q p' ∧ ExactWeights d p' w' ∧
      (∀ i, ∃ j, p' j = p i) ∧ price p' w' < price p w

end NestedRollouts.Statistics.Estimation.NestedRollout

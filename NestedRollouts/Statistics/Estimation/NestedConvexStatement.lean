module

public import NestedRollouts.Statistics.Estimation.NestedRolloutStatement

@[expose] public section

/-! # A convex quadratic program for fixed rollout rates

The auxiliary vector h majorizes both w and its negative. Convexity holds
with the schedule held fixed. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

/-- The correlation quadratic form is convex and its minimum over
componentwise majorants of both signs of w is the absolute-weight price. -/
def FixedQuadratic : Prop :=
  ∀ {k : ℕ} {q : ℝ} {p : Fin k → ℝ}, Schedule q p → q < 1 →
    (∀ (u v : Fin k → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b = 1 →
      energy corr p (fun i => a*u i + b*v i) ≤
        a * energy corr p u + b * energy corr p v) ∧
    ∀ w, IsLeast {c : ℝ | ∃ h : Fin k → ℝ, (∀ i, w i ≤ h i ∧ -w i ≤ h i) ∧
      energy corr p h = c} (price p w)

end

end NestedRollouts.Statistics.Estimation.NestedRollout

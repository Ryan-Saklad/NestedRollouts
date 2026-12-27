module

public import NestedRollouts.Statistics.Estimation.Examples.NestedSeparationStatement

@[expose] public section

/-! # A finite separation under a common variance cap at every rate

CausalSmith CSWP-2026-004v2, §4.1 asks for exact optimality of the
shifted Chebyshev grid. This comparison observes the same variance cap
across all schedules, as required by the unqualified assumption in §2. -/

namespace NestedRollouts.Statistics.Estimation.Examples

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open NestedRollouts.Statistics.Estimation.NestedRollout

/-- One response on four units (and any number of unused units) obeys
the common variance bound on the entire unit interval. Every unbiased linear
rule on the shifted grid has variance above a competing rule's uniform bound. -/
def UniformSeparation : Prop :=
  ∀ n : ℕ,
    let grid := lobatto 2 (12 / 23)
    let other := ![(1 : ℝ) / 2, 12 / 23]
    let rule := ![(1 : ℝ) / 46, 91 / 48]
    Schedule (12/23) grid ∧ Schedule (12/23) other ∧ ExactWeights 1 other rule ∧
    (∀ g : Response (n + 4), RoundCap (121269/800) other g →
      twoPointRisk g other rule ≤ 69608/125) ∧
    (∃ f : Response (n + 4), MeanOrder 1 f ∧ (∀ t, atMean f t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, atVar f t ≤ 121269/800) ∧
      ∀ w, ExactWeights 1 grid w → 1767491/3174 ≤ twoPointRisk f grid w) ∧
    (69608:ℝ)/125 < 1767491/3174

end

end NestedRollouts.Statistics.Estimation.Examples

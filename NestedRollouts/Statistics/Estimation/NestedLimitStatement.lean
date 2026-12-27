module

public import NestedRollouts.Statistics.Estimation.NestedRolloutStatement
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-! # Limits of exact signed designs under nested assignment -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Filter
open scoped NNReal

noncomputable section

variable {k : ℕ}

/-- The untreated baseline precedes the first positive rollout. -/
def previous (p : Fin k → ℝ) (i : Fin k) : ℝ :=
  if h : 0 < i.val then p ⟨i.val - 1, by omega⟩ else 0

/-- Successive differences, starting from zero. -/
def jump (p : Fin k → ℝ) (i : Fin k) : ℝ := p i - previous p i

end

/-- A uniform bound on the shared-rank covariance energy suffices to pass from a
sequence of designs to one design with the same number of distinct positive rounds
and the same moment constraints. Every eventual bound on the energy with a fixed
Lipschitz multiplier survives simultaneously. The weights need not be bounded and
the gaps between neighboring rounds need not stay away from zero. -/
def ScheduleCompactness : Prop :=
  ∀ {d k : ℕ} {q B : ℝ}, 0 < q → q < 1 →
  ∀ p w : ℕ → Fin k → ℝ,
    (∀ n, Schedule q (p n)) → (∀ n, ExactWeights d (p n) (w n)) →
    (∀ n, energy bridge (p n) (w n) ≤ B) →
    ∃ t u : Fin k → ℝ, Schedule q t ∧ ExactWeights d t u ∧
      ∀ (b : ℝ → ℝ) (L : ℝ≥0), LipschitzOnWith L b (Set.Icc 0 q) →
      ∀ C : ℝ, (∀ᶠ n in atTop,
        energy bridge (p n) (fun i => w n i * b (p n i)) ≤ C) →
        energy bridge t (fun i => u i * b (t i)) ≤ C

end NestedRollouts.Statistics.Estimation.NestedRollout

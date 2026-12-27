module

public import NestedRollouts.Statistics.Estimation.NestedPairStatement

@[expose] public section

/-! # Additive responses as a benchmark for nested rollout interference

When the response is additive across treated units, all rollout grids attain
the same optimal variance; here a single-bit witness and a terminal rule give
the exact common variance. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n : ℕ}

/-- A constant plus a separate effect for each treated unit. -/
def additiveResponse (a : ℝ) (b : Fin n → ℝ) : Response n :=
  fun z => a + ∑ i, if z i then b i else 0

/-- Variance at most one at every assignment rate through the cap. -/
def ThroughCap (q : ℝ) (f : Response n) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) q, atVar f t ≤ 1

/-- Common minimax risk when the whole response is additive. -/
def additiveValue (q : ℝ) : ℝ :=
  ((1-q)/q) / (min q (1/2) * (1 - min q (1/2)))

/-- One terminal rule suffices for every additive response. One response
forces the matching bound against all exact estimators simultaneously. -/
def AdditiveOptimal : Prop :=
  ∀ {n k : ℕ} {q : ℝ} {p : Fin k → ℝ}, 1 ≤ n → Schedule q p → q < 1 →
    (∃ w, ExactWeights 1 p w ∧ (∀ i, p i < q → w i = 0) ∧
      ∀ (a : ℝ) (b : Fin n → ℝ), ThroughCap q (additiveResponse a b) →
        risk (additiveResponse a b) p w ≤ additiveValue q) ∧
    ∃ (a : ℝ) (b : Fin n → ℝ), MeanOrder 1 (additiveResponse a b) ∧
      ThroughCap q (additiveResponse a b) ∧
      ∀ u, ExactWeights 1 p u → additiveValue q ≤ risk (additiveResponse a b) p u

/-- At a low cap one terminal-only estimator suffices on every schedule.
The matching witness obeys the variance restriction throughout [0,q]. -/
def LowCapFinite : Prop :=
  ∀ {n k : ℕ} {q : ℝ} {p : Fin k → ℝ}, 1 ≤ n → Schedule q p → q ≤ 1/2 →
    (∃ w, ExactWeights 1 p w ∧ (∀ i, p i < q → w i = 0) ∧
      ∀ f : Response n, RoundCap 1 p f → risk f p w ≤ 1/q^2) ∧
    ∃ f : Response n, MeanOrder 1 f ∧ ThroughCap q f ∧
      ∀ u, ExactWeights 1 p u → 1/q^2 ≤ risk f p u

end

end NestedRollouts.Statistics.Estimation.NestedRollout

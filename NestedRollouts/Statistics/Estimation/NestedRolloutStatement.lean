module

public import NestedRollouts.Foundations.Probability.Bernoulli
public import NestedRollouts.Foundations.Probability.Product
public import NestedRollouts.Foundations.Decision.Expectation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! # Exact nested Bernoulli rollout designs

The moment constraints and shifted Chebyshev grid follow CausalSmith CSWP-2026-004v2,
§§1–3 (doi:10.5281/zenodo.22882630), following Cortez, Eichhorn and Yu (2022).
The untreated observation has zero variance and cancels the constant term.
The index set here consists of the positive rounds only. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {k : ℕ}

/-- The strictly increasing positive rollout probabilities end at the cap `q`. -/
def Schedule (q : ℝ) (p : Fin k → ℝ) : Prop :=
  StrictMono p ∧ (∀ i, 0 < p i ∧ p i ≤ q) ∧ ∃ i, p i = q

/-- With baseline weight `-∑ i, w i`, these weights estimate the change from
zero to one exactly on polynomials up to degree `d`. -/
def ExactWeights (d : ℕ) (p w : Fin k → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ d → ∑ i, w i * (p i) ^ j = 1

/-- Covariance of two threshold indicators driven by the same uniform rank. -/
def bridge (p q : ℝ) : ℝ := min p q - p * q

/-- The correlation of two nondegenerate threshold indicators. -/
def corr (p q : ℝ) : ℝ :=
  bridge p q / (Real.sqrt (p * (1 - p)) * Real.sqrt (q * (1 - q)))

/-- Quadratic form of a kernel sampled at the rollout probabilities. -/
def energy (K : ℝ → ℝ → ℝ) (p w : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * K (p i) (p j)

/-- Correlation bound using the absolute values of the estimator weights. -/
def price (p w : Fin k → ℝ) : ℝ := energy corr p (fun i => |w i|)

/-- Shifted Chebyshev–Lobatto grid, with its deterministic zero node omitted. -/
def lobatto (k : ℕ) (q : ℝ) (i : Fin k) : ℝ :=
  q * (1 - Real.cos (Real.pi * ((i.val : ℝ) + 1) / k)) / 2

end

end NestedRollouts.Statistics.Estimation.NestedRollout

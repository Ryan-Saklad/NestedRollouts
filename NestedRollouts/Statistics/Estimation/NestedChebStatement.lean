module

public import NestedRollouts.Statistics.Estimation.NestedRolloutStatement
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-! # A derivative test at the first odd rollout node

The grid is the shifted Chebyshev–Lobatto design of CausalSmith CSWP-2026-004v2,
§§1–3 (doi:10.5281/zenodo.22882630). We test only the first `d` odd grid points.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Polynomial

noncomputable section

/-- Odd nodes of the unit-cap design, starting from the first positive node. -/
def oddNode (k i : ℕ) : ℝ :=
  Real.sin (((2 * (i : ℝ) + 1) * Real.pi) / (2 * (k : ℝ))) ^ 2

/-- At the first odd node, the function `sqrt (t * (1 - q * t)) * Q(t)`
has positive derivative if it is positive there and dominates its absolute values
at the first `d` odd nodes. The expression below clears the strictly positive
factor `2 * sqrt (t * (1 - q * t))` in the derivative. -/
def OddNodeDerivative : Prop :=
  ∀ {d k : ℕ}, 1 ≤ d → 2 * d ≤ k → ∀ {q : ℝ}, 0 < q → q < 1 →
    ∀ Q : ℝ[X], Q.natDegree < d →
      0 < Real.sqrt (oddNode k 0 * (1 - q * oddNode k 0)) * Q.eval (oddNode k 0) →
      (∀ i : Fin d,
        |Real.sqrt (oddNode k i * (1 - q * oddNode k i)) * Q.eval (oddNode k i)| ≤
          Real.sqrt (oddNode k 0 * (1 - q * oddNode k 0)) * Q.eval (oddNode k 0)) →
      0 < 2 * oddNode k 0 * (1 - q * oddNode k 0) * Q.derivative.eval (oddNode k 0) +
        (1 - 2 * q * oddNode k 0) * Q.eval (oddNode k 0)

end

end NestedRollouts.Statistics.Estimation.NestedRollout

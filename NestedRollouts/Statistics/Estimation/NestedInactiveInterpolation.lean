module

public import NestedRollouts.Statistics.Estimation.NestedRolloutStatement
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-! # Reproducing powers on the active rollout probabilities

This is ordinary Lagrange interpolation (NIST DLMF §3.3(i), equation 3.3.1),
stated explicitly on a finite subset of an arbitrary index type.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

/-- The Lagrange cardinal weights reproduce every power of degree below
the number of nodes, also when the nodes form only a subset of the index set. -/
theorem lagrange_moment {ι : Type*} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}
    (hp : Function.Injective p) {n : ℕ} (hn : n < S.card) (x : ℝ) :
    ∑ i ∈ S, (Lagrange.basis S p i).eval x * (p i)^n = x^n := by
  have h := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate
    (s := S) (f := (Polynomial.X : Polynomial ℝ) ^ n) hp.injOn (by simpa using hn))
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm] using h.symm

end NestedRollouts.Statistics.Estimation.NestedRollout

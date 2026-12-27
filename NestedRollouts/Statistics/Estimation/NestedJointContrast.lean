module

public import NestedRollouts.Statistics.Estimation.NestedJointLaw
public import NestedRollouts.Statistics.Estimation.NestedMoments
import NestedRollouts.Foundations.Decision.CovarianceAlgebra

@[expose] public section

/-! # Mean and variance of the measured rollout contrast

A common assignment history realizes the matrix of pairwise covariances. The
untreated value cancels from each centered response, but its subtraction is
essential in the unbiasedness argument because the moment equations start at
degree one. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n k : ℕ} {p : Fin k → ℝ} {q : ℝ}

/-- The variance under one history law equals the entire pairwise expression. -/
theorem rolloutContrast_variance (hp : Schedule q p) (hq : q ≤ 1)
    (f : Response n) (w : Fin k → ℝ) :
    variance (jointLaw q p n) (rolloutContrast f w) = risk f p w := by
  have hc (i : Fin k) :
      centered (jointLaw q p n) (fun r => f (assignment i r) - f (fun _ => false)) =
        centered (jointLaw q p n) (fun r => f (assignment i r)) := by
    funext r
    rw [centered, centered, expectation_sub,
      expectation_const_of_sum (jointLaw_isProbVec hp hq n).sum_eq_one]
    ring
  rw [← covariance_self]
  unfold rolloutContrast risk energy
  rw [covariance_sum_left]
  simp only [covariance_sum_right, covariance_const_mul_both]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [covariance, hc i, hc j, ← assignment_covariance hp hq f f i j]
  rfl

theorem jointRolloutLaw : JointRolloutLaw := by
  intro n k q p hp hq
  exact ⟨jointLaw_isProbVec hp hq n, assignment_monotone, assignment_law hp n,
    assignment_pair_law hp n, fun f w => rolloutContrast_variance hp hq f w⟩

theorem rolloutContrast_mean (hp : Schedule q p) (hq : q ≤ 1)
    (f : Response n) (w : Fin k → ℝ) :
    expectation (jointLaw q p n) (rolloutContrast f w) =
      ∑ i, w i * (atMean f (p i) - atMean f 0) := by
  unfold rolloutContrast
  simp only [expectation_sum, expectation_const_mul, expectation_sub, assignment_mean hp,
    expectation_const_of_sum (jointLaw_isProbVec hp hq n).sum_eq_one, atMean_untreated]

/-- Exact interpolation of the mean change requires no degree restriction on
the response function of the full assignment. -/
theorem rolloutContrast_unbiased {d : ℕ} {w : Fin k → ℝ} {f : Response n}
    (hp : Schedule q p) (hq : q ≤ 1) (hf : MeanOrder d f) (hw : ExactWeights d p w) :
    expectation (jointLaw q p n) (rolloutContrast f w) = atMean f 1 - atMean f 0 := by
  obtain ⟨a, ha⟩ := hf
  have hnode (i : Fin k) : p i ∈ Set.Icc 0 1 :=
    ⟨(hp.2.1 i).1.le, (hp.2.1 i).2.trans hq⟩
  rw [rolloutContrast_mean hp hq]
  simp only [fun i => ha (p i) (hnode i), ha 0 (by simp), ha 1 (by simp),
    ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  by_cases hz : j = 0
  · simp [hz]
  have he := hw j (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [zero_pow hz, mul_zero, sub_zero, one_pow, mul_one]
  calc
    _ = a j * ∑ i, w i * p i ^ j := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [he, mul_one]

theorem rolloutUnbiased : RolloutUnbiased := by
  intro n k d q p w f hp hq hf hw
  exact rolloutContrast_unbiased hp hq hf hw

/-- The endpoint values are the responses at the two deterministic assignments. -/
theorem rolloutContrast_endpoints {d : ℕ} {w : Fin k → ℝ} {f : Response n}
    (hp : Schedule q p) (hq : q ≤ 1) (hf : MeanOrder d f) (hw : ExactWeights d p w) :
    expectation (jointLaw q p n) (rolloutContrast f w) =
      f (fun _ => true) - f (fun _ => false) := by
  rw [rolloutContrast_unbiased hp hq hf hw, atMean_treated, atMean_untreated]

end

end NestedRollouts.Statistics.Estimation.NestedRollout

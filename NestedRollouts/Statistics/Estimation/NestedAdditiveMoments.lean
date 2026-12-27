module

public import NestedRollouts.Statistics.Estimation.NestedAdditiveStatement
public import NestedRollouts.Statistics.Estimation.NestedLinear

@[expose] public section

/-! # Exact variance on the additive subclass

With all coordinates additive, each unit contributes a scalar multiple of
the bridge covariance. The terminal rule minimizes that quadratic form
simultaneously for all additive responses. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n k : ℕ} {q : ℝ} {p w : Fin k → ℝ}

private theorem additive_branch (a : ℝ) (b : Fin (n+1) → ℝ) (x : Bool) :
    branch (additiveResponse a b) x =
      additiveResponse (a + if x then b 0 else 0) (fun i : Fin n => b i.succ) := by
  funext z
  simp only [branch, additiveResponse, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, add_assoc]

theorem additive_mean (a : ℝ) (b : Fin n → ℝ) (t : ℝ) :
    atMean (additiveResponse a b) t = a + (∑ i, b i) * t := by
  induction n generalizing a with
  | zero => simp [atMean, additiveResponse, expectation, tensor]
  | succ n ih =>
    rw [atMean_succ, additive_branch, additive_branch, ih, ih, Fin.sum_univ_succ]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

theorem additive_order (a : ℝ) (b : Fin n → ℝ) : MeanOrder 1 (additiveResponse a b) := by
  refine ⟨fun j => if j = 0 then a else ∑ i, b i, fun t _ => ?_⟩
  simp [additive_mean, sum_range_succ]

theorem additive_covariance (a c : ℝ) (b : Fin n → ℝ) (s t : ℝ) :
    pairCov (additiveResponse a b) (additiveResponse c b) s t =
      (∑ i, b i^2) * bridge s t := by
  wlog h : s ≤ t generalizing a c s t
  · rw [pairCov_flip, this c a t s (le_of_not_ge h)]
    simp only [bridge, min_comm t s, mul_comm t s]
  induction n generalizing a c with
  | zero =>
    simp [pairCov, pairMoment, additiveResponse, atMean, expectation, tensor]
  | succ n ih =>
    rw [pairCov_succ _ _ h]
    simp only [additive_branch, ite_true, Bool.false_eq_true, ite_false, additive_mean]
    simp only [ih, bridge, min_eq_left h]
    rw [Fin.sum_univ_succ]
    ring

theorem additive_variance (a : ℝ) (b : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    atVar (additiveResponse a b) t = (∑ i, b i^2) * (t*(1-t)) := by
  rw [← pairCov_diag _ ht ht', additive_covariance, bridge, min_self]
  ring

theorem additive_risk (a : ℝ) (b : Fin n → ℝ) :
    risk (additiveResponse a b) p w = (∑ i, b i^2) * energy bridge p w := by
  simp only [risk, energy, mul_sum, additive_covariance]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem terminal_bridge (hp : Schedule q p) {j : Fin k} (hj : p j = q) :
    energy bridge p (terminalWeights q j) = (1-q)/q := by
  have hq := hp.positive_cap
  simp only [energy, terminalWeights, ite_mul, mul_ite, mul_zero, zero_mul,
    sum_ite_eq', mem_univ, ite_true, hj, bridge, min_self]
  field_simp

end

end NestedRollouts.Statistics.Estimation.NestedRollout

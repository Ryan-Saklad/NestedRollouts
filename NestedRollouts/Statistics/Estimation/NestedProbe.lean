module

public import NestedRollouts.Statistics.Estimation.NestedMoments

@[expose] public section

/-! # Tests of the sharpness of the nested correlation bound

The difference of two assignment bits has mean zero at every inclusion
rate. A function of the other units modulates its size and sign. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n : ℕ}

private theorem probe_tt (h : Response n) :
    branch (branch (probe h) true) true = 0 := by
  funext z
  simp [branch, probe]

private theorem probe_ff (h : Response n) :
    branch (branch (probe h) false) false = 0 := by
  funext z
  simp [branch, probe]

private theorem probe_tf (h : Response n) :
    branch (branch (probe h) true) false = h := by
  funext z
  simp [branch, probe]

private theorem probe_ft (h : Response n) :
    branch (branch (probe h) false) true = -h := by
  funext z
  simp [branch, probe]

theorem atMean_zero (p : ℝ) : atMean (0 : Response n) p = 0 := by
  simp [atMean, expectation]

theorem atMean_neg (h : Response n) (p : ℝ) :
    atMean (-h) p = -atMean h p := by
  simp [atMean, expectation, mul_neg, sum_neg_distrib]

theorem pairMoment_zero_left (h : Response n) (p q : ℝ) :
    pairMoment 0 h p q = 0 := by simp [pairMoment, expectation]

theorem pairMoment_zero_right (h : Response n) (p q : ℝ) :
    pairMoment h 0 p q = 0 := by simp [pairMoment, expectation]

theorem pairMoment_neg (h : Response n) (p q : ℝ) :
    pairMoment (-h) (-h) p q = pairMoment h h p q := by
  simp [pairMoment]

theorem atMean_probe (h : Response n) (p : ℝ) : atMean (probe h) p = 0 := by
  rw [atMean_succ, atMean_succ, atMean_succ, probe_tt, probe_tf, probe_ft, probe_ff,
    atMean_zero, atMean_neg]
  ring

theorem meanOrder_probe (h : Response n) (d : ℕ) : MeanOrder d (probe h) := by
  refine ⟨fun _ => 0, fun t _ => ?_⟩
  simp [atMean_probe]

private theorem probecov_ordered (h : Response n) {p q : ℝ} (hpq : p ≤ q) :
    pairCov (probe h) (probe h) p q = 2 * bridge p q * pairMoment h h p q := by
  rw [pairCov, atMean_probe, atMean_probe, pairMoment_succ _ _ hpq,
    pairMoment_succ _ _ hpq, pairMoment_succ _ _ hpq, pairMoment_succ _ _ hpq]
  simp only [probe_tt, probe_tf, probe_ft, probe_ff, pairMoment_zero_left, pairMoment_zero_right,
    pairMoment_neg, bridge, min_eq_left hpq]
  ring

theorem pairCov_probe (h : Response n) (p q : ℝ) :
    pairCov (probe h) (probe h) p q = 2 * bridge p q * pairMoment h h p q := by
  rcases le_total p q with hpq | hqp
  · exact probecov_ordered h hpq
  rw [pairCov_flip, probecov_ordered h hqp, pairMoment_flip, bridge, bridge, min_comm, mul_comm q p]

theorem atVar_probe (h : Response n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    atVar (probe h) p = 2 * (p * (1-p)) * atMean (fun z => h z ^ 2) p := by
  rw [← pairCov_diag _ hp hp', pairCov_probe, pairMoment_diag, bridge, min_self]
  simp only [sq]
  ring

end

end NestedRollouts.Statistics.Estimation.NestedRollout

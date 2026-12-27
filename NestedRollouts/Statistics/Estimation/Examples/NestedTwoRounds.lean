module

public import NestedRollouts.Statistics.Estimation.Examples.NestedSeparationStatement
public import NestedRollouts.Statistics.Estimation.NestedMarginals

@[expose] public section

/-! # The exact variance of two nested measurements -/

namespace NestedRollouts.Statistics.Estimation.Examples

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open NestedRollouts.Statistics.Estimation.NestedRollout

variable {n : ℕ}

private theorem two_centered {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    (f : Response n) (w : Fin 2 → ℝ) :
    centered (tensor (fun _ : Fin n => pairAtom p q)) (twoPointValue f w) =
    fun z => w 0 * (f (fun i => (z i).1) - atMean f p) +
      w 1 * (f (fun i => (z i).2) - atMean f q) := by
  have hw := isProbVec_tensor (fun _ : Fin n => pairAtom_law hp (hpq.trans hq) (hp.trans hpq) hq)
  funext z
  unfold centered twoPointValue
  rw [expectation_sub, expectation_add, expectation_const_mul, expectation_const_mul,
    expectation_const_of_sum hw.sum_eq_one, pairMarginalL f hpq, pairMarginalR f hpq]
  ring

theorem twoPointRisk_eq (f : Response n) (p w : Fin 2 → ℝ)
    (hp : 0 ≤ p 0) (hq : p 1 ≤ 1) (hpq : p 0 ≤ p 1) :
    twoPointRisk f p w = (w 0)^2 * atVar f (p 0) + (w 1)^2 * atVar f (p 1) +
      2 * w 0 * w 1 * pairCov f f (p 0) (p 1) := by
  let a := p 0
  let b := p 1
  let F := centered (tensor (fun _ : Fin n => bernoulliVec a)) f
  let G := centered (tensor (fun _ : Fin n => bernoulliVec b)) f
  have hc : pairMoment F G a b = pairCov f f a b := by
    rw [← pairCov_eq f f hp hq hpq]
    unfold covariance centered
    rw [pairMarginalL f hpq, pairMarginalR f hpq]
    rfl
  let m := tensor (fun _ : Fin n => pairAtom a b)
  calc
    twoPointRisk f p w = expectation m (fun z =>
        (w 0)^2 * (F (fun i => (z i).1))^2 + (w 1)^2 * (G (fun i => (z i).2))^2 +
        2 * w 0 * w 1 * (F (fun i => (z i).1) * G (fun i => (z i).2))) := by
      unfold twoPointRisk variance
      rw [two_centered hp hq hpq]
      apply congrArg (expectation m)
      funext z
      change (w 0 * F (fun i => (z i).1) + w 1 * G (fun i => (z i).2)) ^ 2 = _
      ring
    _ = _ := by
      unfold m
      rw [expectation_add, expectation_add, expectation_const_mul, expectation_const_mul,
        expectation_const_mul, pairMarginalL (fun x => F x ^ 2) hpq,
        pairMarginalR (fun y => G y ^ 2) hpq, ← hc]
      rfl

theorem atMean_none (f : Response n) : atMean f 0 = f (fun _ => false) :=
  atMean_untreated f

/-- Under a degree-one mean restriction the moment equations give the actual
endpoint contrast in expectation under the shared-rank design. -/
theorem twoPoint_unbiased {f : Response n} {p w : Fin 2 → ℝ}
    (hp : 0 ≤ p 0) (hq : p 1 ≤ 1) (hpq : p 0 ≤ p 1)
    (hf : MeanOrder 1 f) (hw : ExactWeights 1 p w) :
    expectation (tensor (fun _ : Fin n => pairAtom (p 0) (p 1))) (twoPointValue f w) =
    atMean f 1 - atMean f 0 := by
  have hu := isProbVec_tensor (fun _ : Fin n => pairAtom_law hp (hpq.trans hq) (hp.trans hpq) hq)
  obtain ⟨a,h⟩ := hf
  have ha : w 0 * p 0 + w 1 * p 1 = 1 := by
    simpa only [Fin.sum_univ_two, pow_one] using hw 1 le_rfl le_rfl
  unfold twoPointValue
  rw [expectation_sub, expectation_add, expectation_const_mul, expectation_const_mul,
    expectation_const_of_sum hu.sum_eq_one, pairMarginalL f hpq, pairMarginalR f hpq,
    ← atMean_none f, h _ ⟨hp, hpq.trans hq⟩, h _ ⟨hp.trans hpq, hq⟩,
    h 1 (by simp), h 0 (by simp)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
    zero_add, mul_zero, add_zero]
  linear_combination a 1 * ha

end

end NestedRollouts.Statistics.Estimation.Examples

module

public import NestedRollouts.Statistics.Estimation.NestedJointContrast
public import NestedRollouts.Statistics.Estimation.NestedProbe
public import NestedRollouts.Statistics.Estimation.NestedLimitSupport

@[expose] public section

/-! # Exact gap in the probe lower bound

Conditioning on the remaining units turns the probe into a two-unit contrast
with random weights. The gap above the energy of its mean weights is exactly
twice the expected energy of their centered fluctuations. The pointwise
positive-semidefinite bound uses the entire joint assignment history. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n k : ℕ} {p : Fin k → ℝ} {q : ℝ}

/-- The gap in the lower bound itself has a nonnegative quadratic representation. -/
theorem probe_energy_gap (hp : Schedule q p) (hq : q ≤ 1) (h : Response n) (w : Fin k → ℝ) :
    risk (probe h) p w =
      2 * energy bridge p (fun i => w i * atMean h (p i)) +
      2 * expectation (jointLaw q p n) (fun r => energy bridge p
        (fun i => w i * (h (assignment i r) - atMean h (p i)))) := by
  let law := jointLaw q p n
  let b (i : Fin k) (r : Fin n → Option (Fin k)) := h (assignment i r) - atMean h (p i)
  have hes (i j : Fin k) : expectation law (fun r => b i r * b j r) =
      pairCov h h (p i) (p j) := by
    rw [← assignment_covariance hp hq h h i j]
    simp only [covariance, centered, assignment_mean hp]
    rfl
  have ht (i j : Fin k) :
      expectation law (fun r => (w i * b i r) * (w j * b j r) * bridge (p i) (p j)) =
        w i * w j * bridge (p i) (p j) * pairCov h h (p i) (p j) := by
    rw [← hes, ← expectation_const_mul]
    exact congrArg (expectation law) (funext fun r => by ring)
  change risk (probe h) p w = _ + 2 * expectation law
    (fun r => energy bridge p (fun i => w i * b i r))
  simp only [risk, energy, expectation_sum, ht, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pairCov_probe, pairCov]
  ring

/-- Arbitrary static modulations of the two-unit difference give a single
bridge lower bound, with no boundedness assumption on the response. -/
theorem probe_energy_le (hp : Schedule q p) (hq : q < 1) (h : Response n) (w : Fin k → ℝ) :
    2 * energy bridge p (fun i => w i * atMean h (p i)) ≤ risk (probe h) p w := by
  rw [probe_energy_gap hp hq.le h w]
  refine le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (expectation_nonneg (jointLaw_isProbVec hp hq.le n).nonneg fun r => ?_))
  exact bridge_nonneg_form p (fun i => w i * (h (assignment i r) - atMean h (p i)))
    (fun i => ⟨(hp.2.1 i).1.le, (hp.2.1 i).2.trans hq.le⟩)

theorem probeEnergy : ProbeEnergy := by
  intro n k p q hp hq h w
  exact probe_energy_le hp hq h w

end

end NestedRollouts.Statistics.Estimation.NestedRollout

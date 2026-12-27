module

public import NestedRollouts.Foundations.Probability.BinomialTail
public import NestedRollouts.Statistics.Estimation.NestedProbe
public import NestedRollouts.Foundations.Probability.Binomial
public import Mathlib.Analysis.SpecialFunctions.Bernstein

@[expose] public section

/-! # Learning the exposure rate from a finite Bernoulli vector

The empirical treatment fraction gives Mathlib's Bernstein approximation
exactly. Uniform convergence of the second moments controls all rates at once. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open Filter
open scoped Topology unitInterval

/-- Number of treated units including its finite range. -/
def successes {m : ℕ} (z : Fin m → Bool) : Fin (m+1) :=
  ⟨(univ.filter fun i => z i = true).card,
    Nat.lt_succ_of_le (by
      simpa only [Fintype.card_fin] using card_le_univ (univ.filter fun i => z i = true))⟩

/-- A bounded function applied to the empirical fraction, with fraction zero
for an empty auxiliary sample. -/
def byFraction (g : C(I, ℝ)) (m : ℕ) : Response m :=
  fun z => g (bernstein.z (successes z))

theorem atMean_byFraction (g : C(I, ℝ)) (m : ℕ) (t : I) :
    atMean (byFraction g m) t = bernsteinApproximation m g t := by
  rw [bernsteinApproximation.apply]
  simp only [bernstein_apply, ← binomialMass_eq, smul_eq_mul, ← pushMass_count_bernoulli,
    pushMass, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (successes z)]
  · simp [successes, byFraction]
  · intro i _ hi
    have hne : (univ.filter fun j => z j = true).card ≠ i.val :=
      fun h => hi (Fin.ext h.symm)
    simp [hne]
  · simp

theorem atMean_byFraction_uniform (g : C(I, ℝ)) :
    TendstoUniformly (fun m t => atMean (byFraction g m) (t : I)) g atTop := by
  simp_rw [atMean_byFraction]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp (bernsteinApproximation_uniform g)

theorem eventually_probe_cap (g : C(I, ℝ))
    (hg : ∀ t : I, 2 * ((t : ℝ) * (1 - t)) * g t ^ 2 ≤ 1)
    {v : ℝ} (hv : 1 < v) :
    ∀ᶠ m in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, atVar (probe (byFraction g m)) t ≤ v := by
  have h := Metric.tendstoUniformly_iff.mp (atMean_byFraction_uniform (g ^ 2))
    (v - 1) (by linarith)
  filter_upwards [h] with m hm t ht
  rw [atVar_probe _ ht.1 ht.2]
  let x : I := ⟨t,ht⟩
  have h1 := hm x
  rw [Real.dist_eq, abs_lt] at h1
  change -_ < g x ^ 2 - atMean (fun z => byFraction g m z ^ 2) t ∧ _ at h1
  have h2 : 0 ≤ 2 * (t * (1-t)) := by nlinarith [ht.1, ht.2]
  have h3 : 2 * (t * (1-t)) ≤ 1 := by nlinarith [sq_nonneg (2*t-1)]
  have h4 : 2 * (t * (1-t)) * g x ^ 2 ≤ 1 := hg x
  nlinarith only [h4, mul_le_mul_of_nonneg_left h1.1.le h2,
    mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hv.le)]

end

end NestedRollouts.Statistics.Estimation.NestedRollout

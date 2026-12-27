module

public import NestedRollouts.Statistics.Estimation.NestedLimitStatement
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # A linear lower bound for the bridge energy

The covariance matrix of threshold indicators is positive semidefinite on every
finite set of times, with no ordering or separation condition. Testing its quadratic
form at the difference of two designs yields a lower bound linear in the weights
of the first design. This makes it possible to use fixed Lipschitz tests when
nodes coalesce. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset Filter
open scoped Topology NNReal

noncomputable section

variable {k : ℕ} {q : ℝ}

open MeasureTheory

/-- Positivity of the centered threshold kernel for arbitrary signed inputs.
Start with the Gram matrix of interval indicators and add the constant indicator
at time one to subtract the mean. -/
theorem bridge_nonneg_form {ι : Type*} [Fintype ι] (p w : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    0 ≤ ∑ i, ∑ j, w i * w j * bridge (p i) (p j) := by
  let t : Option ι → ℝ := Option.elim' 1 p
  let v : Option ι → ℝ := Option.elim' (-(∑ j, p j * w j)) w
  have ht (i : Option ι) : 0 ≤ t i := by
    cases i with
    | none => exact zero_le_one
    | some i => exact (hp i).1
  have hM : Matrix.PosSemidef (Matrix.of fun i j => min (t i) (t j)) := by
    have hm (i j : Option ι) :
        volume.real (Set.Icc 0 (t i) ∩ Set.Icc 0 (t j)) = min (t i) (t j) := by
      rw [Set.Icc_inter_Icc, sup_idem, Real.volume_real_Icc_of_le (le_min (ht i) (ht j)), sub_zero]
    simpa only [hm] using posSemidef_matrix_measure_inter (μ := volume)
      (s := fun i : Option ι => Set.Icc 0 (t i)) (fun _ => measurableSet_Icc)
      (fun _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have h0 : (∑ j, min (t none) (t j) * v j) = 0 := by
    rw [Fintype.sum_option]
    have hm (j : ι) : min 1 (p j) = p j := min_eq_right (hp j).2
    simp [t, v, hm]
  have h1 (i : ι) :
      v (some i) * (∑ j, min (t (some i)) (t j) * v j) =
        ∑ j, w i * w j * bridge (p i) (p j) := by
    rw [Fintype.sum_option]
    simp only [t, v, Option.elim', min_eq_left (hp i).2, mul_neg]
    rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by unfold bridge; ring
  have h := hM.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.of_apply] at h
  rw [Fintype.sum_option, h0, mul_zero, zero_add] at h
  simpa only [h1] using h

/-- The design at `t` supplies a supporting linear functional for every design
at `p`, including when the two schedules have nodes in common. -/
theorem bridge_energy_support {m : ℕ} {p : Fin k → ℝ} {t : Fin m → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (w : Fin k → ℝ) (u : Fin m → ℝ) :
    2 * (∑ j, u j * ∑ i, w i * bridge (p i) (t j)) - energy bridge t u ≤
      energy bridge p w := by
  have h : ∀ i : Fin k ⊕ Fin m, (Sum.elim p t) i ∈ Set.Icc 0 1 := by
    rintro (i|i)
    · exact hp i
    · exact ht i
  have h1 : (∑ i, ∑ j, w i * u j * bridge (p i) (t j)) =
      ∑ j, u j * ∑ i, w i * bridge (p i) (t j) := by
    rw [sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 : (∑ j, ∑ i, u j * w i * bridge (t j) (p i)) =
      ∑ j, u j * ∑ i, w i * bridge (p i) (t j) := by
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
      rw [bridge, bridge, min_comm (t j), mul_comm (t j)]
      ring
  have hn := bridge_nonneg_form (Sum.elim p t) (Sum.elim w (fun j => -u j)) h
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_neg, neg_mul,
    sum_add_distrib, sum_neg_distrib, h1, h2] at hn
  unfold energy
  linarith

end

end NestedRollouts.Statistics.Estimation.NestedRollout

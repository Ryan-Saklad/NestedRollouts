module

public import NestedRollouts.Statistics.Estimation.NestedConvexStatement
public import NestedRollouts.Statistics.Estimation.NestedLimit
public import NestedRollouts.Statistics.Estimation.NestedCorrelation

@[expose] public section

/-! # Convexity and the exact fixed-grid quadratic reduction

Bridge positivity supplies convexity of the scaled form. Nonnegative
correlations make each absolute weight its optimal feasible majorant. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {k : ℕ} {q : ℝ} {p : Fin k → ℝ}

theorem corr_energy_nonneg (hp : Schedule q p) (hq : q < 1) (w : Fin k → ℝ) :
    0 ≤ energy corr p w := by
  let u (i : Fin k) := w i / Real.sqrt (p i * (1-p i))
  have he : energy corr p w = energy bridge p u := by
    unfold energy
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold corr u
    rw [div_mul_div_comm]
    ring
  rw [he]
  exact bridge_nonneg_form p u (hp.mem_unit hq.le)

theorem fixedQuadratic : FixedQuadratic := by
  intro k q p hp hq
  constructor
  · intro u v a b ha hb hab
    rw [← sub_nonneg]
    have he : a * energy corr p u + b * energy corr p v -
        energy corr p (fun i => a*u i + b*v i) =
        a*b * energy corr p (fun i => u i - v i) := by
      simp only [energy, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    rw [he]
    exact mul_nonneg (mul_nonneg ha hb) (corr_energy_nonneg hp hq _)
  · intro w
    refine ⟨⟨fun i => |w i|, fun i => ⟨le_abs_self _, neg_le_abs _⟩, rfl⟩, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have hw (i : Fin k) : |w i| ≤ h i :=
      abs_le.mpr ⟨neg_le.mp (hh i).2, (hh i).1⟩
    unfold price energy
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hi := hp.mem_unit hq.le i
    have hj := hp.mem_unit hq.le j
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hw i) (hw j) (abs_nonneg _) ((abs_nonneg _).trans (hw i)))
      (corr_nonneg hi.1 hi.2 hj.1 hj.2)

end

end NestedRollouts.Statistics.Estimation.NestedRollout

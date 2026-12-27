module

public import NestedRollouts.Statistics.Estimation.NestedLimit

@[expose] public section

/-! # Weight compactness on one fixed schedule

With all gaps fixed and positive, convergence of scaled tails gives convergence
of each individual coefficient by discrete summation by parts. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open Filter
open scoped Topology NNReal

variable {k d : ℕ} {q B : ℝ} {p : Fin k → ℝ}

/-- An energy bound on a fixed grid bounds each weight. -/
theorem fixed_weight_limit (hp : Schedule q p) (hq : q < 1)
    (w : ℕ → Fin k → ℝ) (hB : ∀ n, energy bridge p (w n) ≤ B) :
    ∃ (u : Fin k → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i, Tendsto (fun n => w (φ n) i) atTop (𝓝 (u i)) := by
  obtain ⟨_, v, φ, hφ, _, _, _, hv⟩ := exists_tendsto_scaledTail hq
    (fun _ => p) w (fun _ => hp) hB
  let a (i : Fin k) := v i / Real.sqrt (jump p i)
  have ha (i : Fin k) : Tendsto (fun n => tailWeight (w (φ n)) i) atTop (𝓝 (a i)) := by
    have hi := Real.sqrt_pos.mpr (hp.jump_pos i)
    simpa only [scaledTail, mul_div_cancel_left₀ _ hi.ne'] using
      (hv i).div_const (Real.sqrt (jump p i))
  let e (i j : Fin k) : ℝ := if j = i then 1 else 0
  refine ⟨fun i => ∑ j, a j * jump (e i) j, φ, hφ, fun i => ?_⟩
  have hm := tendsto_finsetSum univ (fun j _ => (ha j).mul_const (jump (e i) j))
  simpa only [sum_tailWeight_jump, e, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true] using hm

/-- On a fixed schedule even discontinuous multiplier tests pass to the limit. -/
theorem fixed_compactness (hp : Schedule q p) (hq : q < 1)
    (w : ℕ → Fin k → ℝ) (hw : ∀ n, ExactWeights d p (w n))
    (hB : ∀ n, energy bridge p (w n) ≤ B) :
    ∃ u : Fin k → ℝ, ExactWeights d p u ∧
      ∀ (b : ℝ → ℝ) (C : ℝ), (∀ᶠ n in atTop,
        energy bridge p (fun i => w n i * b (p i)) ≤ C) →
        energy bridge p (fun i => u i * b (p i)) ≤ C := by
  obtain ⟨u, φ, hφ, hu⟩ := fixed_weight_limit hp hq w hB
  refine ⟨u, ?_, ?_⟩
  · intro j hj hj'
    have hl := tendsto_finsetSum univ (fun i _ => (hu i).mul_const (p i ^ j))
    exact tendsto_nhds_unique hl
      (tendsto_const_nhds.congr' (.of_forall fun n => (hw (φ n) j hj hj').symm))
  · intro b C hC
    have he : Tendsto (fun n => energy bridge p (fun i => w (φ n) i * b (p i))) atTop
        (𝓝 (energy bridge p (fun i => u i * b (p i)))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact (((hu i).mul_const (b (p i))).mul
        ((hu j).mul_const (b (p j)))).mul_const (bridge (p i) (p j))
    exact le_of_tendsto he (hφ.tendsto_atTop.eventually hC)

end

end NestedRollouts.Statistics.Estimation.NestedRollout

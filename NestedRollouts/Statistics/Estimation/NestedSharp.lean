module

public import NestedRollouts.Statistics.Estimation.NestedProfile
public import NestedRollouts.Statistics.Estimation.NestedLimit

@[expose] public section

/-! # Simultaneous approximation of a variance certificate

A single finite statistic chooses signs for all rounds, with a common variance
bound even at rates outside the design. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open Filter
open scoped unitInterval Topology

variable {k : ℕ} {q : ℝ} {p : Fin k → ℝ}

private theorem rescale_term (a b x y z : ℝ) :
    2 * (a / (Real.sqrt 2 * x) * (b / (Real.sqrt 2 * y)) * z) =
      a * b * (z / (x*y)) := by
  rw [div_mul_div_comm, mul_mul_mul_comm (Real.sqrt 2), ← sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem profile_limit (hp : Schedule q p) (hq : q < 1)
    (w : Fin k → ℝ) (g : C(I, ℝ))
    (hg : ∀ i (hi : p i ∈ Set.Icc (0 : ℝ) 1), w i * g ⟨p i, hi⟩ =
        |w i| / (Real.sqrt 2 * Real.sqrt (p i * (1-p i)))) :
    Tendsto (fun m => 2 * energy bridge p (fun i => w i * atMean (byFraction g m) (p i)))
      atTop (𝓝 (price p w)) := by
  have h (i : Fin k) : Tendsto (fun m => w i * atMean (byFraction g m) (p i)) atTop
      (𝓝 (|w i| / (Real.sqrt 2 * Real.sqrt (p i * (1-p i))))) := by
    rw [← hg i (hp.mem_unit hq.le i)]
    exact ((atMean_byFraction_uniform g).tendsto_at ⟨p i, hp.mem_unit hq.le i⟩).const_mul (w i)
  unfold price energy corr
  simp_rw [mul_sum]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  rw [← rescale_term]
  exact (((h i).mul (h j)).mul_const (bridge (p i) (p j))).const_mul 2

/-- If a fixed rule survives every bounded, finite test, the correlation
quadratic form itself obeys the same bound. -/
theorem price_of_probe_bounds (hp : Schedule q p) (hq : q < 1)
    (w : Fin k → ℝ) {C : ℝ}
    (hC : ∀ {m : ℕ} (h : Response m) (v : ℝ), 1 < v →
       (∀ t ∈ Set.Icc (0 : ℝ) 1, atVar (probe h) t ≤ v) →
       2 * energy bridge p (fun i => w i * atMean h (p i)) ≤ v * C) :
    price p w ≤ C := by
  obtain ⟨g, hg, hw⟩ := exists_profile hp hq w
  have h (v : ℝ) (hv : 1 < v) : price p w ≤ v * C := by
    refine le_of_tendsto (profile_limit hp hq w g hw) ?_
    filter_upwards [eventually_probe_cap g hg hv] with m hm
    exact hC _ v hv hm
  have he : Tendsto (fun v : ℝ => v * C) (𝓝[>] 1) (𝓝 (1 * C)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const C
  simpa only [one_mul] using ge_of_tendsto he
    (eventually_mem_nhdsWithin.mono fun v hv => h v hv)

end

end NestedRollouts.Statistics.Estimation.NestedRollout

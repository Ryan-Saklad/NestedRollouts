module

public import NestedRollouts.Statistics.Estimation.NestedBernstein
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-! # A simultaneous choice of signs in the correlation quadratic form

The Tietze extension theorem interpolates the signs on any finite design.
Truncation of the denominator leaves all the measured values unchanged. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open scoped unitInterval

variable {k : ℕ} {q : ℝ} {p : Fin k → ℝ}

private theorem profile_signs (hp : Schedule q p) (w : Fin k → ℝ) :
    ∃ s : C(ℝ, ℝ), (∀ t, |s t| ≤ 1) ∧ ∀ i, w i * s (p i) = |w i| := by
  let f : C(Fin k, ℝ) :=
    ⟨fun i => if w i < 0 then -1 else 1, continuous_of_discreteTopology⟩
  have hf : ∀ i, f i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    simp only [f, ContinuousMap.coe_mk, Set.mem_Icc]
    split <;> norm_num
  have he : Topology.IsClosedEmbedding p :=
    Continuous.isClosedEmbedding continuous_of_discreteTopology hp.1.injective
  obtain ⟨s, hs, hs'⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding hf
    ⟨0, by norm_num⟩ he
  refine ⟨s, fun t => abs_le.mpr (hs t), fun i => ?_⟩
  have hsi : s (p i) = if w i < 0 then -1 else 1 := congrFun hs' i
  rw [hsi]
  split
  · rename_i hi
    simp [abs_of_neg hi]
  · rename_i hi
    simp [abs_of_nonneg (not_lt.mp hi)]

/-- One continuous multiplier aligns all signed weights. The bound
on its size holds even at unobserved rates. -/
theorem exists_profile (hp : Schedule q p) (hq : q < 1) (w : Fin k → ℝ) :
    ∃ g : C(I, ℝ), (∀ t : I, 2 * ((t : ℝ) * (1-t)) * g t ^ 2 ≤ 1) ∧
      ∀ i (hi : p i ∈ Set.Icc (0 : ℝ) 1), w i * g ⟨p i, hi⟩ =
        |w i| / (Real.sqrt 2 * Real.sqrt (p i * (1-p i))) := by
  obtain ⟨s, hs, hs'⟩ := profile_signs hp w
  obtain ⟨l, _⟩ := hp.2.2
  obtain ⟨j, _, hj⟩ := exists_min_image univ (fun i => p i * (1 - p i)) ⟨l, mem_univ _⟩
  let a := p j * (1 - p j)
  have ha : 0 < a := mul_pos (hp.2.1 j).1 (sub_pos.mpr ((hp.2.1 j).2.trans_lt hq))
  let b (t : ℝ) := max a (t * (1 - t))
  have hab (t : ℝ) : 0 < b t := lt_of_lt_of_le ha (le_max_left _ _)
  let den (t : ℝ) := Real.sqrt 2 * Real.sqrt (b t)
  have hd (t : ℝ) : 0 < den t :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (hab _))
  let g : C(I, ℝ) := ⟨fun t => s t / den t, Continuous.div (by fun_prop)
    (by unfold den b; fun_prop) (fun t => (hd t).ne')⟩
  refine ⟨g, ?_, ?_⟩
  · intro t
    change 2 * ((t : ℝ) * (1-t)) * (s t / den t) ^ 2 ≤ 1
    have he : den t ^ 2 = 2 * b t := by
      unfold den
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (hab _).le]
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (hd _) _), one_mul, he]
    have hle := abs_le.mp (hs t)
    have ht : (t : ℝ) * (1 - t) ≤ b t := le_max_right _ _
    calc
      _ ≤ 2 * b t * s t ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ 2 * b t := mul_le_of_le_one_right (by linarith [hab t]) (by nlinarith [hle.1, hle.2])
  · intro i hi
    change w i * (s (p i) / den (p i)) = _
    unfold den b
    rw [← mul_div_assoc, hs', max_eq_right (hj i (mem_univ i))]

end

end NestedRollouts.Statistics.Estimation.NestedRollout

module

public import NestedRollouts.Statistics.Estimation.NestedLinearTerminal
public import NestedRollouts.Statistics.Estimation.NestedJoint

@[expose] public section

/-! # A two-unit witness below the half rollout

Every degree-one exact rule has the same pairing with the design supported
just at the terminal round. Positivity gives a lower bound on the bridge
energy. Up to a half rollout the terminal variance is the largest, so scaling
a fixed two-unit difference to unit variance there yields a feasible witness
for every earlier round as well. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n k : ℕ} {p w : Fin k → ℝ} {q : ℝ}

/-- A supporting inequality at the terminal round fixes the first moment. -/
theorem linear_bridge_lower (hp : Schedule q p) (hq : q ≤ 1) (hw : ExactWeights 1 p w) :
    (1-q) / q ≤ energy bridge p w := by
  have hq0 := hp.positive_cap
  have hterm (i : Fin k) : bridge (p i) q = p i * (1-q) := by
    rw [bridge, min_eq_left (hp.2.1 i).2]
    ring
  have hsum : ∑ i, w i * bridge (p i) q = 1-q := by
    simp only [hterm, ← mul_assoc, ← sum_mul, exactWeights_one_iff.mp hw, one_mul]
  have h := bridge_energy_support (p := p) (t := fun _ : Fin 1 => q)
    (fun i => ⟨(hp.2.1 i).1.le, (hp.2.1 i).2.trans hq⟩)
    (fun _ => ⟨hq0.le, hq⟩) w (fun _ => 1/q)
  simp only [energy, Fintype.sum_unique, hsum] at h
  apply le_trans _ h
  rw [bridge, min_self]
  exact le_of_eq (by field_simp; ring)

lemma atMean_const (n : ℕ) (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    atMean (n := n) (fun _ => a) x = a :=
  expectation_const_of_sum
    (isProbVec_tensor (fun _ : Fin n => isProbVec_bernoulliVec hx hx')).sum_eq_one _

/-- Scaling all signed weights scales the kernel objective by the square. -/
lemma energy_mul_right (K : ℝ → ℝ → ℝ) (p w : Fin k → ℝ) (a : ℝ) :
    energy K p (fun i => w i * a) = a ^ 2 * energy K p w := by
  simp only [energy, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem linear_probe_lower (hn : 2 ≤ n) (hp : Schedule q p) (hq : q ≤ 1/2)
    (hw : ExactWeights 1 p w) :
    ∃ f : Response n, (∀ t, atMean f t = 0) ∧ RoundCap 1 p f ∧ 1 / q^2 ≤ risk f p w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  let a := 1 / Real.sqrt (2 * (q * (1-q)))
  have hq0 := hp.positive_cap
  have hq1 : q < 1 := by linarith
  have hu := sub_pos.mpr hq1
  have ha : a^2 = 1 / (2 * (q * (1-q))) := by
    unfold a
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hmean (c : ℝ) (i : Fin k) : atMean (n := m) (fun _ => c) (p i) = c :=
    atMean_const m c (hp.2.1 i).1.le ((hp.2.1 i).2.trans hq1.le)
  refine ⟨probe (n := m) (fun _ => a), fun t => atMean_probe _ t, fun i => ?_, ?_⟩
  · rw [atVar_probe _ (hp.2.1 i).1.le ((hp.2.1 i).2.trans hq1.le), hmean, ha,
      ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    have hle := (hp.2.1 i).2
    have hnn : 0 ≤ (q - p i) * (1 - q - p i) :=
      mul_nonneg (sub_nonneg.mpr hle) (by linarith)
    linarith
  · apply le_trans _ (probe_energy_le hp hq1 (fun _ : Fin m → Bool => a) w)
    simp only [hmean, energy_mul_right]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (linear_bridge_lower hp hq1.le hw) (sq_nonneg a))
      (by norm_num : (0 : ℝ) ≤ 2))
    rw [ha]
    exact le_of_eq (by field_simp)

theorem linearProbeLower : LinearProbeLower := by
  intro n k q p w hn hp hq hw
  exact linear_probe_lower hn hp hq hw

end

end NestedRollouts.Statistics.Estimation.NestedRollout

module

public import NestedRollouts.Statistics.Estimation.NestedLinearLower
public import NestedRollouts.Statistics.Estimation.NestedLimitCollision

@[expose] public section

/-! # Strict improvement above a half rollout

The correlation of the rounds at one half and at the cap, multiplied by the
cap, equals the square root of the terminal bit variance. Its shortfall from
one half is positive above the threshold. Using this shortfall itself as the
earlier weight makes the exact price comparison a quadratic inequality. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n k : ℕ} {p w : Fin k → ℝ} {q : ℝ}

theorem half_corr (hq : 1/2 ≤ q) (hq' : q < 1) :
    q * corr (1/2) q = Real.sqrt (q * (1-q)) := by
  have hq0 : 0 < q := by linarith
  have hpos := mul_pos hq0 (sub_pos.mpr hq')
  have hhalf : Real.sqrt ((1/2) * (1-1/2)) = 1/2 := by
    rw [show (1:ℝ)/2 * (1-1/2) = (1/2)^2 by ring, Real.sqrt_sq (by norm_num)]
  rw [corr, bridge, min_eq_left hq, hhalf, ← mul_div_assoc,
    div_eq_iff (mul_pos (by norm_num : (0:ℝ) < 1/2) (Real.sqrt_pos.2 hpos)).ne']
  rw [← mul_assoc, mul_right_comm, Real.mul_self_sqrt hpos.le]
  ring

private def splitWeights (i j : Fin k) (a b : ℝ) (l : Fin k) : ℝ :=
  (if l = i then a else 0) + (if l = j then b else 0)

private lemma split_nonneg (i j : Fin k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (l : Fin k) : 0 ≤ splitWeights i j a b l :=
  by unfold splitWeights; split_ifs <;> positivity

private lemma split_first (i j : Fin k) (a b : ℝ) (p : Fin k → ℝ) :
    ∑ l, splitWeights i j a b l * p l = a * p i + b * p j := by
  simp [splitWeights, add_mul, ite_mul, sum_add_distrib]

private lemma split_price {i j : Fin k} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : p i = 1/2) (hj : p j = q) (hq : 0 < q) (hq' : q < 1) :
    price p (splitWeights i j a b) = a^2 + b^2 + 2 * a * b * corr (1/2) q := by
  simp only [price, abs_of_nonneg (split_nonneg i j ha hb _)]
  simp only [energy, splitWeights, add_mul,
    mul_add, sum_add_distrib]
  simp [ite_mul, mul_ite, hi, hj, corr_diag hq hq']
  rw [corr_diag (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num), corr_symm q 2⁻¹]
  ring

/-- A strict improvement with two nonzero weights whenever this schedule
already contains a half rollout. -/
theorem improve_of_half (hp : Schedule q p) (hq : 1/2 < q) (hq' : q < 1)
    {i : Fin k} (hi : p i = 1/2) :
    ∃ w : Fin k → ℝ, ExactWeights 1 p w ∧ (∀ l, 0 ≤ w l) ∧ 0 < w i ∧ price p w < 1 / q^2 := by
  obtain ⟨j, hj⟩ := hp.2.2
  have hne : i ≠ j := by
    intro h
    rw [h, hj] at hi
    linarith
  let s := Real.sqrt (q * (1-q))
  let a := 1/2 - s
  let b := (1-a/2) / q
  have hq0 := hp.positive_cap
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ha : 0 < a := by
    have hs2 : s^2 = q * (1-q) := Real.sq_sqrt (mul_pos hq0 (sub_pos.mpr hq')).le
    have hsl : s < 1/2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hq)]
    exact sub_pos.mpr hsl
  have hb : 0 < b := div_pos (by unfold a; linarith) hq0
  refine ⟨splitWeights i j a b, exactWeights_one_iff.mpr ?_, split_nonneg i j ha.le hb.le, ?_, ?_⟩
  · rw [split_first, hi, hj]
    unfold b
    field_simp; ring
  · simpa [splitWeights, hne] using ha
  · rw [split_price ha.le hb.le hi hj hq0 hq', lt_div_iff₀ (sq_pos_of_pos hq0)]
    have he : (a^2 + b^2 + 2*a*b*corr (1/2) q) * q^2 =
        1 - a^2 * (2 - (q^2 + 1/4 - s)) := by
      have hc : corr (1/2) q = s / q := by
        rw [eq_div_iff hq0.ne', mul_comm, half_corr hq.le hq']
      rw [hc]
      unfold b a
      field_simp; ring
    rw [he]
    exact sub_lt_self _ (mul_pos (sq_pos_of_pos ha)
      (by nlinarith [mul_pos (sub_pos.mpr hq') (show 0 < 1+q by linarith)]))

theorem earlierImprovement : EarlierImprovement := by
  intro k q hk hq hq'
  let z (i : Fin k) : ℝ := if i.val = 0 then q else 1/2
  have hz (i : Fin k) : z i ∈ Set.Icc 0 q := by
    unfold z
    split <;> constructor <;> linarith
  have he : ∃ i, z i = q := ⟨⟨0, by omega⟩, by simp [z]⟩
  obtain ⟨p, hp, hr⟩ := schedule_containing (by linarith : 0 < q) hz he
  have hm : (1:ℝ)/2 = 0 ∨ (1:ℝ)/2 ∈ Set.range p := by
    simpa [z] using hr ⟨1, by omega⟩
  obtain ⟨i, hi⟩ := hm.resolve_left (by norm_num)
  obtain ⟨w, hw, hn, hi', hprice⟩ := improve_of_half hp hq hq' hi
  exact ⟨p, w, hp, hw, hn, ⟨i, hi, hi'⟩, hprice⟩

end

end NestedRollouts.Statistics.Estimation.NestedRollout

module

public import NestedRollouts.Statistics.Estimation.NestedAdditiveMoments

@[expose] public section

/-! # Exact additive and low-cap minimax values

A single treatment bit normalized at the most variable rate gives the
matching lower bound. The upper rule uses only the final round. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

theorem additiveOptimal : AdditiveOptimal := by
  intro n k q p hn hp hq
  let t := min q (1/2)
  have hq0 := hp.positive_cap
  have htq : t ≤ q := min_le_left _ _
  have ht0 : 0 < t := lt_min hq0 (by norm_num)
  have ht1 : t < 1 := htq.trans_lt hq
  have hv : 0 < t * (1-t) := mul_pos ht0 (sub_pos.mpr ht1)
  have hl (x : ℝ) (hx : x ≤ q) : x*(1-x) ≤ t*(1-t) := by
    unfold t
    rcases le_total q (1/2) with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1-q-x by linarith)]
    · rw [min_eq_right h]
      nlinarith [sq_nonneg (2*x-1)]
  constructor
  · obtain ⟨j, hj⟩ := hp.2.2
    refine ⟨terminalWeights q j, terminalWeights_exact hp hj, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ j := fun e => hi.ne (e ▸ hj)
      simp [terminalWeights, hne]
    intro a b h
    have hcap := h t ⟨ht0.le,htq⟩
    rw [additive_variance a b ht0.le ht1.le] at hcap
    rw [additive_risk, terminal_bridge hp hj]
    change _ ≤ ((1-q)/q) / (t*(1-t))
    rw [le_div_iff₀ hv, mul_right_comm]
    exact mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hq.le) hq0.le) hcap
  · let j : Fin n := ⟨0,hn⟩
    let b : Fin n → ℝ := fun i => if i = j then (Real.sqrt (t*(1-t)))⁻¹ else 0
    have hb : (∑ i, b i^2) = (t*(1-t))⁻¹ := by
      rw [sum_eq_single j]
      · simp [b, inv_pow, Real.sq_sqrt hv.le]
      · intro i _ hne
        simp [b, hne]
      · simp
    refine ⟨0, b, additive_order _ _, ?_, ?_⟩
    · intro x hx
      rw [additive_variance _ _ hx.1 (hx.2.trans hq.le), hb, inv_mul_le_iff₀ hv, mul_one]
      exact hl _ hx.2
    intro u hu
    rw [additive_risk, hb, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (linear_bridge_lower hp hq.le hu) hv.le

theorem lowCapFinite : LowCapFinite := by
  intro n k q p hn hp hq
  have hq1 : q < 1 := by linarith
  have hq0 := hp.positive_cap
  have h1 := sub_pos.mpr hq1
  obtain ⟨_, a, b, ho, hc, hlow⟩ := additiveOptimal hn hp hq1
  obtain ⟨⟨w, hw, hz⟩, ht⟩ := terminalPrice hp hq1
  have he : additiveValue q = 1/q^2 := by
    rw [additiveValue, min_eq_left hq]
    field_simp
  rw [he] at hlow
  refine ⟨⟨w, hw, hz, fun f hf => ?_⟩, additiveResponse a b, ho, hc, hlow⟩
  have hu := correlationBound (w := w) hp hq1 hf
  rwa [one_mul, ht w hw hz] at hu

end

end NestedRollouts.Statistics.Estimation.NestedRollout

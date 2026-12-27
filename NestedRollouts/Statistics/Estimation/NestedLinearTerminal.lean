module

public import NestedRollouts.Statistics.Estimation.NestedLinearStatement
public import NestedRollouts.Statistics.Estimation.NestedCorrelation
public import NestedRollouts.Statistics.Estimation.NestedLimitBridge

@[expose] public section

/-! # The terminal-only rule for degree one -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n k : ℕ} {p w : Fin k → ℝ} {q : ℝ}

theorem Schedule.positive_cap (hp : Schedule q p) : 0 < q := by
  obtain ⟨j, hj⟩ := hp.2.2
  exact (hp.2.1 j).1.trans_eq hj

lemma exactWeights_one_iff : ExactWeights 1 p w ↔ ∑ i, w i * p i = 1 := by
  constructor
  · intro hw
    simpa only [pow_one] using hw 1 le_rfl le_rfl
  · intro h j hj hj'
    rw [le_antisymm hj' hj]
    simpa only [pow_one] using h

lemma corr_diag (hq : 0 < q) (hq' : q < 1) : corr q q = 1 := by
  have hs := mul_pos hq (sub_pos.mpr hq')
  rw [corr, bridge, min_self, Real.mul_self_sqrt hs.le, div_eq_iff hs.ne']
  ring

/-- The terminal-only coefficient for a given final index. -/
def terminalWeights (q : ℝ) (j : Fin k) (i : Fin k) : ℝ :=
  if i = j then 1 / q else 0

lemma terminalWeights_exact (hp : Schedule q p) {j : Fin k} (hj : p j = q) :
    ExactWeights 1 p (terminalWeights q j) := by
  rw [exactWeights_one_iff]
  simp [terminalWeights, ite_mul, hj, hp.positive_cap.ne']

lemma terminalWeights_price (hp : Schedule q p) (hq : q < 1) {j : Fin k} (hj : p j = q) :
    price p (terminalWeights q j) = 1 / q^2 := by
  have h0 (i : Fin k) : 0 ≤ terminalWeights q j i := by
    unfold terminalWeights
    split
    · exact div_nonneg zero_le_one hp.positive_cap.le
    · exact le_rfl
  simp only [price, abs_of_nonneg (h0 _)]
  simp [energy, terminalWeights, ite_mul, mul_ite, hj, corr_diag hp.positive_cap hq]
  ring

/-- Every degree-one rule supported at the cap agrees with the canonical rule. -/
theorem terminalWeights_eq (hp : Schedule q p) (hw : ExactWeights 1 p w)
    (hz : ∀ i, p i < q → w i = 0) {j : Fin k} (hj : p j = q) : w = terminalWeights q j := by
  have hdiff (i : Fin k) (hi : i ≠ j) : w i = 0 :=
    hz i ((hp.1 (lt_of_le_of_ne (hp.last hj i) hi)).trans_eq hj)
  have he := exactWeights_one_iff.mp hw
  rw [sum_eq_single j (fun i _ hi => by rw [hdiff i hi, zero_mul]) (by simp), hj] at he
  funext i
  by_cases hi : i = j
  · subst i
    simpa [terminalWeights] using (eq_div_iff hp.positive_cap.ne').mpr he
  · simp [terminalWeights, hi, hdiff i hi]

theorem price_eq_of_terminal (hp : Schedule q p) (hq : q < 1) (hw : ExactWeights 1 p w)
    (hz : ∀ i, p i < q → w i = 0) : price p w = 1 / q^2 := by
  obtain ⟨j, hj⟩ := hp.2.2
  rw [terminalWeights_eq hp hw hz hj, terminalWeights_price hp hq hj]

theorem exists_terminal (hp : Schedule q p) (hq : q < 1) :
    ∃ w : Fin k → ℝ, ExactWeights 1 p w ∧ price p w = 1 / q^2 := by
  obtain ⟨j, hj⟩ := hp.2.2
  exact ⟨terminalWeights q j, terminalWeights_exact hp hj, terminalWeights_price hp hq hj⟩

theorem terminalPrice : TerminalPrice := by
  intro k q p hp hq
  obtain ⟨j, hj⟩ := hp.2.2
  refine ⟨⟨terminalWeights q j, terminalWeights_exact hp hj, fun i hi => ?_⟩,
    fun _ hw hz => price_eq_of_terminal hp hq hw hz⟩
  have hne : i ≠ j := fun he => hi.ne (he ▸ hj)
  simp [terminalWeights, hne]

end

end NestedRollouts.Statistics.Estimation.NestedRollout

module

public import NestedRollouts.Foundations.Probability.Binomial
public import NestedRollouts.Foundations.Probability.Bernoulli
public import NestedRollouts.Foundations.Probability.Hoeffding

@[expose] public section

/-! # Bernoulli count law and Hoeffding tail for the binomial distribution -/

namespace NestedRollouts.Foundations.Probability

open Finset

/-- The number of successes in `n` independent Bernoulli trials has the
binomial law. -/
theorem pushMass_count_bernoulli (n k : ℕ) (p : ℝ) :
    pushMass (fun r : Fin n → Bool => (univ.filter fun i => r i = true).card)
        (tensor fun _ : Fin n => bernoulliVec p) k = binomialMass n k p := by
  have h := pushMass_card_filter_tensor (I := Fin n) (bernoulliVec p)
    (by simp [bernoulliVec]) {true} k
  simp only [Set.mem_singleton_iff, Fintype.card_fin] at h
  rw [h]
  congr 1
  rw [eventMass_def]; simp [bernoulliVec]


/-- Hoeffding's bound for the binomial law: for `p ∈ [0, 1]` and `t ≥ 0`, the
counts with `t ≤ |k / n - p|` have mass at most `2 exp(-2 n t²)`. -/
theorem sum_binomialMass_abs_sub_ge_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∑ k ∈ (range (n + 1)).filter (fun k : ℕ => t ≤ |(k : ℝ) / n - p|), binomialMass n k p ≤
      2 * Real.exp (-2 * n * t ^ 2) := by
  classical
  let count : (Fin n → Bool) → ℕ := fun r => (univ.filter fun i => r i = true).card
  let W := tensor fun _ : Fin n => bernoulliVec p
  have hW : IsProbVec (bernoulliVec p) := isProbVec_bernoulliVec h0 h1
  have score (r : Fin n → Bool) :
      (∑ i, (if r i then (1 : ℝ) else 0)) = count r := by
    simp [count, Finset.sum_boole]
  have hoeff := eventMass_iid_abs_mean_sub_ge_le hW (g := fun b => if b then (1 : ℝ) else 0)
    (lo := 0) (hi := 1) (fun x _ => by cases x <;> simp) n ht
  have mean : NestedRollouts.Foundations.Decision.expectation (bernoulliVec p)
      (fun b => if b then (1 : ℝ) else 0) = p := by
    simp [NestedRollouts.Foundations.Decision.expectation, bernoulliVec]
  simp only [mean, score, sub_zero, one_pow, div_one] at hoeff
  refine le_trans (le_of_eq ?_) hoeff
  have into (r : Fin n → Bool) (_ : r ∈ univ) : count r ∈ range (n + 1) := by
    simpa [count, Nat.lt_succ_iff] using Finset.card_le_univ (univ.filter fun i => r i = true)
  rw [eventMass_def, Finset.sum_filter]
  calc ∑ k ∈ range (n + 1), (if t ≤ |(k : ℝ) / n - p| then binomialMass n k p else 0)
      = ∑ k ∈ range (n + 1), ∑ r ∈ univ.filter (fun r => count r = k),
          (if t ≤ |(count r : ℝ) / n - p| then W r else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← pushMass_count_bernoulli n k p, Finset.sum_filter]
        unfold pushMass
        by_cases hc : t ≤ |(k : ℝ) / n - p|
        · rw [if_pos hc]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : count r = k
          · simp only [count, W] at hr ⊢; simp [hr, hc]
          · simp only [count, W] at hr ⊢; simp [hr]
        · rw [if_neg hc]
          symm
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr : count r = k
          · simp only [count, W] at hr ⊢; simp [hr, hc]
          · simp only [count, W] at hr ⊢; simp [hr]
    _ = _ := Finset.sum_fiberwise_of_maps_to into _


end NestedRollouts.Foundations.Probability

module

public import NestedRollouts.Statistics.Estimation.NestedInactiveOdds

@[expose] public section

/-! # A zero weight at the largest rollout probability

When no weight is assigned to the last observation, the lower probabilities
can move upwards by a common odds factor while the last observation stays
fixed. The moment correction reduces the size of every nonzero coefficient.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset Filter Topology

noncomputable section

variable {d k : ℕ} {q : ℝ} {p w : Fin k → ℝ}

namespace Inactive

def move (q s x : ℝ) : ℝ := if x = q then q else dilate s x

def adjust (d : ℕ) (p w : Fin k → ℝ) (s : ℝ) (i : Fin k) : ℝ :=
  w i * factor s (p i) ^ d

theorem schedule_move (hp : Schedule q p) : ∃ s ∈ Set.Ioo (0 : ℝ) 1,
    Schedule q (move q s ∘ p) := by
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, p i ≠ q → dilate s (p i) < q := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : p i = q
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have hc : ContinuousAt (fun s => dilate s (p i)) 0 := by
      unfold dilate factor
      exact continuousAt_const.div (by fun_prop) (by norm_num)
    have hl : dilate 0 (p i) < q := by
      simpa [dilate, factor] using lt_of_le_of_ne (hp.2.1 i).2 hi
    filter_upwards [hc.tendsto.mono_left nhdsWithin_le_nhds |>.eventually
      (gt_mem_nhds hl)] with s hs using fun _ => hs
  obtain ⟨s, h, hs, hs'⟩ := (hsmall.and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨s, ⟨hs, hs'⟩, ?_, ?_, ?_⟩
  · intro i j hij
    have hi := (hp.1 hij).trans_le (hp.2.1 j).2
    simp only [Function.comp_apply, move, ite_eq_right hi.ne]
    by_cases he : p j = q
    · rw [ite_eq_left he]
      exact h i hi.ne
    rw [ite_eq_right he]
    exact dilate_lt hs hs' (hp.2.1 i).1 (hp.2.1 j).1 (hp.1 hij)
  · intro i
    have hi := (hp.2.1 i).1
    simp only [Function.comp_apply, move]
    split
    · next he => exact ⟨he ▸ hi, le_rfl⟩
    · next he => exact ⟨div_pos hi (factor_pos hs hs' hi), (h i he).le⟩
  · obtain ⟨i, hi⟩ := hp.2.2
    exact ⟨i, by simp [move, hi]⟩

theorem exact_move (hp : Schedule q p) (hw : ExactWeights d p w)
    (hz : ∀ i, p i = q → w i = 0) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ExactWeights d (move q s ∘ p) (adjust d p w s) := by
  intro j hj hjd
  refine Eq.trans ?_ (shifted_moment s hw (d-j) hj (by omega))
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, move, adjust]
  by_cases hi : p i = q
  · simp [hz i hi]
  rw [ite_eq_right hi, dilate, div_pow,
    show factor s (p i) ^ d = factor s (p i) ^ j * factor s (p i) ^ (d-j) from
      by rw [← pow_add, Nat.add_sub_of_le hjd]]
  have ht := factor_pos hs hs' (hp.2.1 i).1
  field_simp

theorem price_move (hp : Schedule q p) (hq : q < 1) (hd : 1 ≤ d)
    (hz : ∀ i, p i = q → w i = 0) {a : Fin k} (ha : w a ≠ 0)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    price (move q s ∘ p) (adjust d p w s) < price p w := by
  have hi (i : Fin k) := (hp.2.1 i).1
  have hi' (i : Fin k) := (hp.2.1 i).2.trans_lt hq
  have shrink (i : Fin k) (h : w i ≠ 0) : |adjust d p w s i| < |w i| := by
    rw [adjust, abs_mul, abs_of_pos (pow_pos (factor_pos hs hs' (hi i)) d)]
    exact mul_lt_of_lt_one_right (abs_pos.mpr h)
      (pow_lt_one₀ (factor_pos hs hs' (hi i)).le (factor_lt hs (hi' i)) (by omega))
  have strict (i j : Fin k) (u : w i ≠ 0) (v : w j ≠ 0) :
      |adjust d p w s i| * |adjust d p w s j| *
        corr ((move q s ∘ p) i) ((move q s ∘ p) j) < |w i| * |w j| * corr (p i) (p j) := by
    have hu : p i ≠ q := fun e => u (hz i e)
    have hv : p j ≠ q := fun e => v (hz j e)
    simp only [Function.comp_apply, move, ite_eq_right hu, ite_eq_right hv,
      corr_dilate hs hs' (hi i) (hi' i) (hi j) (hi' j)]
    refine mul_lt_mul_of_pos_right ?_ (corr_pos (hi i) (hi' i) (hi j) (hi' j))
    exact (mul_le_mul_of_nonneg_right (shrink i u).le (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (shrink j v) (abs_pos.mpr u))
  have weak (i j : Fin k) :
      |adjust d p w s i| * |adjust d p w s j| *
        corr ((move q s ∘ p) i) ((move q s ∘ p) j) ≤ |w i| * |w j| * corr (p i) (p j) := by
    by_cases u : w i = 0
    · simp [adjust, u]
    by_cases v : w j = 0
    · simp [adjust, v]
    exact (strict i j u v).le
  exact sum_lt_sum (fun i _ => sum_le_sum fun j _ => weak i j)
    ⟨a, mem_univ _, sum_lt_sum (fun j _ => weak a j) ⟨a, mem_univ _, strict a a ha ha⟩⟩

end Inactive

/-- A zero-weight last round can be improved even at degree one. -/
theorem inactiveEndpoint (hd : 1 ≤ d) (hq : q < 1) (hp : Schedule q p)
    (hw : ExactWeights d p w) (hz : ∀ i, p i = q → w i = 0) :
    ∃ p' w' : Fin k → ℝ, Schedule q p' ∧ ExactWeights d p' w' ∧ price p' w' < price p w := by
  have ha : ∃ a, w a ≠ 0 := by
    by_contra! h
    simpa [h] using hw 1 le_rfl hd
  obtain ⟨a, ha⟩ := ha
  obtain ⟨s, ⟨hs, hs'⟩, hm⟩ := Inactive.schedule_move hp
  exact ⟨_, _, hm, Inactive.exact_move hp hw hz hs hs', Inactive.price_move hp hq hd hz ha hs hs'⟩

end

end NestedRollouts.Statistics.Estimation.NestedRollout

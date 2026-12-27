module

public import NestedRollouts.Statistics.Estimation.NestedBudget
public import NestedRollouts.Statistics.Estimation.NestedSharp
public import NestedRollouts.Statistics.Estimation.NestedFixed

@[expose] public section

/-! # Passing variance guarantees through changing populations

Only fixed finite tests enter the compactness argument. The same limit design
then works for the entire unbounded family of tests. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open Filter
open scoped Topology NNReal

variable {k n d : ℕ} {q C : ℝ} {p w : Fin k → ℝ}

theorem atMean_lipschitz (q : ℝ) (f : Response n) :
    ∃ L, LipschitzOnWith L (atMean f) (Set.Icc 0 q) := by
  induction n with
  | zero =>
    have h : atMean f = fun _ => f default := by
      funext x
      simp [atMean, expectation, tensor]
      exact congrArg f (Subsingleton.elim _ _)
    rw [h]
    exact ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
  | succ n ih =>
    obtain ⟨_, ht⟩ := ih (branch f true)
    obtain ⟨_, hf⟩ := ih (branch f false)
    have h : atMean f = fun t => t * atMean (branch f true) t +
        (1 - t) * atMean (branch f false) t := funext (atMean_succ f)
    rw [h]
    obtain ⟨A, ha⟩ := exists_lipschitz_product LipschitzWith.id.lipschitzOnWith ht
    obtain ⟨B, hb⟩ := exists_lipschitz_product
      ((LipschitzWith.const (1 : ℝ)).sub LipschitzWith.id).lipschitzOnWith hf
    exact ⟨A+B, ha.add hb⟩

theorem fixedSharp : FixedSharp := by
  intro k q C p w hp hq
  constructor
  · intro h
    refine price_of_probe_bounds hp hq w (fun {m} f v hv hv' => ?_)
    exact (h (m+2)).test hp hq le_rfl f (by linarith) hv'
  · intro h n
    exact (roundBudget_of_price (d := 0) hp hq h).zero hp hq

def slack (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem slack_pos (n : ℕ) : 0 < slack n := by unfold slack; positivity

theorem slack_le_one (n : ℕ) : slack n ≤ 1 := by
  unfold slack
  rw [div_le_iff₀ (by positivity)]
  simp

theorem slack_zero : Tendsto slack atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- An unmodulated two-bit contrast controls the signed bridge energy. -/
theorem bridge_bound (hp : Schedule q p) (hq : q < 1)
    (h : ZeroBudget (n+2) p w (C + slack n)) : energy bridge p w ≤ C + 1 := by
  let f : Response 0 := fun _ => 1
  have hm (t : ℝ) : atMean f t = 1 := by simp [f, atMean, tensor, expectation]
  have hv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : atVar (probe f) t ≤ 2 := by
    rw [atVar_probe f ht.1 ht.2]
    have he : (fun z => f z ^ 2) = f := by funext z; simp [f]
    rw [he, hm]
    nlinarith [sq_nonneg (2*t-1)]
  have H := h.test hp hq (by omega) f (by norm_num : (0 : ℝ) < 2) hv
  simp only [hm, mul_one] at H
  linarith [slack_le_one n]

theorem price_after_compactness {P W : ℕ → Fin k → ℝ}
    (hq : q < 1) (hp : Schedule q p)
    (hP : ∀ n, Schedule q (P n))
    (hW : ∀ n, ZeroBudget (n+2) (P n) (W n) (C + slack n))
    (ht : ∀ (b : ℝ → ℝ) (L : ℝ≥0), LipschitzOnWith L b (Set.Icc 0 q) →
      ∀ D : ℝ, (∀ᶠ n in atTop,
        energy bridge (P n) (fun i => W n i * b (P n i)) ≤ D) →
        energy bridge p (fun i => w i * b (p i)) ≤ D) :
    price p w ≤ C := by
  refine price_of_probe_bounds hp hq w (fun {m} f v hv hf => ?_)
  obtain ⟨L, hL⟩ := atMean_lipschitz q f
  by_contra! h
  obtain ⟨D, hD, hD'⟩ := exists_between h
  have hlim : Tendsto (fun n => v * (C + slack n)) atTop (𝓝 (v * C)) := by
    simpa only [add_zero] using (slack_zero.const_add C).const_mul v
  have he : ∀ᶠ n in atTop, energy bridge (P n)
      (fun i => W n i * atMean f (P n i)) ≤ D / 2 := by
    filter_upwards [eventually_ge_atTop m, hlim.eventually (gt_mem_nhds hD)] with n hn hd
    have hb := (hW n).test (hP n) hq (by omega) f (by linarith : 0 < v) hf
    linarith
  linarith [ht _ L hL _ he]

end

end NestedRollouts.Statistics.Estimation.NestedRollout

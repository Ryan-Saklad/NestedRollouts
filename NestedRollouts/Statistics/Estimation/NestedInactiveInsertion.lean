module

public import NestedRollouts.Statistics.Estimation.NestedInactiveCorner

@[expose] public section

/-! # Inserting a new rollout rate

The first-order change of the absolute weights is exact on a one-sided
interval. The residual change of price is quadratic. Interpolation makes
the estimator exact on the entire perturbation, including every value
in that interval.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout.Inactive

open Finset Filter Topology

noncomputable section

variable {d k : ℕ} {q x : ℝ} {p w : Fin k → ℝ} {o a : Fin k}

def slot (p : Fin k → ℝ) (o : Fin k) (x : ℝ) (i : Fin k) : ℝ :=
  if i = o then x else p i

def change (p w : Fin k → ℝ) (o a : Fin k) (x : ℝ) (i : Fin k) : ℝ :=
  (if i = o then 1 else 0) - orient (w a) * orient (w i) * coeff p w x i

def reweight (p w : Fin k → ℝ) (o a : Fin k) (x t : ℝ) (i : Fin k) : ℝ :=
  w i + t * ((if i = o then orient (w a) else 0) - orient (w a) * coeff p w x i)

theorem reweight_exact (hp : Schedule q p) (hq : q < 1)
    (hw : ExactWeights d p w) (ho : w o = 0) (a : Fin k) (x t : ℝ) :
    ExactWeights d (slot p o x) (reweight p w o a x t) := by
  intro j hj hjd
  calc
    _ = (∑ i, w i * (p i)^j) + t *
        ((∑ i, if i = o then orient (w a) * x^j else 0) -
           orient (w a) * ∑ i, coeff p w x i * (p i)^j) := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : i = o
      · subst i
        simp [reweight, slot, coeff_inactive _ _ ho, ho]
        ring
      · simp only [reweight, slot, ite_eq_right hi]
        ring
    _ = 1 := by simp [hw j hj hjd, coeff_moment hp hq hw hj hjd x]

theorem abs_reweight (p : Fin k → ℝ) (ho : w o = 0) (a : Fin k) (x : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, |reweight p w o a x t i| =
      |w i| + t * change p w o a x i := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : i = o
  · subst i
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simp [reweight, change, ho, coeff_inactive _ _ ho, abs_mul, abs_of_pos ht']
  by_cases hz : w i = 0
  · exact Eventually.of_forall fun t => by
      simp [reweight, change, hi, coeff_inactive _ _ hz, hz]
  have hc : ContinuousAt (fun t => |w i| + t * change p w o a x i) 0 := by fun_prop
  have hz' : 0 < |w i| + 0 * change p w o a x i := by simpa using abs_pos.mpr hz
  filter_upwards [hc.tendsto.mono_left nhdsWithin_le_nhds |>.eventually
    (lt_mem_nhds hz')] with t ht
  have h : reweight p w o a x t i = orient (w i) * (|w i| + t * change p w o a x i) := by
    rw [mul_add, orient_abs]
    simp only [reweight, change, ite_eq_right hi]
    linear_combination t * orient (w a) * coeff p w x i * orient_mul (w i)
  rw [h, abs_mul, abs_orient, one_mul, abs_of_pos ht]

theorem pot_slot (p : Fin k → ℝ) (ho : w o = 0) (x y : ℝ) :
    pot (slot p o x) w y = pot p w y := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = o
  · simp [hi, ho]
  · simp [slot, hi]

theorem price_eq (p w : Fin k → ℝ) :
    price p w = ∑ i, |w i| * pot p w (p i) := by
  simp only [price, energy, pot, mul_sum, mul_assoc]

theorem price_slot (p : Fin k → ℝ) (ho : w o = 0) (x : ℝ) :
    price (slot p o x) w = price p w := by
  rw [price_eq, price_eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = o
  · simp [hi, ho]
  · simp [pot_slot p ho, slot, hi]

theorem linear_change (p : Fin k → ℝ) (ho : w o = 0) (a : Fin k) (x : ℝ) :
    (∑ i, change p w o a x i * pot (slot p o x) w (slot p o x i)) =
      pot p w x - dual p w a x := by
  have hsum : (∑ i, if i = o then pot p w x else 0) = pot p w x := by simp
  unfold dual
  rw [← hsum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pot_slot p ho]
  by_cases hi : i = o
  · subst i
    simp [slot, change, coeff_inactive _ _ ho]
  · simp [slot, change, hi]

private theorem symmetric_corr (x y : ℝ) : corr x y = corr y x := by
  rw [corr, corr, bridge, bridge, min_comm, mul_comm x y,
    mul_comm (Real.sqrt _) (Real.sqrt _)]

theorem expansion (p w u : Fin k → ℝ) (t : ℝ) :
    energy corr p (fun i => |w i| + t * u i) = price p w +
    t * (2 * (∑ i, u i * pot p w (p i)) + t * energy corr p u) := by
  let L := ∑ i, u i * pot p w (p i)
  have hl : (∑ i, ∑ j, u i * |w j| * corr (p i) (p j)) = L := by
    simp only [L, pot, mul_sum, mul_assoc]
  have hr : (∑ i, ∑ j, |w i| * u j * corr (p i) (p j)) = L := by
    rw [sum_comm, ← hl]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [symmetric_corr, mul_comm |w j|]
  calc
    _ = price p w + t * (((∑ i, ∑ j, u i * |w j| * corr (p i) (p j)) +
        (∑ i, ∑ j, |w i| * u j * corr (p i) (p j))) + t * energy corr p u) := by
      simp only [price, energy, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [hl, hr, ← two_mul]

/-- For a fresh rate with negative first variation, every sufficiently
small positive transfer gives strictly smaller price. -/
theorem reweight_better (ho : w o = 0) (hx : pot p w x < dual p w a x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), price (slot p o x) (reweight p w o a x t) < price p w := by
  let b := energy corr (slot p o x) (change p w o a x)
  have hc : ContinuousAt (fun t => 2 * (pot p w x - dual p w a x) + t * b) 0 := by
    fun_prop
  have hn : 2 * (pot p w x - dual p w a x) + 0 * b < 0 := by linarith
  filter_upwards [abs_reweight p ho a x, self_mem_nhdsWithin,
    hc.tendsto.mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hn)] with t ht ht' he
  unfold price
  rw [funext ht, expansion, price_slot p ho, linear_change p ho]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht' he)

end

end NestedRollouts.Statistics.Estimation.NestedRollout.Inactive

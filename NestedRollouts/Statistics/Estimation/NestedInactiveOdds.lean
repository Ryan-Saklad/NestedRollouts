module

public import NestedRollouts.Statistics.Estimation.NestedRolloutStatement
public import Mathlib.Tactic

@[expose] public section

/-! # Dilation of the rollout odds

The normalized Bernoulli bridge depends only on the difference of the logits.
A common dilation of the odds thus preserves all correlations. Reweighting by
the degree-d power of the fractional linear denominator preserves every
positive-order moment through order d.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset Real

noncomputable section

variable {d k : ℕ} {p w : Fin k → ℝ}

/-- Correlations are strictly positive at all interior rates. -/
theorem corr_pos {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1) :
    0 < corr x y := by
  have hxy : x * y < min x y := lt_min (by nlinarith) (by nlinarith)
  exact div_pos (sub_pos.mpr hxy) (mul_pos
    (sqrt_pos_of_pos (mul_pos hx (sub_pos.mpr hx')))
    (sqrt_pos_of_pos (mul_pos hy (sub_pos.mpr hy'))))

namespace Inactive

def factor (s x : ℝ) := 1 - s + s*x

def dilate (s x : ℝ) := x / factor s x

variable {s x y : ℝ}

theorem factor_pos (hs : 0 < s) (hs' : s < 1) (hx : 0 < x) : 0 < factor s x :=
  add_pos (sub_pos.mpr hs') (mul_pos hs hx)

theorem factor_lt (hs : 0 < s) (hx' : x < 1) : factor s x < 1 := by
  unfold factor
  nlinarith

theorem dilate_lt (hs : 0 < s) (hs' : s < 1) (hx : 0 < x) (hy : 0 < y) (h : x < y) :
    dilate s x < dilate s y := by
  rw [dilate, dilate, div_lt_div_iff₀ (factor_pos hs hs' hx) (factor_pos hs hs' hy)]
  unfold factor
  nlinarith

theorem bridge_dilate (hs : 0 < s) (hs' : s < 1) (hx : 0 < x) (hy : 0 < y) :
    bridge (dilate s x) (dilate s y) =
      (1-s) * bridge x y / (factor s x * factor s y) := by
  have hf := factor_pos hs hs' hx
  have hg := factor_pos hs hs' hy
  unfold bridge
  rcases lt_trichotomy x y with h | rfl | h
  · rw [min_eq_left h.le, min_eq_left (dilate_lt hs hs' hx hy h).le]
    unfold dilate
    field_simp
    unfold factor
    ring
  · rw [min_self, min_self]
    unfold dilate
    field_simp
    unfold factor
    ring
  · rw [min_eq_right h.le, min_eq_right (dilate_lt hs hs' hy hx h).le]
    unfold dilate
    field_simp
    unfold factor
    ring

theorem root_dilate (hs : 0 < s) (hs' : s < 1) (hx : 0 < x) (hx' : x < 1) :
    √(dilate s x * (1 - dilate s x)) = √(1-s) * √(x * (1-x)) / factor s x := by
  have h := bridge_dilate hs hs' hx hx
  simp only [bridge, min_self] at h
  have he : dilate s x * (1 - dilate s x) =
      (1-s) * (x * (1-x)) / (factor s x)^2 := by
    simpa only [mul_sub, mul_one, sq] using h
  rw [he, sqrt_div (mul_nonneg (sub_nonneg.mpr hs'.le)
    (mul_nonneg hx.le (sub_nonneg.mpr hx'.le))), sqrt_sq (factor_pos hs hs' hx).le,
    sqrt_mul (sub_nonneg.mpr hs'.le)]

theorem corr_dilate (hs : 0 < s) (hs' : s < 1) (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1) : corr (dilate s x) (dilate s y) = corr x y := by
  unfold corr
  rw [bridge_dilate hs hs' hx hy, root_dilate hs hs' hx hx', root_dilate hs hs' hy hy']
  have hf := factor_pos hs hs' hx
  have hg := factor_pos hs hs' hy
  have ha := sqrt_pos_of_pos (mul_pos hx (sub_pos.mpr hx'))
  have hb := sqrt_pos_of_pos (mul_pos hy (sub_pos.mpr hy'))
  have hc := sqrt_pos_of_pos (sub_pos.mpr hs')
  have hd := sq_sqrt (sub_nonneg.mpr hs'.le)
  field_simp
  rw [hd, mul_comm]

theorem shifted_moment (s : ℝ) (hw : ExactWeights d p w) (m : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (hjm : j + m ≤ d) : ∑ i, w i * (p i)^j * (factor s (p i))^m = 1 := by
  induction m generalizing j with
  | zero => simpa using hw j hj (by omega)
  | succ m ih =>
    calc
      _ = (1-s) * (∑ i, w i * (p i)^j * (factor s (p i))^m) +
          s * ∑ i, w i * (p i)^(j+1) * (factor s (p i))^m := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [pow_succ, pow_succ]
        unfold factor
        ring
      _ = 1 := by rw [ih hj (by omega), ih (j := j+1) (by omega) (by omega)]; ring

end Inactive

end

end NestedRollouts.Statistics.Estimation.NestedRollout

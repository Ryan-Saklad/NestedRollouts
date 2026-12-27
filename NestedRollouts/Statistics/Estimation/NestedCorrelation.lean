module

public import NestedRollouts.Statistics.Estimation.NestedMoments

@[expose] public section

/-! # A uniform correlation bound for nested treatment assignments

The product step specializes H. S. Witsenhausen, *On sequences of pairs of
dependent random variables* (1975), doi:10.1137/0128010, to threshold bits.
The mean-zero variance cap need not be attained at either round. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

theorem corr_symm (p q : ℝ) : corr p q = corr q p := by
  unfold corr bridge
  rw [min_comm, mul_comm p q, mul_comm (Real.sqrt _)]

theorem corr_nonneg {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ corr p q := by
  refine div_nonneg (sub_nonneg.mpr (le_min ?_ ?_)) (by positivity)
  · exact mul_le_of_le_one_right hp hq'
  · exact mul_le_of_le_one_left hq hp'

private theorem one_pair {p q : ℝ} (hp : 0 < p) (hq : q < 1) (hpq : p ≤ q) (x y : ℝ) :
    2 * |p * (1-q) * (x*y)| ≤ corr p q * (p*(1-p)*x^2 + q*(1-q)*y^2) := by
  have hp' := hpq.trans_lt hq
  have hq' := hp.trans_le hpq
  have hx : 0 < p * (1-p) := by exact mul_pos hp (sub_pos.mpr hp')
  have hy : 0 < q * (1-q) := by exact mul_pos hq' (sub_pos.mpr hq)
  have hz : 0 < p * (1-q) := mul_pos hp (sub_pos.mpr hq)
  have hs : 2 * (Real.sqrt (p*(1-p))*|x|) * (Real.sqrt (q*(1-q))*|y|) ≤
      p*(1-p)*x^2 + q*(1-q)*y^2 := by
    have hb := sq_nonneg (Real.sqrt (p*(1-p))*|x| - Real.sqrt (q*(1-q))*|y|)
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le,
      sq_abs, sq_abs] at hb
    linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs
    (corr_nonneg hp.le hp'.le hq'.le hq.le))
  rw [abs_mul, abs_of_pos hz, abs_mul, corr, bridge, min_eq_left hpq]
  field_simp

private theorem abs_sum {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) (a b c e : ℝ) :
    2*|p*a+(q-p)*b+(1-q)*c+e| ≤
      p*(2*|a|)+(q-p)*(2*|b|)+(1-q)*(2*|c|)+2*|e| := by
  have h1 := abs_add_le (p*a) ((q-p)*b)
  have h2 := abs_add_le (p*a+(q-p)*b) ((1-q)*c)
  have h3 := abs_add_le (p*a+(q-p)*b+(1-q)*c) e
  rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hpq)] at h1
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hq)] at h2
  linarith

private theorem ordered_cov {p q : ℝ} (hp : 0 < p) (hq : q < 1) (hpq : p ≤ q)
    {n : ℕ} (f g : Response n) :
    2 * |pairCov f g p q| ≤ corr p q * (atVar f p + atVar g q) := by
  have hp' := hpq.trans_lt hq
  have hq' := hp.trans_le hpq
  induction n with
  | zero =>
    have hv (f : Response 0) (p : ℝ) : atVar f p = 0 := by
      simp [atVar, variance, expectation, centered, tensor]
    have hc : pairCov f g p q = 0 := by
      simp only [pairCov, pairMoment, atMean, expectation, tensor, Fintype.sum_unique,
        Finset.univ_eq_empty, prod_empty, one_mul, sub_eq_zero]
      exact congrArg₂ (· * ·) (congrArg f (Subsingleton.elim _ _))
        (congrArg g (Subsingleton.elim _ _))
    rw [hv, hv, hc]
    simp
  | succ n ih =>
    rw [pairCov_succ f g hpq, atVar_succ f hp.le hp'.le, atVar_succ g hq'.le hq.le]
    refine le_trans (abs_sum hp.le hq.le hpq _ _ _ _) ?_
    have h1 := mul_le_mul_of_nonneg_left (ih (branch f true) (branch g true)) hp.le
    have h2 := mul_le_mul_of_nonneg_left (ih (branch f false) (branch g true))
      (sub_nonneg.mpr hpq)
    have h3 := mul_le_mul_of_nonneg_left (ih (branch f false) (branch g false))
      (sub_nonneg.mpr hq.le)
    have h4 := one_pair hp hq hpq
      (atMean (branch f true) p - atMean (branch f false) p)
      (atMean (branch g true) q - atMean (branch g false) q)
    refine le_trans (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) ?_
    exact le_of_eq (by ring)

theorem nestedCorrelation : NestedCorrelation := by
  intro n f g p q hp hp' hq hq'
  rcases le_total p q with h | h
  · exact ordered_cov hp hq' h f g
  rw [pairCov_flip, corr_symm, add_comm]
  exact ordered_cov hq hp' h g f

theorem correlationBound : CorrelationBound := by
  intro n k p w q v f h hq hf
  unfold risk price energy
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hi := (h.2.1 i).1
  have hj := (h.2.1 j).1
  have hi' := (h.2.1 i).2.trans_lt hq
  have hj' := (h.2.1 j).2.trans_lt hq
  have hc := corr_nonneg hi.le hi'.le hj.le hj'.le
  have he : |pairCov f f (p i) (p j)| ≤ corr (p i) (p j) * v := by
    have hu := (nestedCorrelation f f hi hi' hj hj').trans
      (mul_le_mul_of_nonneg_left (add_le_add (hf i) (hf j)) hc)
    linarith
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul, abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
  exact le_of_eq (by ring)

end

end NestedRollouts.Statistics.Estimation.NestedRollout

module

public import NestedRollouts.Statistics.Estimation.Examples.NestedTwoRounds
public import NestedRollouts.Statistics.Estimation.NestedCorrelation
public import NestedRollouts.Statistics.Estimation.NestedProbe
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # A finite separation for three rollout rounds

The question of exact optimality of shifted Chebyshev nodes is stated in
CausalSmith CSWP-2026-004v2, §4.1. The two experiments here use
the same monotone Bernoulli assignment with a measured-round cap. -/

namespace NestedRollouts.Statistics.Estimation.Examples

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open NestedRollouts.Statistics.Estimation.NestedRollout

variable {n : ℕ}

/-- A third unit changes the size of a contrast between two units. -/
def modifier (n : ℕ) : Response (n + 1) := fun z => if z 0 then 2 else 1

theorem modifier_moment {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) :
    pairMoment (modifier n) (modifier n) p q = 1 + 2*p + q := by
  have a : branch (modifier n) true = fun _ => 2 := by
    funext z
    simp [branch, modifier]
  have b : branch (modifier n) false = fun _ => 1 := by
    funext z
    simp [branch, modifier]
  rw [pairMoment_succ _ _ hpq, a, b, pairMoment_const _ _ hp (hpq.trans hq) (hp.trans hpq) hq,
    pairMoment_const _ _ hp (hpq.trans hq) (hp.trans hpq) hq,
    pairMoment_const _ _ hp (hpq.trans hq) (hp.trans hpq) hq]
  ring

theorem probe_covariance {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) :
    pairCov (probe (modifier n)) (probe (modifier n)) p q =
    2 * (p - p*q) * (1 + 2*p + q) := by
  rw [pairCov_probe, modifier_moment hp hq hpq, bridge, min_eq_left hpq]

theorem probe_variance {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    atVar (probe (modifier n)) p = 2 * (p - p*p) * (1 + 2*p + p) := by
  rw [← pairCov_diag _ hp hp', probe_covariance hp hp' (le_refl p)]

theorem lobatto_two (q : ℝ) : lobatto 2 q = ![q/2, q] := by
  funext i
  fin_cases i
  · norm_num [lobatto, Real.cos_pi_div_two]
  · norm_num [lobatto, show Real.pi * 2 / 2 = Real.pi by ring]

private theorem grid_min {a b : ℝ} (hw : a * (2/5) + b * (4/5) = 1) :
    953/570 ≤ a^2*(132/125) + b^2*(136/125) + 2*a*b*(52/125) := by
  have hb : b = 5/4 - a/2 := by linarith
  rw [hb]
  nlinarith [sq_nonneg (a - 10/57)]

private theorem alternate_corr : corr (16/25) (4/5) = 2/3 := by
  unfold corr bridge
  rw [← Real.sqrt_mul (by norm_num)]
  have hs : Real.sqrt ((16/25 * (1-16/25)) * (4/5 * (1-4/5))) = 24/125 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  rw [hs]
  norm_num

private theorem two_sched (p : ℝ) (hp : 0 < p) (hp' : p < 4/5) :
    Schedule (4/5) ![p, 4/5] := by
  refine ⟨?_, ?_, ⟨1, rfl⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    exact hp'
  intro i
  fin_cases i
  · exact ⟨hp, hp'.le⟩
  · norm_num

theorem twoPointSeparation : TwoPointSeparation := by
  intro m
  dsimp only
  rw [lobatto_two, show (4:ℝ)/5/2 = 2/5 by norm_num]
  refine ⟨two_sched _ (by norm_num) (by norm_num), two_sched _ (by norm_num) (by norm_num),
    ?_, ?_, ⟨probe (modifier m), meanOrder_probe _ _, ?_, ?_⟩, by norm_num⟩
  · intro j hj hj'
    obtain rfl : j = 1 := by omega
    norm_num [Fin.sum_univ_two]
  · intro g hg
    have h0 : atVar g (16/25) ≤ 136/125 := hg 0
    have h1 : atVar g (4/5) ≤ 136/125 := hg 1
    have hc := nestedCorrelation g g (show (0:ℝ) < 16/25 by norm_num) (by norm_num)
      (show (0:ℝ) < 4/5 by norm_num) (by norm_num)
    rw [alternate_corr] at hc
    rw [twoPointRisk_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)]
    change (5/16:ℝ)^2 * atVar g (16/25) + 1^2 * atVar g (4/5) +
      2 * (5/16) * 1 * pairCov g g (16/25) (4/5) ≤ _
    linarith [le_abs_self (pairCov g g (16/25) (4/5))]
  · intro i
    fin_cases i <;> rw [probe_variance (by norm_num) (by norm_num)] <;> norm_num
  intro w h
  have he := h 1 le_rfl le_rfl
  simp only [Fin.sum_univ_two, pow_one] at he
  rw [twoPointRisk_eq _ _ _ (by norm_num) (by norm_num) (by norm_num),
    probe_variance (by norm_num) (by norm_num),
    probe_variance (by norm_num) (by norm_num), probe_covariance (by norm_num)
      (by norm_num) (by norm_num)]
  have hlo := grid_min (a := w 0) (b := w 1) he
  norm_num
  linarith

end

end NestedRollouts.Statistics.Estimation.Examples

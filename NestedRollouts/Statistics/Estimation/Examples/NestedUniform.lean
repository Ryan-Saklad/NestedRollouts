module

public import NestedRollouts.Statistics.Estimation.Examples.NestedUniformMoments

@[expose] public section

/-! # Finite failure of the shifted Chebyshev grid under the every-rate cap

The competing bound uses the correlation of Bernoulli ranks. The single
lower witness passes a variance restriction on the entire unit interval. -/

namespace NestedRollouts.Statistics.Estimation.Examples

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open NestedRollouts.Statistics.Estimation.NestedRollout

private theorem schedule_aux {p : ℝ} (hp : 0 < p) (hp' : p < 12/23) :
    Schedule (12/23) ![p, 12/23] := by
  refine ⟨?_, ?_, ⟨1,rfl⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    exact hp'
  intro i
  fin_cases i
  · exact ⟨hp,hp'.le⟩
  · norm_num

private theorem competing_corr : corr (1/2) (12/23) ≤ 45/47 := by
  unfold corr bridge
  rw [← Real.sqrt_mul (by norm_num), min_eq_left (by norm_num)]
  rw [div_le_iff₀ (by positivity)]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ (1/2*(1-1/2))*(12/23*(1-12/23)) by norm_num)
  nlinarith [Real.sqrt_nonneg ((1/2*(1-1/2))*(12/23*(1-12/23)))]

private theorem grid_lower {a b : ℝ} (hw : a * (6/23) + b * (12/23) = 1) :
    1767491/3174 ≤ a^2*(33584316/279841) + b^2*(42419784/279841) +
      2*a*b*(21209892/279841) := by
  have hb : b = 23/12 - a/2 := by linarith
  rw [hb]
  nlinarith [sq_nonneg a]

theorem uniformSeparation : UniformSeparation := by
  intro m
  dsimp only
  rw [lobatto_two, show (12:ℝ)/23/2 = 6/23 by norm_num]
  refine ⟨schedule_aux (by norm_num) (by norm_num), schedule_aux (by norm_num) (by norm_num),
    ?_, ?_, ⟨probe (twoAux m), meanOrder_probe _ _, atMean_probe _,
      fun _ ht => four_cap ht.1 ht.2, ?_⟩, by norm_num⟩
  · intro j hj hj'
    obtain rfl : j = 1 := by omega
    norm_num [Fin.sum_univ_two]
  · intro g hg
    have h0 : atVar g (1/2) ≤ 121269/800 := hg 0
    have h1 : atVar g (12/23) ≤ 121269/800 := hg 1
    have hc := nestedCorrelation g g (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
      (show (0:ℝ) < 12/23 by norm_num) (by norm_num)
    have hu := hc.trans (mul_le_mul_of_nonneg_left (add_le_add h0 h1)
      (corr_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    have hv := hu.trans (mul_le_mul_of_nonneg_right competing_corr (by norm_num))
    rw [twoPointRisk_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)]
    change (1/46:ℝ)^2 * atVar g (1/2) + (91/48)^2 * atVar g (12/23) +
      2 * (1/46) * (91/48) * pairCov g g (1/2) (12/23) ≤ _
    linarith only [h0, h1, hv, le_abs_self (pairCov g g (1/2) (12/23))]
  intro w h
  have he := h 1 le_rfl le_rfl
  simp only [Fin.sum_univ_two, pow_one] at he
  rw [twoPointRisk_eq _ _ _ (by norm_num) (by norm_num) (by norm_num),
    four_var (by norm_num) (by norm_num), four_var (by norm_num) (by norm_num),
    four_cov (by norm_num) (by norm_num) (by norm_num)]
  have hlo := grid_lower (a := w 0) (b := w 1) he
  norm_num
  linarith only [hlo]

end

end NestedRollouts.Statistics.Estimation.Examples

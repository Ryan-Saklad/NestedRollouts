module

public import NestedRollouts.Statistics.Estimation.NestedInactiveMoments
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! # A profitable direction near an active rollout rate

The first variation in a newly assigned weight has a downward corner at an
active rate. After rescaling by the Bernoulli standard deviation we bound
it above by two smooth functions with different derivatives at contact.
The argument rules out a local minimum without differentiating the
absolute value or the minimum in the correlation kernel.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout.Inactive

open Finset Filter Topology

noncomputable section

variable {k : ℕ} {q : ℝ} {p w : Fin k → ℝ} {a : Fin k}

def orient (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

@[simp] theorem orient_mul (x : ℝ) : orient x * orient x = 1 := by
  unfold orient
  split <;> norm_num

@[simp] theorem abs_orient (x : ℝ) : |orient x| = 1 := by
  unfold orient
  split <;> norm_num

theorem orient_abs (x : ℝ) : orient x * |x| = x := by
  unfold orient
  split
  · rename_i h
    rw [abs_of_nonneg h, one_mul]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h), neg_one_mul, neg_neg]

def pot (p w : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i, |w i| * corr x (p i)

def dual (p w : Fin k → ℝ) (a : Fin k) (x : ℝ) : ℝ :=
  ∑ i, orient (w a) * orient (w i) * coeff p w x i * pot p w (p i)

theorem dual_at (hp : Schedule q p) (ha : w a ≠ 0) :
    dual p w a (p a) = pot p w (p a) := by
  simp [dual, coeff_at hp ha, mul_ite, ite_mul]

theorem dual_diff (p w : Fin k → ℝ) (a : Fin k) (z : ℝ) :
    DifferentiableAt ℝ (dual p w a) z := by
  exact DifferentiableAt.fun_sum fun i _ => ((coeff_diff p w i z).const_mul _).mul_const _

private def sd (x : ℝ) := Real.sqrt (x * (1 - x))

private theorem sd_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    0 < sd x := Real.sqrt_pos.2 (mul_pos hx (sub_pos.mpr hx'))

private theorem weighted_pot (p w : Fin k → ℝ) (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    sd x * pot p w x = ∑ i, |w i| / sd (p i) * bridge x (p i) := by
  rw [pot, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change sd x * (|w i| * (bridge x (p i) / (sd x * sd (p i)))) = _
  have h := (sd_pos hx hx').ne'
  by_cases hi : sd (p i) = 0
  · simp [hi]
  field_simp

private def line (z y x : ℝ) : ℝ := (if z ≤ y then x else y) - x * y

private def cover (p w : Fin k → ℝ) (a : Fin k) (x : ℝ) : ℝ :=
  ∑ i, |w i| / sd (p i) * line (p a) (p i) x

private theorem cover_diff (p w : Fin k → ℝ) (a : Fin k) (z : ℝ) :
    DifferentiableAt ℝ (cover p w a) z := by
  unfold cover
  apply DifferentiableAt.fun_sum
  intro i _
  unfold line
  by_cases h : p a ≤ p i
  · simp only [ite_eq_left h]
    fun_prop
  · simp only [ite_eq_right h]
    fun_prop

private theorem cover_at (hp : Schedule q p) (hq : q < 1) (w : Fin k → ℝ) (a : Fin k) :
    cover p w a (p a) = sd (p a) * pot p w (p a) := by
  rw [weighted_pot _ _ _ (hp.2.1 a).1 ((hp.2.1 a).2.trans_lt hq)]
  simp [cover, line, bridge, min_def]

private theorem cover_bounds (p w : Fin k → ℝ) (a : Fin k) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1) :
    sd x * pot p w x ≤ cover p w a x ∧
    sd x * pot p w x + |w a| / sd (p a) * (x - p a) ≤ cover p w a x := by
  have hcoef (i : Fin k) : 0 ≤ |w i| / sd (p i) :=
    div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hweak (i : Fin k) : |w i| / sd (p i) * bridge x (p i) ≤
      |w i| / sd (p i) * line (p a) (p i) x := by
    apply mul_le_mul_of_nonneg_left _ (hcoef i)
    unfold line bridge
    apply sub_le_sub_right
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  rw [weighted_pot p w x hx hx']
  refine ⟨sum_le_sum (fun i _ => hweak i), ?_⟩
  have H : (∑ i, (|w i| / sd (p i) * bridge x (p i) +
      (if i = a then |w i| / sd (p i) * (x - p a) else 0))) ≤ cover p w a x := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i = a
    · subst i
      rw [ite_eq_left rfl, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hcoef a)
      rw [line, ite_eq_left le_rfl, bridge]
      linarith [min_le_right x (p a)]
    · rw [ite_eq_right hi, add_zero]
      exact hweak i
  simpa only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] using H

private theorem distinct_slopes {z c : ℝ} {f : ℝ → ℝ}
    (hc : 0 < c) (hd : DifferentiableAt ℝ f z) (hz : f z = 0)
    (h : ∀ᶠ x in 𝓝 z, 0 ≤ f x ∧ c * (x - z) ≤ f x) : False := by
  have h₀ : IsLocalMin f z := by
    filter_upwards [h] with x hx
    rw [hz]
    exact hx.1
  have h₁ : IsLocalMin (fun x => f x - c * (x - z)) z := by
    filter_upwards [h] with x hx
    simp only [hz, sub_self, mul_zero]
    exact sub_nonneg.mpr hx.2
  have h' := h₁.hasDerivAt_eq_zero
    (hd.hasDerivAt.sub (((hasDerivAt_id' z).sub_const z).const_mul c))
  linarith [h₀.deriv_eq_zero]

/-- Every neighbourhood of an interior active rate contains a fresh
rate with negative first variation in the direction of its sign. -/
theorem corner (hp : Schedule q p) (hq : q < 1) (ha : w a ≠ 0)
    (ha' : p a < q) {S : Set ℝ} (hS : S ∈ 𝓝 (p a)) :
    ∃ x ∈ S, 0 < x ∧ x < q ∧ (∀ i, x ≠ p i) ∧ pot p w x < dual p w a x := by
  by_contra! h
  have hsd := sd_pos (hp.2.1 a).1 (ha'.trans hq)
  have hd : DifferentiableAt ℝ sd (p a) := by
    unfold sd
    apply DifferentiableAt.sqrt (by fun_prop)
    exact (mul_pos (hp.2.1 a).1 (sub_pos.mpr (ha'.trans hq))).ne'
  let f (x : ℝ) := cover p w a x - sd x * dual p w a x
  have hdiff : DifferentiableAt ℝ f (p a) :=
    (cover_diff _ _ _ _).sub (hd.mul (dual_diff _ _ _ _))
  have hzero : f (p a) = 0 := by
    unfold f
    rw [cover_at hp hq, dual_at hp ha, sub_self]
  have hfresh : ∀ᶠ x in 𝓝 (p a), ∀ i, a ≠ i → x ≠ p i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : a = i
    · exact Eventually.of_forall fun _ e => (e hi).elim
    have hi' : (p a) ≠ p i := hp.1.injective.ne hi
    filter_upwards [compl_singleton_mem_nhds_iff.mpr hi'] with x hx using fun _ => hx
  apply distinct_slopes (div_pos (abs_pos.mpr ha) hsd) hdiff hzero
  filter_upwards [hfresh, hS, Ioo_mem_nhds (hp.2.1 a).1 ha'] with x hx hxs hxt
  by_cases he : x = p a
  · simp [he, hzero]
  have hne (i : Fin k) : x ≠ p i := by
    by_cases hi : a = i
    · rwa [← hi]
    · exact hx i hi
  have hlt := hxt.2.trans hq
  have hmul := mul_le_mul_of_nonneg_left (h x hxs hxt.1 hxt.2 hne) (sd_pos hxt.1 hlt).le
  obtain ⟨hu,hv⟩ := cover_bounds p w a hxt.1 hlt
  unfold f
  exact ⟨sub_nonneg.mpr (hmul.trans hu), by linarith⟩

end

end NestedRollouts.Statistics.Estimation.NestedRollout.Inactive

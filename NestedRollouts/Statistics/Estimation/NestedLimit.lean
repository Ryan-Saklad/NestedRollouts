module

public import NestedRollouts.Statistics.Estimation.NestedLimitCollision
public import NestedRollouts.Statistics.Estimation.NestedLimitSupport
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform

@[expose] public section

/-! # Compactness of nested designs under a bridge energy bound

The fixed Lipschitz tests include all positive powers. For each multiplier `b`
and limit node `t`, they also include `x ↦ b x * bridge x t`. Positivity of the
bridge kernel bounds the energy from below by twice its pairing with the limit
minus the limit energy. Only the linear pairing has to converge. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset Filter
open scoped Topology NNReal

noncomputable section

variable {k : ℕ} {q : ℝ}

/-- On the compact design interval, products of Lipschitz multipliers remain
admissible. -/
theorem exists_lipschitz_product {f g : ℝ → ℝ} {L M : ℝ≥0}
    (hf : LipschitzOnWith L f (Set.Icc 0 q)) (hg : LipschitzOnWith M g (Set.Icc 0 q)) :
    ∃ C, LipschitzOnWith C (fun x => f x * g x) (Set.Icc 0 q) := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨A.toNNReal * M + B.toNNReal * L, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have h₁ := hf.dist_le_mul _ hx _ hy
  have h₂ := hg.dist_le_mul _ hx _ hy
  simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul] at h₁ h₂ ⊢
  have h₃ : |f x| ≤ (A.toNNReal : ℝ) := (hA x hx).trans (Real.le_coe_toNNReal _)
  have h₄ : |g y| ≤ (B.toNNReal : ℝ) := (hB y hy).trans (Real.le_coe_toNNReal _)
  calc
    _ = |f x * (g x - g y) + g y * (f x - f y)| := by ring_nf
    _ ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
      simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) (g y * (f x - f y))
    _ ≤ (A.toNNReal : ℝ) * (M * |x - y|) + (B.toNNReal : ℝ) * (L * |x - y|) :=
      add_le_add (mul_le_mul h₃ h₂ (abs_nonneg _) A.toNNReal.coe_nonneg)
        (mul_le_mul h₄ h₁ (abs_nonneg _) B.toNNReal.coe_nonneg)
    _ = _ := by ring

/-- Powers are admissible multipliers of every order. -/
theorem exists_lipschitz_pow (q : ℝ) (j : ℕ) :
    ∃ C, LipschitzOnWith C (fun x : ℝ => x ^ j) (Set.Icc 0 q) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨_, h⟩ := ih
    simpa only [pow_succ, id_eq] using
      exists_lipschitz_product h LipschitzWith.id.lipschitzOnWith

/-- A section of the covariance kernel is Lipschitz, also across its kink. -/
theorem exists_lipschitz_bridge (q t : ℝ) :
    ∃ C, LipschitzOnWith C (fun x => bridge x t) (Set.Icc 0 q) := by
  obtain ⟨M, h⟩ := exists_lipschitz_product
    (LipschitzWith.id.lipschitzOnWith (s := Set.Icc 0 q))
    (LipschitzWith.const t).lipschitzOnWith
  exact ⟨1 + M, (LipschitzWith.id.min_const t).lipschitzOnWith.sub h⟩

lemma Schedule.mem_unit {p : Fin k → ℝ} (hp : Schedule q p) (hq : q ≤ 1) (i : Fin k) :
    p i ∈ Set.Icc 0 1 :=
  ⟨(hp.2.1 i).1.le, (hp.2.1 i).2.trans hq⟩

/-- A supporting linear inequality passes a weighted bridge bound to a limit
known only through fixed Lipschitz tests. -/
theorem bridge_energy_closed {p w : ℕ → Fin k → ℝ} {t u : Fin k → ℝ}
    (hq : q ≤ 1) (hp : ∀ n, Schedule q (p n)) (ht : Schedule q t)
    (hlim : ∀ (f : ℝ → ℝ) (L : ℝ≥0), LipschitzOnWith L f (Set.Icc 0 q) → f 0 = 0 →
      Tendsto (fun n => ∑ i, w n i * f (p n i)) atTop (𝓝 (∑ i, u i * f (t i))))
    {b : ℝ → ℝ} {L : ℝ≥0} (hb : LipschitzOnWith L b (Set.Icc 0 q)) {C : ℝ}
    (hC : ∀ᶠ n in atTop, energy bridge (p n) (fun i => w n i * b (p n i)) ≤ C) :
    energy bridge t (fun i => u i * b (t i)) ≤ C := by
  let x (n : ℕ) (i : Fin k) := w n i * b (p n i)
  let y (i : Fin k) := u i * b (t i)
  let E := energy bridge t y
  let pairing (n : ℕ) := ∑ j, y j * ∑ i, x n i * bridge (p n i) (t j)
  have test (j : Fin k) :
      Tendsto (fun n => ∑ i, x n i * bridge (p n i) (t j)) atTop
        (𝓝 (∑ i, y i * bridge (t i) (t j))) := by
    obtain ⟨_, hj⟩ := exists_lipschitz_bridge q (t j)
    obtain ⟨D, hD⟩ := exists_lipschitz_product hb hj
    have h0 : b 0 * bridge 0 (t j) = 0 := by
      simp [bridge, min_eq_left (ht.2.1 j).1.le]
    simpa only [x, y, mul_assoc] using hlim _ D hD h0
  have pairing_limit : Tendsto pairing atTop (𝓝 E) := by
    have he : E = ∑ j, y j * ∑ i, y i * bridge (t i) (t j) := by
      unfold E energy
      rw [sum_comm]
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [he]
    exact tendsto_finsetSum _ fun j _ => (test j).const_mul (y j)
  have le : 2 * E - E ≤ C := by
    refine le_of_tendsto ((pairing_limit.const_mul 2).sub_const E) ?_
    filter_upwards [hC] with n hn
    exact (bridge_energy_support ((hp n).mem_unit hq) (ht.mem_unit hq) (x n) y).trans hn
  change E ≤ C
  linarith

/-- Exact moments and all eventual weighted bridge bounds survive in one strict
schedule despite possible collisions and diverging individual weights. -/
theorem scheduleCompactness : ScheduleCompactness := by
  intro d k q B hq hq' p w hp hw hB
  obtain ⟨t, u, φ, hφ, ht, hlim⟩ := exists_schedule_limit hq hq' p w hp hB
  refine ⟨t, u, ht, ?_, ?_⟩
  · intro j hj hd
    obtain ⟨L, hL⟩ := exists_lipschitz_pow q j
    have hl := hlim _ L hL (zero_pow (by omega : j ≠ 0))
    exact tendsto_nhds_unique hl
      (tendsto_const_nhds.congr' (.of_forall fun n => (hw (φ n) j hj hd).symm))
  · intro b L hb C hC
    exact bridge_energy_closed (p := p ∘ φ) (w := w ∘ φ) (u := u) hq'.le
      (fun n => hp (φ n)) ht hlim hb (hφ.tendsto_atTop.eventually hC)

end

end NestedRollouts.Statistics.Estimation.NestedRollout

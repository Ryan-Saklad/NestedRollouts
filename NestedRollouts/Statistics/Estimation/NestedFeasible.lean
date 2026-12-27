module

public import NestedRollouts.Statistics.Estimation.NestedInactiveInterpolation

@[expose] public section

/-! # Feasible shifted grids and exact coefficients

Classical Lagrange interpolation on the positive knots alone reproduces all
required powers after dividing out a factor of the argument. See Cortez-Rodriguez,
Eichhorn and Yu (2022), Theorem 2, and CausalSmith CSWP-2026-004v2, §2. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {d k : ℕ} {q : ℝ} {p : Fin k → ℝ}

theorem exists_exact (hd : d ≤ k) (hp : Schedule q p) :
    ∃ w, ExactWeights d p w := by
  refine ⟨fun i => (Lagrange.basis univ p i).eval 1 / p i, ?_⟩
  intro j hj hj'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hn : n < (univ : Finset (Fin k)).card := by simpa using (show n < k by omega)
  have h := lagrange_moment hp.1.injective hn 1
  rw [one_pow] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  rw [pow_succ]
  have he := (hp.2.1 i).1.ne'
  field_simp

theorem lobatto_valid (hk : 1 ≤ k) (hq : 0 < q) : Schedule q (lobatto k q) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let angle (i : Fin k) := Real.pi * ((i.val : ℝ) + 1) / k
  have hpos (i : Fin k) : 0 < angle i := by unfold angle; positivity
  have hle (i : Fin k) : angle i ≤ Real.pi := by
    unfold angle
    rw [div_le_iff₀ hk']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) Real.pi_pos.le
  have hs : StrictMono angle := by
    intro i j hij
    unfold angle
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (add_lt_add_left ?_ _) Real.pi_pos) hk'
    exact_mod_cast (show i.val < j.val from hij)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (hpos i).le (hle j) (hs hij)
    change q * (1 - Real.cos (angle i)) / 2 < q * (1 - Real.cos (angle j)) / 2
    nlinarith
  · intro i
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hle i) (hpos i)
    rw [Real.cos_zero] at h
    change 0 < q * (1 - Real.cos (angle i)) / 2 ∧ q * (1 - Real.cos (angle i)) / 2 ≤ q
    constructor
    · nlinarith
    · nlinarith [Real.neg_one_le_cos (angle i)]
  · let j : Fin k := ⟨k-1, by omega⟩
    have h : (j.val : ℝ) + 1 = k := by exact_mod_cast (show j.val + 1 = k by dsimp [j]; omega)
    refine ⟨j, ?_⟩
    rw [lobatto, h, mul_div_cancel_right₀ _ hk'.ne', Real.cos_pi]
    ring

end

end NestedRollouts.Statistics.Estimation.NestedRollout

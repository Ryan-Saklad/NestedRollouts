module

public import NestedRollouts.Statistics.Estimation.NestedInactiveInterpolation
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

@[expose] public section

/-! # Reassigning an unused nested rollout round

Exactness on products of linear factors shows that the active nodes are
numerous enough for interpolation through the prescribed degree. The
interpolation includes the baseline by multiplying each basis function by
the argument divided by its node.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset

noncomputable section

namespace Inactive

variable {d k : ℕ} {q : ℝ} {p w : Fin k → ℝ}

def nodes (w : Fin k → ℝ) : Finset (Fin k) := univ.filter fun i => w i ≠ 0

@[simp] theorem mem_nodes {i : Fin k} : i ∈ nodes w ↔ w i ≠ 0 := by simp [nodes]

theorem product_moment (hw : ExactWeights d p w) (S : Finset (Fin k)) {n : ℕ}
    (hn : 1 ≤ n) (hsize : n + S.card ≤ d) :
    ∑ i, w i * (p i)^n * ∏ j ∈ S, (p i - p j) = ∏ j ∈ S, (1 - p j) := by
  induction S using Finset.induction_on generalizing n with
  | empty => simpa using hw n hn (by simpa using hsize)
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hsize
    simp only [prod_insert hi]
    have h₀ := ih hn (by omega)
    have h₁ := ih (n := n+1) (by omega) (by omega)
    calc
      _ = (∑ j, w j * (p j)^(n+1) * ∏ l ∈ S, (p j - p l)) -
          p i * ∑ j, w j * (p j)^n * ∏ l ∈ S, (p j - p l) := by
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j hj
        rw [pow_succ]
        ring
      _ = _ := by rw [h₁, h₀]; ring

theorem card_nodes (hp : Schedule q p) (hq : q < 1) (hw : ExactWeights d p w) :
    d ≤ (nodes w).card := by
  by_contra! h
  have hm := product_moment hw (nodes w) (n := 1) le_rfl (by omega)
  have hpos : 0 < ∏ j ∈ nodes w, (1 - p j) :=
    prod_pos fun i _ => sub_pos.mpr ((hp.2.1 i).2.trans_lt hq)
  rw [← hm] at hpos
  refine (ne_of_gt hpos) (sum_eq_zero fun i _ => ?_)
  by_cases hi : w i = 0
  · simp [hi]
  · rw [prod_eq_zero (mem_nodes.mpr hi) (sub_self _), mul_zero]

/-- The degree-d cardinal correction on each nonzero atom, with a zero at the baseline. -/
def coeff (p w : Fin k → ℝ) (x : ℝ) (i : Fin k) : ℝ :=
  if i ∈ nodes w then x / p i * (Lagrange.basis (nodes w) p i).eval x else 0

theorem coeff_inactive (p : Fin k → ℝ) (x : ℝ) {i : Fin k} (hi : w i = 0) :
    coeff p w x i = 0 := by simp [coeff, hi]

theorem coeff_at (hp : Schedule q p) {a : Fin k} (ha : w a ≠ 0) (i : Fin k) :
    coeff p w (p a) i = if i = a then 1 else 0 := by
  unfold coeff
  by_cases h : i = a
  · subst i
    rw [ite_eq_left (mem_nodes.mpr ha), Lagrange.eval_basis_self hp.1.injective.injOn
      (mem_nodes.mpr ha), div_self (hp.2.1 a).1.ne', ite_eq_left rfl, mul_one]
  · simp [h, Lagrange.eval_basis_of_ne h (mem_nodes.mpr ha)]

theorem coeff_diff (p w : Fin k → ℝ) (i : Fin k) (a : ℝ) :
    DifferentiableAt ℝ (fun x => coeff p w x i) a := by
  unfold coeff
  by_cases hi : i ∈ nodes w
  · simp only [ite_eq_left hi]
    exact (differentiableAt_id.div_const _).mul ((Lagrange.basis (nodes w) p i).differentiableAt)
  · simp [hi]

theorem coeff_moment (hp : Schedule q p) (hq : q < 1) (hw : ExactWeights d p w)
    {j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ d) (x : ℝ) :
    ∑ i, coeff p w x i * (p i)^j = x^j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := lagrange_moment (S := nodes w) hp.1.injective (n := n)
    (by have := card_nodes hp hq hw; omega) x
  calc
    _ = ∑ i ∈ nodes w, coeff p w x i * (p i)^(n+1) := by
      symm
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      simp [coeff, hi]
    _ = x * ∑ i ∈ nodes w, (Lagrange.basis (nodes w) p i).eval x * (p i)^n := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [coeff, ite_eq_left hi, pow_succ]
      have hn := (hp.2.1 i).1.ne'
      field_simp
    _ = x^(n+1) := by rw [h, pow_succ, mul_comm]

end Inactive

end

end NestedRollouts.Statistics.Estimation.NestedRollout

module

public import NestedRollouts.Statistics.Estimation.NestedChebStatement
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

/-! # Alternation on a reflected Chebyshev grid

We compare `x Q(1 - x²)` to a multiple of `U (k - 1)` at the zeros of `T k`.
The trigonometric formulas are NIST DLMF 18.5.1–2, used via Mathlib. For related
discrete derivative comparisons see Duffin and Schaeffer (1941) and
G. Nikolov, *Duffin–Schaeffer inequality revisited* (2025), Theorem 1.2
and the interpolation argument (2.11)–(2.12) following A. Shadrin.
The first proof of Theorem 1 of *An exact extremal polynomial for the
multigrid V-cycle bound of Lottes* (Hexagon 2612.06031v2, see also
`Lean/Alternation.lean` at huebner21/lottes-optimal-polynomial, e603f539)
combines a fourth-kind polynomial, a square-root linear weight and endpoint
tangency. Here we obtain the sign rule by repeated root division, use
reflection for both parities and get strictness from the change of weight.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Polynomial Real

noncomputable section

/-- Dividing by a linear factor at or beyond the largest knot preserves the
alternating pattern on the tail. -/
private theorem tail_sign {n : ℕ} {v : ℕ → ℝ} {r : ℝ} {P : ℝ[X]}
    (hv : ∀ i j, i < j → j < n + 1 → v j < v i) (hr : v 0 ≤ r)
    (hs : ∀ i < n + 1, 0 ≤ (-1 : ℝ)^i * ((X - C r) * P).eval (v i)) :
    ∀ i < n, 0 ≤ (-1 : ℝ)^i * P.eval (v (i+1)) := by
  intro i hi
  have gap := sub_pos.mpr ((hv 0 (i+1) (by omega) (by omega)).trans_le hr)
  apply nonneg_of_mul_nonneg_right _ gap
  have h := hs (i+1) (by omega)
  rw [pow_succ, eval_mul, eval_sub, eval_X, eval_C] at h
  linear_combination h

/-- Weak alternation at `n` descending knots forces a nonnegative value to the
right. A negative value would give a root above the tail. Divide by its
linear factor and repeat, allowing the root to be the first knot. -/
private theorem extrapolate_nonneg {n : ℕ} {v : ℕ → ℝ} {z : ℝ} {P : ℝ[X]}
    (hd : P.natDegree < n) (hz : ∀ i < n, v i < z)
    (hv : ∀ i j, i < j → j < n → v j < v i)
    (hs : ∀ i < n, 0 ≤ (-1 : ℝ)^i * P.eval (v i)) :
    0 ≤ P.eval z := by
  induction n generalizing v P with
  | zero => omega
  | succ n ih =>
    by_contra! hp
    have h0 : 0 ≤ P.eval (v 0) := by simpa using hs 0 (by omega)
    obtain ⟨r, hr, hroot⟩ :=
      intermediate_value_Icc' (hz 0 (by omega)).le P.continuousOn ⟨hp.le, h0⟩
    obtain ⟨E, rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot r from hroot)
    have hE : E ≠ 0 := by
      intro he
      simp [he] at hp
    rw [natDegree_mul (X_sub_C_ne_zero _) hE, natDegree_X_sub_C] at hd
    have htail := ih (v := fun i => v (i+1)) (P := E) (by omega)
      (fun i hi => hz (i+1) (by omega))
      (fun i j hij hj => hv (i+1) (j+1) (by omega) (by omega))
      (tail_sign hv hr.1 hs)
    rw [eval_mul, eval_sub, eval_X, eval_C] at hp
    exact hp.not_ge (mul_nonneg (sub_nonneg.mpr hr.2) htail)

/-- At a zero on the rightmost knot, weak alternation makes the derivative
nonnegative. This is the sign of the endpoint Lagrange derivative formula. -/
private theorem alternating_derivative_nonneg {n : ℕ} {v : ℕ → ℝ} {P : ℝ[X]}
    (hd : P.natDegree < n + 1) (h0 : P.eval (v 0) = 0)
    (hv : ∀ i j, i < j → j < n + 1 → v j < v i)
    (hs : ∀ i < n + 1, 0 ≤ (-1 : ℝ)^i * P.eval (v i)) :
    0 ≤ P.derivative.eval (v 0) := by
  obtain ⟨E, rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot (v 0) from h0)
  by_cases hE : E = 0
  · simp [hE]
  rw [natDegree_mul (X_sub_C_ne_zero _) hE, natDegree_X_sub_C] at hd
  simp only [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  exact extrapolate_nonneg (v := fun i => v (i+1)) (n := n) (by omega)
    (fun i hi => hv 0 (i+1) (by omega) (by omega))
    (fun i j hij hj => hv (i+1) (j+1) (by omega) (by omega))
    (tail_sign hv le_rfl hs)

private def angle (k i : ℕ) : ℝ := ((2 * (i : ℝ) + 1) * π) / (2 * (k : ℝ))

/-- Odd-numbered lobatto indices are even in the baseline-free indexing. -/
theorem oddNode_eq_lobatto (k i : ℕ) (hi : 2*i < k) :
    oddNode k i = lobatto k 1 ⟨2*i, hi⟩ := by
  unfold lobatto
  change sin (angle k i) ^ 2 = 1 * (1 - cos (π * (((2*i : ℕ) : ℝ) + 1) / k)) / 2
  rw [show π * (((2*i : ℕ) : ℝ) + 1) / k = 2 * angle k i by
    unfold angle
    push_cast
    ring, cos_two_mul', cos_sq']
  ring

variable {i j k : ℕ}

private theorem angle_pos (hi : i < k) : 0 < angle k i := by
  have hk : 0 < k := by omega
  unfold angle
  positivity

private theorem angle_lt_pi (hi : i < k) : angle k i < π := by
  have hk : 0 < k := by omega
  have h : 2 * (i : ℝ) + 1 < 2 * (k : ℝ) := by
    exact_mod_cast (show 2*i + 1 < 2*k by omega)
  apply (div_lt_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr
  rw [mul_comm π]
  exact mul_lt_mul_of_pos_right h pi_pos

private theorem angle_lt_half (hi : i < k / 2) : angle k i < π / 2 := by
  have hk : 0 < k := by omega
  have h : 2 * (i : ℝ) + 1 < (k : ℝ) := by
    exact_mod_cast (show 2*i + 1 < k by omega)
  apply (div_lt_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr
  rw [show π / 2 * (2 * (k : ℝ)) = k * π by ring]
  exact mul_lt_mul_of_pos_right h pi_pos

private theorem angle_lt (hij : i < j) (hj : j < k) : angle k i < angle k j := by
  have hk : 0 < k := by omega
  unfold angle
  gcongr

private theorem cos_angle_lt (hij : i < j) (hj : j < k) :
    cos (angle k j) < cos (angle k i) :=
  strictAntiOn_cos ⟨(angle_pos (hij.trans hj)).le, (angle_lt_pi (hij.trans hj)).le⟩
    ⟨(angle_pos hj).le, (angle_lt_pi hj).le⟩ (angle_lt hij hj)

private theorem cos_angle_pos (hi : i < k / 2) : 0 < cos (angle k i) :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans
    (angle_pos (show i < k by omega)), angle_lt_half hi⟩

private theorem sin_angle_pos (hi : i < k) : 0 < sin (angle k i) :=
  sin_pos_of_pos_of_lt_pi (angle_pos hi) (angle_lt_pi hi)

/-- Positivity holds even on the reflected half of the trigonometric grid. -/
theorem oddNode_pos (hi : i < k) : 0 < oddNode k i :=
  sq_pos_of_pos (sin_angle_pos hi)

private theorem oddNode_eq (k i : ℕ) : oddNode k i = 1 - cos (angle k i) ^ 2 :=
  sin_sq (angle k i)

/-- The first `⌊k/2⌋` odd nodes fall strictly below the cap. -/
theorem oddNode_lt_one (hi : i < k / 2) : oddNode k i < 1 := by
  rw [oddNode_eq]
  exact sub_lt_self _ (sq_pos_of_pos (cos_angle_pos hi))

/-- Odd nodes before the midpoint are strictly increasing. -/
theorem oddNode_lt (hij : i < j) (hj : j < k / 2) : oddNode k i < oddNode k j := by
  rw [oddNode_eq, oddNode_eq]
  have h := cos_angle_lt hij (show j < k by omega)
  have hp := cos_angle_pos hj
  gcongr

private theorem angle_reflect (hi : i < k) : angle k (k - 1 - i) = π - angle k i := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  unfold angle
  push_cast [show i ≤ k - 1 by omega, show 1 ≤ k by omega]
  field_simp
  ring

private theorem oddNode_reflect (hi : i < k) : oddNode k (k - 1 - i) = oddNode k i := by
  change sin (angle k (k - 1 - i)) ^ 2 = sin (angle k i) ^ 2
  rw [angle_reflect hi, sin_pi_sub]

private theorem oddNode_middle (hi : i < k) (hm : k - 1 - i = i) : oddNode k i = 1 := by
  have h := angle_reflect hi
  rw [hm] at h
  change sin (angle k i) ^ 2 = 1
  rw [show angle k i = π / 2 by linarith, sin_pi_div_two, one_pow]

/-- The upper comparison polynomial, evaluated on the `k` roots of `T k`. -/
private def upper (k : ℕ) : ℝ[X] := Chebyshev.U ℝ (↑(k-1 : ℕ))

private theorem angle_mul (hk : 0 < k) (i : ℕ) :
    (k : ℝ) * angle k i = π / 2 + i * π := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold angle
  field_simp
  ring

private theorem upper_value (hk : 0 < k) (i : ℕ) :
    (upper k).eval (cos (angle k i)) * sin (angle k i) = (-1 : ℝ)^i := by
  have he : (((k-1 : ℕ) : ℤ) : ℝ) + 1 = k := by
    push_cast [show 1 ≤ k by omega]
    ring
  rw [upper, Chebyshev.U_real_cos, he, angle_mul hk, sin_add_nat_mul_pi,
    sin_pi_div_two, mul_one]

/-- The weighted comparison polynomial is stationary at the first knot.
This is the polynomial identity `k T_k = X U_{k-1} - (1-X²) U'_{k-1}`. -/
private theorem upper_derivative (hk : 0 < k) :
    oddNode k 0 * (upper k).derivative.eval (cos (angle k 0)) =
      cos (angle k 0) * (upper k).eval (cos (angle k 0)) := by
  have he : ((k-1 : ℕ) : ℤ) + 1 = k := by omega
  have ht : (Chebyshev.T ℝ (↑(k-1 : ℕ) + 1)).eval (cos (angle k 0)) = 0 := by
    rw [he, Chebyshev.T_real_cos, Int.cast_natCast, angle_mul hk]
    simp
  have h := congrArg (Polynomial.eval (cos (angle k 0)))
    (Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) (↑(k-1 : ℕ)))
  rw [eval_mul, ht, mul_zero, eval_sub, eval_mul, eval_X, eval_mul, eval_sub,
    eval_one, eval_pow, eval_X] at h
  rw [oddNode_eq, upper]
  exact (sub_eq_zero.mp h.symm).symm

/-- A polynomial majorized at the `k` knots in the sine weight, with contact
at the largest knot, has no larger derivative there than the comparator. -/
private theorem compare_upper (hk : 0 < k) (A : ℝ[X]) (a : ℝ) (ha : 0 ≤ a)
    (hd : A.natDegree < k)
    (he : sin (angle k 0) * A.eval (cos (angle k 0)) = a)
    (hb : ∀ i < k, (sin (angle k i) * A.eval (cos (angle k i)))^2 ≤ a^2) :
    A.derivative.eval (cos (angle k 0)) ≤ a * (upper k).derivative.eval (cos (angle k 0)) := by
  let P := C a * upper k - A
  have hdegree : P.natDegree < k := by
    apply (natDegree_sub_le _ _).trans_lt
    apply max_lt _ hd
    apply (natDegree_C_mul_le _ _).trans_lt
    rw [upper, Chebyshev.natDegree_U_natCast]
    omega
  have hzero : P.eval (cos (angle k 0)) = 0 := by
    apply mul_right_cancel₀ (sin_angle_pos hk).ne'
    unfold P
    rw [eval_sub, eval_mul, eval_C, sub_mul, mul_assoc,
      upper_value hk, pow_zero, mul_one, mul_comm (A.eval _), he, sub_self, zero_mul]
  have hsign (i : ℕ) (hi : i < k) : 0 ≤ (-1 : ℝ)^i * P.eval (cos (angle k i)) := by
    have h₁ : (-1 : ℝ)^i * (sin (angle k i) * A.eval (cos (angle k i))) ≤ a := by
      apply le_of_abs_le
      rw [abs_mul, abs_neg_one_pow, one_mul]
      exact abs_le_of_sq_le_sq (hb i hi) ha
    apply nonneg_of_mul_nonneg_left _ (sin_angle_pos hi)
    unfold P
    rw [eval_sub, eval_mul, eval_C]
    calc
      _ ≤ a - (-1 : ℝ)^i * (sin (angle k i) * A.eval (cos (angle k i))) :=
        sub_nonneg.mpr h₁
      _ = _ := by
        have hs : (-1 : ℝ)^i * (-1 : ℝ)^i = 1 := by simp [← mul_pow]
        linear_combination -a * (-1 : ℝ)^i * upper_value hk i - a * hs
  have hd' : P.natDegree < k - 1 + 1 := by omega
  have h := alternating_derivative_nonneg (v := fun i => cos (angle k i)) hd' hzero
    (fun _ _ hij hj => cos_angle_lt hij (by omega)) (fun i hi => hsign i (by omega))
  simpa only [P, derivative_sub, derivative_C_mul, eval_sub, eval_mul,
    eval_C, sub_nonneg] using h

private def liftQ (Q : ℝ[X]) : ℝ[X] := X * Q.comp (1 - X^2)

private theorem liftQ_eval (Q : ℝ[X]) (k i : ℕ) :
    (liftQ Q).eval (cos (angle k i)) = cos (angle k i) * Q.eval (oddNode k i) := by
  rw [liftQ, eval_mul, eval_X, eval_comp, eval_sub, eval_one, eval_pow, eval_X, oddNode_eq]

private theorem liftQ_degree {Q : ℝ[X]} (hd : Q.natDegree < k / 2) :
    (liftQ Q).natDegree < k := by
  have h : (1 - X^2 : ℝ[X]).natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    simp
  apply natDegree_mul_le.trans_lt
  rw [natDegree_X, natDegree_comp]
  have := Nat.mul_le_mul_left Q.natDegree h
  omega

private def unitSq (Q : ℝ[X]) (y : ℝ) : ℝ := y * (1 - y) * (Q.eval y)^2

private theorem liftQ_sq (Q : ℝ[X]) (k i : ℕ) :
    (sin (angle k i) * (liftQ Q).eval (cos (angle k i)))^2 =
      unitSq Q (oddNode k i) := by
  rw [liftQ_eval, mul_pow, mul_pow, cos_sq']
  change oddNode k i * ((1 - oddNode k i) * (Q.eval (oddNode k i))^2) = _
  rw [unitSq, mul_assoc]

private def slope (Q : ℝ[X]) (y : ℝ) : ℝ :=
  2 * y * (1 - y) * Q.derivative.eval y + (1 - 2 * y) * Q.eval y

private theorem liftQ_slope (Q : ℝ[X]) (k : ℕ) :
    slope Q (oddNode k 0) =
      cos (angle k 0) * (liftQ Q).eval (cos (angle k 0)) -
      oddNode k 0 * (liftQ Q).derivative.eval (cos (angle k 0)) := by
  rw [slope, liftQ, derivative_mul, derivative_X, derivative_comp, derivative_sub,
    derivative_one, derivative_X_pow, oddNode_eq]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_zero,
    eval_C, eval_comp]
  norm_num
  ring

/-- Reflect through the midpoint. An unpaired middle node contributes zero. -/
private theorem unitSq_reflected {Q : ℝ[X]}
    (hb : ∀ i < k / 2, unitSq Q (oddNode k i) ≤ unitSq Q (oddNode k 0))
    (hk : 2 ≤ k) (i : ℕ) (hi : i < k) :
    unitSq Q (oddNode k i) ≤ unitSq Q (oddNode k 0) := by
  by_cases h : i < k / 2
  · exact hb i h
  by_cases hr : k - 1 - i < k / 2
  · simpa only [oddNode_reflect hi] using hb _ hr
  rw [oddNode_middle hi (by omega), unitSq, sub_self, mul_zero, zero_mul, unitSq]
  exact mul_nonneg (mul_nonneg (oddNode_pos (by omega : 0 < k)).le
    (sub_nonneg.mpr (oddNode_lt_one (by omega : 0 < k / 2)).le)) (sq_nonneg _)

private theorem full_grid_slope {Q : ℝ[X]} (hk : 2 ≤ k) (hd : Q.natDegree < k / 2)
    (hp : 0 < Q.eval (oddNode k 0))
    (hb : ∀ i < k / 2, unitSq Q (oddNode k i) ≤ unitSq Q (oddNode k 0)) :
    0 ≤ slope Q (oddNode k 0) := by
  have hk' : 0 < k := by omega
  let a := sin (angle k 0) * (liftQ Q).eval (cos (angle k 0))
  have ha : 0 ≤ a := by
    unfold a
    rw [liftQ_eval]
    exact (mul_pos (sin_angle_pos hk') (mul_pos (cos_angle_pos (by omega)) hp)).le
  have h := compare_upper hk' (liftQ Q) a ha (liftQ_degree hd) rfl (by
    intro i hi
    unfold a
    rw [liftQ_sq, liftQ_sq]
    exact unitSq_reflected hb hk i hi)
  rw [liftQ_slope, sub_nonneg]
  apply (mul_le_mul_of_nonneg_left h (oddNode_pos hk').le).trans_eq
  calc
    _ = a * (oddNode k 0 * (upper k).derivative.eval (cos (angle k 0))) := by ring
    _ = _ := by
      rw [upper_derivative hk']
      unfold a
      have h0 := upper_value hk' 0
      rw [pow_zero] at h0
      linear_combination cos (angle k 0) * (liftQ Q).eval (cos (angle k 0)) * h0

private theorem oddNode_first_le (hi : i < k / 2) : oddNode k 0 ≤ oddNode k i := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact le_rfl
  · exact (oddNode_lt h hi).le

private theorem unitSq_factor (Q : ℝ[X]) (t y : ℝ) :
    unitSq ((C t - X) * Q) y = (t-y)^2 * unitSq Q y := by
  simp only [unitSq, eval_mul, eval_sub, eval_C, eval_X]
  ring

private theorem slope_factor (Q : ℝ[X]) (t y : ℝ) :
    slope ((C t - X) * Q) y =
      (t-y) * slope Q y - 2 * y * (1-y) * Q.eval y := by
  simp only [slope, derivative_mul, derivative_sub, derivative_C, derivative_X,
    eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero, eval_one]
  ring

/-- Insert a zero at each omitted knot. The factor `t - X` shrinks earlier
relative magnitudes and subtracts a positive term from the slope. -/
private theorem partial_grid_slope {d : ℕ} {Q : ℝ[X]}
    (hk : 2 ≤ k) (hdk : d ≤ k / 2) (hd : Q.natDegree < d)
    (hp : 0 < Q.eval (oddNode k 0))
    (hb : ∀ i < d, unitSq Q (oddNode k i) ≤ unitSq Q (oddNode k 0)) :
    0 ≤ slope Q (oddNode k 0) := by
  induction hdk using Nat.decreasingInduction generalizing Q with
  | self => exact full_grid_slope hk hd hp hb
  | of_succ d hdk ih =>
    have ht := oddNode_lt (show 0 < d by omega) hdk
    let R := (C (oddNode k d) - X) * Q
    have hdeg : R.natDegree < d+1 := by
      apply natDegree_mul_le.trans_lt
      rw [natDegree_sub, natDegree_X_sub_C]
      omega
    have hpos : 0 < R.eval (oddNode k 0) := by
      unfold R
      rw [eval_mul, eval_sub, eval_C, eval_X]
      exact mul_pos (sub_pos.mpr ht) hp
    have hy := oddNode_pos (show 0 < k by omega)
    have hu := oddNode_lt_one (show 0 < k / 2 by omega)
    have hnonneg : 0 ≤ unitSq Q (oddNode k 0) :=
      mul_nonneg (mul_nonneg hy.le (sub_nonneg.mpr hu.le)) (sq_nonneg _)
    have hbound (i : ℕ) (hi : i < d + 1) : unitSq R (oddNode k i) ≤ unitSq R (oddNode k 0) := by
      unfold R
      rw [unitSq_factor, unitSq_factor]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
      · rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul]
        exact mul_nonneg (sq_nonneg _) hnonneg
      · apply mul_le_mul (sq_le_sq₀ (sub_nonneg.mpr (oddNode_lt h hdk).le)
          (sub_nonneg.mpr ht.le) |>.mpr (sub_le_sub_left (oddNode_first_le (h.trans hdk)) _))
          (hb _ h) _ (sq_nonneg _)
        exact mul_nonneg (mul_nonneg (oddNode_pos (by omega : i < k)).le
          (sub_nonneg.mpr (oddNode_lt_one (h.trans hdk)).le)) (sq_nonneg _)
    have hs := ih hdeg hpos hbound
    unfold R at hs
    rw [slope_factor, sub_nonneg] at hs
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ht)
    exact le_trans (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu.le)) hp.le) hs

private theorem cap_gap {q y : ℝ} (hq : 0 < q) (h1 : q < 1) (hy : y < 1) :
    0 < 1 - q * y :=
  sub_pos.mpr (((mul_lt_mul_of_pos_left hy hq).trans_eq (mul_one q)).trans h1)

/-- Squaring the sampled bounds allows the cap to be moved to one. -/
private theorem unitSq_of_weighted {Q : ℝ[X]} {q x y : ℝ}
    (hq : 0 < q) (h1 : q < 1) (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1)
    (hb : |√(y * (1-q*y)) * Q.eval y| ≤ √(x * (1-q*x)) * Q.eval x) :
    unitSq Q y ≤ unitSq Q x := by
  have hxq := cap_gap hq h1 (hxy.trans_lt hy)
  have hyq := cap_gap hq h1 hy
  have hs := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hb)).mpr hb
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (mul_pos (hx.trans_le hxy) hyq).le,
    Real.sq_sqrt (mul_pos hx hxq).le] at hs
  have hc : (1-y) * (1-q*x) ≤ (1-x) * (1-q*y) := by
    linear_combination mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr hxy)
  apply (mul_le_mul_iff_right₀ hyq).mp
  unfold unitSq
  have hs' := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hy.le)
  have hc' := mul_le_mul_of_nonneg_right hc (mul_nonneg hx.le (sq_nonneg (Q.eval x)))
  linear_combination hs' + hc'

private theorem strict_slope {Q : ℝ[X]} {q y : ℝ}
    (hq : 0 < q) (h1 : q < 1) (hy : 0 < y) (hu : y < 1)
    (hp : 0 < Q.eval y) (hs : 0 ≤ slope Q y) :
    0 < 2 * y * (1-q*y) * Q.derivative.eval y + (1-2*q*y) * Q.eval y := by
  have h := mul_nonneg (cap_gap hq h1 hu).le hs
  have ht := mul_pos (mul_pos hy (sub_pos.mpr h1)) hp
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr hu.le)
  unfold slope at h
  linear_combination h + ht

/-- The positive derivative test for every admissible number of odd nodes. -/
theorem oddNodeDerivative : OddNodeDerivative := by
  intro d k hd hdk q hq h1 Q hdeg hpos hbound
  have hk : 2 ≤ k := by omega
  have hp := pos_of_mul_pos_right hpos (Real.sqrt_nonneg _)
  have hx := oddNode_pos (show 0 < k by omega)
  have hu := oddNode_lt_one (show 0 < k / 2 by omega)
  apply strict_slope hq h1 hx hu hp
  apply partial_grid_slope hk (show d ≤ k / 2 by omega) hdeg hp
  intro i hi
  have hj : i < k / 2 := by omega
  exact unitSq_of_weighted hq h1 hx (oddNode_first_le hj) (oddNode_lt_one hj)
    (hbound ⟨i, hi⟩)

/-- The algebraic derivative test gives the sign of the ordinary derivative
of the weighted polynomial. -/
theorem oddNode_deriv_pos {d k : ℕ} (hd : 1 ≤ d) (hdk : 2 * d ≤ k)
    {q : ℝ} (hq : 0 < q) (h1 : q < 1) (Q : ℝ[X]) (hdeg : Q.natDegree < d)
    (hpos : 0 < √(oddNode k 0 * (1 - q * oddNode k 0)) * Q.eval (oddNode k 0))
    (hbound : ∀ i : Fin d,
      |√(oddNode k i * (1 - q * oddNode k i)) * Q.eval (oddNode k i)| ≤
        √(oddNode k 0 * (1 - q * oddNode k 0)) * Q.eval (oddNode k 0)) :
    0 < deriv (fun t => √(t * (1 - q * t)) * Q.eval t) (oddNode k 0) := by
  let y := oddNode k 0
  have hy : 0 < y := oddNode_pos (show 0 < k by omega)
  have hu : y < 1 := oddNode_lt_one (show 0 < k / 2 by omega)
  have hv := mul_pos hy (cap_gap hq h1 hu)
  have hroot := Real.sqrt_pos.mpr hv
  have hbase : HasDerivAt (fun t => t * (1 - q * t)) (1 - 2*q*y) y := by
    convert (hasDerivAt_id' y).mul (((hasDerivAt_id' y).const_mul q).const_sub 1) using 1
    ring
  have h := ((hbase.sqrt hv.ne').mul (Q.hasDerivAt y)).deriv
  apply lt_of_lt_of_eq _ h.symm
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2 * √(y * (1 - q * y)))
  have hs : 0 < 2*y*(1-q*y)*Q.derivative.eval y + (1-2*q*y)*Q.eval y :=
    oddNodeDerivative hd hdk hq h1 Q hdeg hpos hbound
  apply hs.trans_eq
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  linear_combination -2 * Q.derivative.eval y * Real.sq_sqrt hv.le

end

end NestedRollouts.Statistics.Estimation.NestedRollout

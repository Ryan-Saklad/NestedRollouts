module

public import NestedRollouts.Statistics.Estimation.NestedActiveStatement
public import NestedRollouts.Statistics.Estimation.NestedCheb
public import NestedRollouts.Statistics.Estimation.NestedInactiveInterpolation
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! # Strict improvement on the active odd Lobatto nodes

We move the first positive node to the right. Interpolation at the active odd
nodes repairs every moment equation. In rescaled coordinates the kernel only
decreases, so we differentiate the quadratic form with its kernel frozen.
The weighted derivative test in `NestedCheb` makes this first variation negative.

For the underlying question see CausalSmith CSWP-2026-004v2 §4.1.
For the triangular kernel representation compare Dette, Pepelyshev and
Zhigljavsky, *Optimal designs in regression with correlated errors*, Appendix B
(arXiv:1501.01774). Here the kernel acts on absolute weights. We use ordinary
Lagrange interpolation (NIST DLMF §3.3(i)) through Mathlib.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset Filter Polynomial Real
open scoped Topology

noncomputable section

variable {k d : ℕ} {q : ℝ}

/-- A first variation is twice the pairing with the potential at the initial weights. -/
private theorem energy_variation {K : ℝ → ℝ → ℝ} (p : Fin k → ℝ)
    (hK : ∀ x y, K x y = K y x) {f : ℝ → Fin k → ℝ} {a v : ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (fun t => f t i) a)
    (hv : HasDerivAt (fun t => ∑ i, f t i * (∑ j, f a j * K (p i) (p j))) v a) :
    HasDerivAt (fun t => energy K p (f t)) (2 * v) a := by
  let D := fun i => deriv (fun t => f t i) a
  have hD : ∀ i, HasDerivAt (fun t => f t i) (D i) a := fun i => (hf i).hasDerivAt
  have hlin : HasDerivAt (fun t => ∑ i, f t i * (∑ j, f a j * K (p i) (p j)))
      (∑ i, D i * (∑ j, f a j * K (p i) (p j))) a :=
    HasDerivAt.fun_sum fun i _ => (hD i).mul_const _
  have hquad : HasDerivAt (fun t => energy K p (f t))
      (∑ i, ∑ j, (D i * f a j + f a i * D j) * K (p i) (p j)) a :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((hD i).mul (hD j)).mul_const _
  convert hquad using 1
  rw [hv.unique hlin, two_mul]
  simp only [Finset.mul_sum, add_mul, Finset.sum_add_distrib, ← mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [hK (p i) (p j), mul_comm (D j)]

/-- Normalized abscissa and square root remove the diagonal factors
from the correlation of two threshold indicators. -/
private def rho (q t : ℝ) := √(t * (1 - q * t))

private def kernel (q x y : ℝ) := (max x y)⁻¹ - q

private theorem rho_pos {x : ℝ} (hx : 0 < x) (hxq : q * x < 1) : 0 < rho q x :=
  Real.sqrt_pos.mpr (mul_pos hx (sub_pos.mpr hxq))

private theorem rho_diff {x : ℝ} (hx : 0 < x) (hxq : q * x < 1) :
    DifferentiableAt ℝ (rho q) x :=
  (differentiableAt_id.mul
    ((differentiableAt_const (1 : ℝ)).sub ((differentiableAt_const q).mul differentiableAt_id))).sqrt
    (mul_pos hx (sub_pos.mpr hxq)).ne'

private theorem kernel_swap (q x y : ℝ) : kernel q x y = kernel q y x := by
  simp [kernel, max_comm]

private theorem kernel_anti {x x' y y' : ℝ} (hx : 0 < x) (hxx : x ≤ x') (hyy : y ≤ y') :
    kernel q x' y' ≤ kernel q x y :=
  sub_le_sub_right (inv_anti₀ (lt_max_of_lt_left hx)
    (max_le_max hxx hyy)) _

private theorem corr_scale (hq : 0 < q) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxq : q * x < 1) (hyq : q * y < 1) :
    corr (q*x) (q*y) = x / rho q x * (y / rho q y) * kernel q x y := by
  have hx' := (rho_pos hx hxq).ne'
  have hy' := (rho_pos hy hyq).ne'
  have hxy : 0 < max x y := lt_max_of_lt_left hx
  have hm : min x y * max x y = x*y := min_mul_max x y
  have hs (u : ℝ) : √(q*u * (1 - q*u)) = √q * rho q u := by
    rw [mul_assoc, Real.sqrt_mul hq.le]
    rfl
  unfold corr bridge kernel
  rw [hs, hs, mul_mul_mul_comm (√q), ← sq, Real.sq_sqrt hq.le, ← mul_min_of_nonneg _ _ hq.le]
  field_simp
  linear_combination hm

private def orient (w : Fin k → ℝ) (i : Fin k) := if w i < 0 then (-1 : ℝ) else 1

private theorem orient_mul (w : Fin k → ℝ) (i : Fin k) :
    orient w i * |w i| = w i := by
  unfold orient
  split
  · rw [abs_of_neg (by assumption)]
    ring
  · rw [abs_of_nonneg (le_of_not_gt (by assumption)), one_mul]

private theorem abs_orient (w : Fin k → ℝ) (i : Fin k) : |orient w i| = 1 := by
  unfold orient
  split <;> simp

private theorem orient_sq (w : Fin k → ℝ) (i : Fin k) : orient w i ^ 2 = 1 := by
  rw [← sq_abs, abs_orient, one_pow]

private theorem price_rescaled {z w s A : Fin k → ℝ} (hq : 0 < q)
    (hz : ∀ i, 0 < z i) (hzq : ∀ i, q*z i < 1)
    (hs : ∀ i, |s i| = 1) (hA : ∀ i, 0 ≤ A i)
    (hw : ∀ i, w i * z i = s i * A i * rho q (z i)) :
    price (fun i => q*z i) w = energy (kernel q) z A := by
  have h (i : Fin k) : |w i| * (z i / rho q (z i)) = A i := by
    have he := congrArg abs (hw i)
    rw [abs_mul, abs_mul, abs_mul, hs, one_mul, abs_of_pos (hz i), abs_of_nonneg (hA i),
      abs_of_pos (rho_pos (hz i) (hzq i))] at he
    rw [← mul_div_assoc, he, mul_div_cancel_right₀ _ (rho_pos (hz i) (hzq i)).ne']
  unfold price energy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [corr_scale hq (hz i) (hz j) (hzq i) (hzq j), ← mul_assoc,
    mul_mul_mul_comm, h i, h j]

/-- Extension by zero off the selected nodes. -/
private def cardPoly (S : Finset (Fin k)) (z : Fin k → ℝ) (i : Fin k) : ℝ[X] :=
  if i ∈ S then Lagrange.basis S z i else 0

private theorem cardPoly_eval {S : Finset (Fin k)} {z : Fin k → ℝ}
    (hz : Function.Injective z) {c : Fin k} (hc : c ∈ S) (i : Fin k) :
    (cardPoly S z i).eval (z c) = if i = c then 1 else 0 := by
  by_cases hi : i = c
  · subst i
    simp [cardPoly, hc, Lagrange.eval_basis_self hz.injOn hc]
  · by_cases h : i ∈ S
    · simp [cardPoly, hi, h, Lagrange.eval_basis_of_ne hi hc]
    · simp [cardPoly, hi, h]

private theorem cardPoly_sum {S : Finset (Fin k)} {z : Fin k → ℝ}
    (hz : Function.Injective z) {n : ℕ} (hn : n < S.card) (t : ℝ) :
    ∑ i, (cardPoly S z i).eval t * z i ^ n = t ^ n := by
  rw [← lagrange_moment hz hn t]
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (fun i _ hi => by simp [cardPoly, hi] : ∀ i ∈ univ, i ∉ S →
      (cardPoly S z i).eval t * z i ^ n = 0)]
  exact sum_congr rfl fun i hi => by simp [cardPoly, hi]

private theorem cardPoly_interpolate (S : Finset (Fin k)) (z b : Fin k → ℝ) (t : ℝ) :
    (Lagrange.interpolate S z b).eval t = ∑ i, b i * (cardPoly S z i).eval t := by
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (fun i _ hi => by simp [cardPoly, hi] : ∀ i ∈ univ, i ∉ S →
      b i * (cardPoly S z i).eval t = 0)]
  exact sum_congr rfl fun i hi => by simp [cardPoly, hi]

private def node (z : Fin k → ℝ) (c : Fin k) (t : ℝ) (i : Fin k) :=
  if i = c then t else z i

/-- The mass to subtract in coordinate `i` per unit of mass at the new node. -/
private def transfer (q : ℝ) (S : Finset (Fin k)) (z w : Fin k → ℝ) (c i : Fin k)
    (t : ℝ) : ℝ :=
  rho q t * (orient w c * orient w i / rho q (z i)) * (cardPoly S z i).eval t

/-- Replace the old mass at `c` by the new mass and deduct its interpolant
at all old nodes, so the old node `c` has no remaining mass. -/
private def shift (c : Fin k) (A : Fin k → ℝ) (B : Fin k → ℝ → ℝ) (t : ℝ)
    (i : Fin k) :=
  A i + A c / B c t * ((if i = c then 1 else 0) - B i t)

private theorem transfer_start {S : Finset (Fin k)} {z : Fin k → ℝ} (w : Fin k → ℝ)
    {c : Fin k} (hc : c ∈ S) (hz : Function.Injective z)
    (hr : 0 < rho q (z c)) (i : Fin k) :
    transfer q S z w c i (z c) = if i = c then 1 else 0 := by
  rw [transfer, cardPoly_eval hz hc]
  by_cases hi : i = c
  · subst i
    rw [ite_eq_left rfl, ← sq, orient_sq]
    field_simp
  · rw [ite_eq_right hi, mul_zero]

private theorem shift_start {c : Fin k} {a : ℝ} {B : Fin k → ℝ → ℝ}
    (hB : ∀ i, B i a = if i = c then 1 else 0) (A : Fin k → ℝ) :
    shift c A B a = A := by
  ext i
  simp [shift, hB]

private theorem shift_deriv {c : Fin k} {a : ℝ} {B : Fin k → ℝ → ℝ}
    (hB : B c a = 1) (hD : ∀ i, DifferentiableAt ℝ (B i) a) (A : Fin k → ℝ)
    (i : Fin k) : DifferentiableAt ℝ (fun t => shift c A B t i) a := by
  exact (differentiableAt_const _).add
    (((differentiableAt_const _).div (hD c) (by simp [hB])).mul
      ((differentiableAt_const _).sub (hD i)))

private theorem shift_center {c : Fin k} {A : Fin k → ℝ} {B : Fin k → ℝ → ℝ}
    {t : ℝ} (ht : B c t ≠ 0) : shift c A B t c = A c / B c t := by
  rw [shift, ite_eq_left rfl]
  field_simp
  ring

/-- A normalization identity converts the moved mass back to signed monomials. -/
private theorem transfer_signed {z : Fin k → ℝ} (S : Finset (Fin k)) (w : Fin k → ℝ)
    (c i : Fin k) (hr : 0 < rho q (z i)) (t : ℝ) :
    orient w i * transfer q S z w c i t * rho q (z i) =
      orient w c * rho q t * (cardPoly S z i).eval t := by
  unfold transfer
  field_simp
  linear_combination orient w c * rho q t * (cardPoly S z i).eval t * orient_sq w i

private theorem moments_preserved {z w A : Fin k → ℝ} {c : Fin k} {t : ℝ}
    {S : Finset (Fin k)} (hz : Function.Injective z) (hr : ∀ i, 0 < rho q (z i))
    (ht : transfer q S z w c c t ≠ 0) {n : ℕ} (hn : n < S.card) :
    ∑ i, orient w i * shift c A (transfer q S z w c) t i * rho q (node z c t i) *
      node z c t i ^ n = ∑ i, orient w i * A i * rho q (z i) * z i ^ n := by
  let B := transfer q S z w c
  let m := A c / B c t
  have hm : m * B c t = A c := div_mul_cancel₀ _ ht
  let e (i : Fin k) := (if i = c then t^n else 0) - (cardPoly S z i).eval t * z i^n
  have he : ∑ i, e i = 0 := by
    simp [e, sum_sub_distrib, cardPoly_sum hz hn]
  have hf (i : Fin k) :
      orient w i * shift c A B t i * rho q (node z c t i) * node z c t i ^ n =
      orient w i * A i * rho q (z i) * z i ^ n + m * orient w c * rho q t * e i := by
    have hi : orient w i * B i t * rho q (z i) =
        orient w c * rho q t * (cardPoly S z i).eval t := transfer_signed S w c i (hr i) t
    by_cases hic : i = c
    · subst i
      rw [shift_center (A := A) (B := B) ht]
      change orient w c * m * rho q (node z c t c) * node z c t c ^ n = _
      simp only [e, node, ite_true, ← hm]
      linear_combination -m * z c ^ n * hi
    · rw [shift, ite_eq_right hic]
      change orient w i * (A i + m * (0 - B i t)) * _ * _ = _
      simp only [node, e, ite_eq_right hic]
      linear_combination -m * z i ^ n * hi
  change ∑ i, orient w i * shift c A B t i * rho q (node z c t i) * node z c t i ^ n = _
  simp_rw [hf]
  rw [sum_add_distrib, ← Finset.mul_sum, he, mul_zero, add_zero]

private theorem exact_preserved {z w A : Fin k → ℝ} {c : Fin k} {t : ℝ}
    {S : Finset (Fin k)} (hz : Function.Injective z) (hr : ∀ i, 0 < rho q (z i))
    (ht : transfer q S z w c c t ≠ 0) (hcard : d ≤ S.card)
    (hw : ExactWeights d (fun i => q*z i) w)
    (hA : ∀ i, w i * z i = orient w i * A i * rho q (z i))
    {w' : Fin k → ℝ} (hw' : ∀ i, w' i * node z c t i =
      orient w i * shift c A (transfer q S z w c) t i * rho q (node z c t i)) :
    ExactWeights d (fun i => q*node z c t i) w' := by
  have hsum (z₁ w₁ A₁ : Fin k → ℝ) (h : ∀ i, w₁ i * z₁ i = orient w i * A₁ i * rho q (z₁ i))
      (n : ℕ) : ∑ i, w₁ i * (q * z₁ i) ^ (n+1) =
        q ^ (n+1) * ∑ i, orient w i * A₁ i * rho q (z₁ i) * z₁ i ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← h, mul_pow, pow_succ (z₁ i)]; ring
  rintro (_ | n) hn hd
  · omega
  rw [hsum _ _ _ hw', moments_preserved hz hr ht (show n < S.card by omega),
    ← hsum z w A hA n, hw (n+1) hn hd]

/-- Pair the change in masses with the potential of the original design. -/
private theorem shift_pair (c : Fin k) (A H : Fin k → ℝ) (B : Fin k → ℝ → ℝ) (t : ℝ) :
    ∑ i, shift c A B t i * H i =
      (∑ i, A i * H i) + A c / B c t * (H c - ∑ i, B i t * H i) := by
  simp only [shift, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem price_drop {c : Fin k} {a : ℝ} {z A : Fin k → ℝ}
    {B : Fin k → ℝ → ℝ} (hA : 0 < A c)
    (hB : ∀ i, B i a = if i = c then 1 else 0)
    (hD : ∀ i, DifferentiableAt ℝ (B i) a)
    (hup : 0 < deriv (fun t => ∑ i, B i t * (∑ j, A j * kernel q (z i) (z j))) a) :
    ∀ᶠ t in 𝓝[>] a, energy (kernel q) z (shift c A B t) < energy (kernel q) z A := by
  let H := fun i => ∑ j, A j * kernel q (z i) (z j)
  let F := fun t => ∑ i, B i t * H i
  have hFc : F a = H c := by simp [F, hB, ite_mul]
  have hBc : B c a = 1 := by simp [hB]
  have hdF : HasDerivAt F (deriv F a) a :=
    (differentiableAt_of_deriv_ne_zero hup.ne').hasDerivAt
  have hm : DifferentiableAt ℝ (fun t => A c / B c t) a :=
    (differentiableAt_const _).div (hD c) (by simp [hBc])
  have hlin : HasDerivAt
      (fun t => ∑ i, shift c A B t i * H i) (A c * -deriv F a) a := by
    simp_rw [shift_pair]
    convert (hm.hasDerivAt.mul (hdF.const_sub (H c))).const_add (∑ i, A i * H i) using 1
    simp [hFc, hBc]
  have hv := energy_variation z (kernel_swap q) (f := shift c A B)
    (shift_deriv hBc hD A) (v := A c * -deriv F a) (by
      rw [shift_start hB A]
      exact hlin)
  have hn : 2 * (A c * -deriv F a) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg hA (neg_neg_of_pos hup))
  have hr := (hasDerivAt_iff_tendsto_slope_left_right.mp hv).2
  filter_upwards [self_mem_nhdsWithin, hr.eventually (gt_mem_nhds hn)] with t ht h
  have hp : a < t := ht
  change slope (fun s => energy (kernel q) z (shift c A B s)) a t < 0 at h
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hp), zero_mul, sub_lt_zero,
    shift_start hB A] at h
  exact h

private theorem transfer_diff (S : Finset (Fin k)) {z : Fin k → ℝ} (w : Fin k → ℝ)
    {c : Fin k} (hz : 0 < z c) (hzq : q*z c < 1) (i : Fin k) :
    DifferentiableAt ℝ (transfer q S z w c i) (z c) :=
  ((rho_diff hz hzq).mul_const _).mul ((cardPoly S z i).hasDerivAt _).differentiableAt

private theorem transfer_pair (S : Finset (Fin k)) (z w H : Fin k → ℝ) (c : Fin k)
    (q t : ℝ) :
    ∑ i, transfer q S z w c i t * H i = rho q t *
      (Lagrange.interpolate S z (fun i => orient w c * orient w i / rho q (z i) * H i)).eval t := by
  rw [cardPoly_interpolate, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold transfer; ring

private theorem kernel_pos {x y : ℝ} (hx : 0 < x) (hqx : q*x < 1) (hqy : q*y < 1) :
    0 < kernel q x y := by
  have hxy : 0 < max x y := lt_max_of_lt_left hx
  rw [kernel, sub_pos, ← one_div, lt_div_iff₀ hxy]
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- The normalized potential is largest at the first node. Its signed
interpolant therefore passes the odd-node derivative test. -/
private theorem transfer_increases {r : ℕ} (hd : 1 ≤ d) (hdk : 2*d ≤ r)
    (hq : 0 < q) (h1 : q < 1) {S : Finset (Fin k)} {z A : Fin k → ℝ} (w : Fin k → ℝ)
    {c : Fin k} (hc : c ∈ S) (hcard : S.card = d)
    (ha : z c = oddNode r 0) (hodd : ∀ i : Fin d, ∃ j ∈ S, z j = oddNode r i)
    (hI : Function.Injective z) (hfirst : ∀ i, z c ≤ z i)
    (hz : ∀ i, 0 < z i) (hzq : ∀ i, q*z i < 1)
    (hA : ∀ i, 0 ≤ A i) (hAc : 0 < A c) :
    0 < deriv (fun t => ∑ i, transfer q S z w c i t *
      (∑ j, A j * kernel q (z i) (z j))) (z c) := by
  let H := fun i => ∑ j, A j * kernel q (z i) (z j)
  have hH (i : Fin k) : 0 < H i := by
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hA j)
      (kernel_pos (hz i) (hzq i) (hzq j)).le)
      ⟨c, mem_univ c, mul_pos hAc (kernel_pos (hz i) (hzq i) (hzq c))⟩
  have hmax (i : Fin k) : H i ≤ H c := by
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (kernel_anti (hz c) (hfirst i) le_rfl) (hA j)
  let b := fun i => orient w c * orient w i / rho q (z i) * H i
  let P := Lagrange.interpolate S z b
  have hdeg : P.natDegree < d := by
    have hl : P.natDegree ≤ S.card - 1 :=
      natDegree_le_of_degree_le (Lagrange.degree_interpolate_le b hI.injOn)
    omega
  have heval (j : Fin k) (hj : j ∈ S) :
      rho q (z j) * P.eval (z j) = orient w c * orient w j * H j := by
    rw [show P.eval (z j) = b j from Lagrange.eval_interpolate_at_node b hI.injOn hj]
    have hρ := (rho_pos (hz j) (hzq j)).ne'
    unfold b
    field_simp
  have hval : rho q (oddNode r 0) * P.eval (oddNode r 0) = H c := by
    rw [← ha, heval c hc, ← sq, orient_sq, one_mul]
  have hbound (i : Fin d) :
      |rho q (oddNode r i) * P.eval (oddNode r i)| ≤ rho q (oddNode r 0) * P.eval (oddNode r 0) := by
    obtain ⟨j, hj, hij⟩ := hodd i
    rw [hval, ← hij, heval j hj, abs_mul, abs_mul, abs_orient, abs_orient,
      abs_of_pos (hH j), one_mul, one_mul]
    exact hmax j
  change 0 < deriv (fun t => ∑ i, transfer q S z w c i t * H i) (z c)
  simp_rw [transfer_pair, ha]
  exact oddNode_deriv_pos hd hdk hq h1 P hdeg ((hH c).trans_eq hval.symm) hbound

private theorem shift_nonneg {z w A : Fin k → ℝ} {c : Fin k} {S : Finset (Fin k)}
    (hc : c ∈ S) (hz : Function.Injective z) (hx : 0 < z c) (hxq : q * z c < 1)
    (hA : ∀ i, 0 ≤ A i) (hS : ∀ i ∈ S, 0 < A i) :
    ∀ᶠ t in 𝓝 (z c), ∀ i, 0 ≤ shift c A (transfer q S z w c) t i := by
  have hB := transfer_start w hc hz (rho_pos hx hxq)
  apply Filter.eventually_all.mpr
  intro i
  by_cases hi : i ∈ S
  · have h0 : 0 < shift c A (transfer q S z w c) (z c) i := by
      rw [shift_start hB A]
      exact hS i hi
    have h1 : transfer q S z w c c (z c) = 1 := by simp [hB]
    have hd := shift_deriv h1 (transfer_diff S w hx hxq) A i
    exact (hd.continuousAt.eventually (lt_mem_nhds h0)).mono fun t ht => le_of_lt ht
  · have hi' : i ≠ c := fun h => hi (h ▸ hc)
    exact Eventually.of_forall fun t => by
      simp [shift, hi', transfer, cardPoly, hi, hA]

private theorem room {z : Fin k → ℝ} {c : Fin k} (hc : ∀ i, c ≤ i) (hz : StrictMono z) :
    ∀ᶠ t in 𝓝 (z c), ∀ i, i ≠ c → t < z i := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases hi : i = c
  · simp [hi]
  · exact (eventually_lt_nhds (hz (lt_of_le_of_ne (hc i) (Ne.symm hi)))).mono
      fun t ht _ => ht

private theorem new_schedule {z : Fin k → ℝ} {c : Fin k} (hq : 0 < q)
    (hc : ∀ i, c ≤ i) (ha : z c < 1) (hs : Schedule q (fun i => q*z i))
    {t : ℝ} (ht : z c < t) (hroom : ∀ i, i ≠ c → t < z i) :
    Schedule q (fun i => q * node z c t i) := by
  obtain ⟨hm, hb, e, he⟩ := hs
  have he' : e ≠ c := by
    rintro rfl
    exact (mul_lt_of_lt_one_right hq ha).ne he
  have hte := mul_lt_mul_of_pos_left (hroom e he') hq
  refine ⟨?_, ?_, e, by simpa [node, he'] using he⟩
  · intro i j hij
    have hj : j ≠ c := (lt_of_le_of_lt (hc i) hij).ne'
    by_cases hi : i = c
    · simp only [node, ite_eq_left hi, ite_eq_right hj]
      exact mul_lt_mul_of_pos_left (hroom j hj) hq
    · simpa [node, hi, hj] using hm hij
  · intro i
    by_cases hi : i = c
    · simp only [node, ite_eq_left hi]
      exact ⟨(hb c).1.trans (mul_lt_mul_of_pos_left ht hq), hte.le.trans he.le⟩
    · simpa [node, hi] using hb i

private def reconstruct (q : ℝ) (c : Fin k) (z w : Fin k → ℝ)
    (f : ℝ → Fin k → ℝ) (t : ℝ) (i : Fin k) :=
  orient w i * f t i * rho q (node z c t i) / node z c t i

private theorem reconstruct_close {c : Fin k} {z w A : Fin k → ℝ}
    {f : ℝ → Fin k → ℝ} (hz : ∀ i, 0 < z i) (hzq : ∀ i, q * z i < 1)
    (hf : f (z c) = A) (hD : ∀ i, DifferentiableAt ℝ (fun t => f t i) (z c))
    (hA : ∀ i, w i * z i = orient w i * A i * rho q (z i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (z c), ∀ i, |reconstruct q c z w f t i - w i| < ε := by
  apply Filter.eventually_all.mpr
  intro i
  have hn : node z c (z c) i = z i := by by_cases hi : i = c <;> simp [node, hi]
  have hnode : ContinuousAt (fun t => node z c t i) (z c) := by
    by_cases hi : i = c
    · simpa only [node, ite_eq_left hi] using (continuousAt_id' (z c))
    · simp only [node, ite_eq_right hi]
      exact continuousAt_const
  have h0 : reconstruct q c z w f (z c) i = w i := by
    rw [reconstruct, hf, hn, ← hA, mul_div_cancel_right₀ _ (hz i).ne']
  have hr : ContinuousAt (rho q) (node z c (z c) i) := by
    rw [hn]
    exact (rho_diff (hz i) (hzq i)).continuousAt
  have hC : ContinuousAt (fun t => reconstruct q c z w f t i) (z c) :=
    ((continuousAt_const.mul (hD i).continuousAt).mul (hr.comp (f := fun t => node z c t i) hnode)).div hnode
      (by rw [hn]; exact (hz i).ne')
  exact (hC.sub (continuousAt_const (y := w i))).abs.eventually
    (gt_mem_nhds (by simpa only [Pi.sub_apply, h0, sub_self, abs_zero] using hε))

/-- The interpolation step improves any schedule with these active odd nodes
arbitrarily locally, including when all unused nodes are left unchanged. -/
theorem nestedActiveAtOddNodes : NestedActiveAtOddNodes := by
  intro k d r q z w c S hd hdr hq h1 hs hw hc hcard hfirst ha hodd hact ε hε
  have hz (i : Fin k) : 0 < z i := pos_of_mul_pos_right (hs.2.1 i).1 hq.le
  have hzq (i : Fin k) : q * z i < 1 := (hs.2.1 i).2.trans_lt h1
  have hmono : StrictMono z := fun _ _ hij =>
    lt_of_mul_lt_mul_left (hs.1 hij) hq.le
  have hr (i : Fin k) := rho_pos (hz i) (hzq i)
  let A := fun i => |w i| * z i / rho q (z i)
  have hA (i) : 0 ≤ A i :=
    div_nonneg (mul_nonneg (abs_nonneg _) (hz i).le) (hr i).le
  have hAS (i) (hi : i ∈ S) : 0 < A i :=
    div_pos (mul_pos (abs_pos.mpr (hact i hi)) (hz i)) (hr i)
  have hAw (i) : w i * z i = orient w i * A i * rho q (z i) := by
    unfold A
    rw [mul_assoc, div_mul_cancel₀ _ (hr i).ne', ← mul_assoc, orient_mul]
  let B := transfer q S z w c
  let f := shift c A B
  have hB : ∀ i, B i (z c) = if i = c then 1 else 0 :=
    transfer_start w hc hmono.injective (hr c)
  have hBc : B c (z c) = 1 := by rw [hB, ite_eq_left rfl]
  have hD : ∀ i, DifferentiableAt ℝ (B i) (z c) := transfer_diff S w (hz c) (hzq c)
  have hup := transfer_increases hd hdr hq h1 w hc hcard ha hodd hmono.injective
    (fun i => hmono.monotone (hfirst i)) hz hzq hA (hAS c hc)
  have hdrop := price_drop (hAS c hc) hB hD hup
  have hnear : ∀ᶠ t in 𝓝 (z c), (∀ i, i ≠ c → t < z i) ∧ B c t ≠ 0 ∧
      (∀ i, 0 ≤ f t i) ∧ q * t < q * z c + ε ∧
      (∀ i, |reconstruct q c z w f t i - w i| < ε) := by
    have hcap : ∀ᶠ t in 𝓝 (z c), q * t < q * z c + ε :=
      (continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    exact (room hfirst hmono).and (((hD c).continuousAt.eventually_ne
      (by simp [hBc])).and ((shift_nonneg hc hmono.injective (hz c) (hzq c) hA hAS).and
      (hcap.and (reconstruct_close hz hzq (shift_start hB A) (shift_deriv hBc hD A) hAw hε))))
  obtain ⟨t, hcost, ht, hroom, htB, hft, hεt, hclose⟩ :=
    (hdrop.and ((show ∀ᶠ t in 𝓝[>] (z c), z c < t from self_mem_nhdsWithin).and
      (hnear.filter_mono nhdsWithin_le_nhds))).exists
  have hlt : z c < 1 := ha.trans_lt (oddNode_lt_one (by omega))
  have hs' := new_schedule hq hfirst hlt hs ht hroom
  let z' := node z c t
  let w' := reconstruct q c z w f t
  have hle (i) : z i ≤ z' i := by
    by_cases hi : i = c
    · simpa [z', node, hi] using ht.le
    · simp [z', node, hi]
  have hz' (i) : 0 < z' i := (hz i).trans_le (hle i)
  have hzq' (i) : q * z' i < 1 := (hs'.2.1 i).2.trans_lt h1
  have hw' (i) : w' i * z' i = orient w i * f t i * rho q (z' i) :=
    div_mul_cancel₀ _ (hz' i).ne'
  refine ⟨fun i => q * z' i, w', hs',
    exact_preserved hmono.injective hr htB hcard.ge hw hAw hw', ?_, ?_, ?_, ?_, ?_, hclose⟩
  · rw [price_rescaled hq hz' hzq' (abs_orient w) hft hw',
      price_rescaled hq hz hzq (abs_orient w) hA hAw]
    refine lt_of_le_of_lt ?_ hcost
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (kernel_anti (hz i) (hle i) (hle j))
        (mul_nonneg (hft i) (hft j))
  · simpa [z', node] using mul_lt_mul_of_pos_left ht hq
  · simpa [z', node] using hεt
  · intro i hi
    simp [z', node, hi]
  · intro i hi
    have hi' : i ≠ c := fun h => hi (h ▸ hc)
    have hf : f t i = A i := by simp [f, shift, B, transfer, cardPoly, hi, hi']
    apply mul_right_cancel₀ (hz' i).ne'
    rw [hw', hf, show z' i = z i by simp [z', node, hi'], hAw]

/-- The `d` selected odd nodes suffice even if some other weights vanish. -/
theorem nestedOddActive : NestedOddActive := by
  intro k d q hd hdk hq h1 w hs hw hact
  let z := lobatto k 1
  let c : Fin k := ⟨0, by omega⟩
  let J := fun i : Fin d => (⟨2*i.val, by omega⟩ : Fin k)
  let S := univ.image J
  have hJ : Function.Injective J := by
    intro i j h
    have hij := congrArg Fin.val h
    simp only [J] at hij
    exact Fin.ext (by omega)
  have hcard : S.card = d := by simp [S, Finset.card_image_of_injective _ hJ]
  have hc : c ∈ S := Finset.mem_image.mpr ⟨⟨0, hd⟩, mem_univ _, by rfl⟩
  have hfirst : ∀ i, c ≤ i := fun _ => Nat.zero_le _
  have ha : z c = oddNode k 0 := (oddNode_eq_lobatto k 0 (by omega)).symm
  have hodd (i : Fin d) : ∃ j ∈ S, z j = oddNode k i :=
    ⟨J i, Finset.mem_image.mpr ⟨i, mem_univ i, rfl⟩,
      (oddNode_eq_lobatto k i (by omega)).symm⟩
  have hS (i : Fin k) (hi : i ∈ S) : w i ≠ 0 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hact j
  have hscale : lobatto k q = fun i => q * z i := by
    ext i
    unfold z lobatto
    ring
  rw [hscale] at hs hw ⊢
  obtain ⟨p', w', hs', hw', hp, _⟩ :=
    nestedActiveAtOddNodes hd hdk hq h1 hs hw hc hcard hfirst ha hodd hS 1 zero_lt_one
  exact ⟨p', w', hs', hw', hp⟩

/-- Every fully active Lobatto schedule admits a strictly cheaper rule at the
same cap and with the same number of rounds when `k ≥ 2*d` and `d ≥ 1`. -/
theorem nestedActive : NestedActive := by
  intro k d q hd hdk hq h1 w hs hw hact
  exact nestedOddActive hd hdk hq h1 w hs hw fun _ => hact _

end

end NestedRollouts.Statistics.Estimation.NestedRollout

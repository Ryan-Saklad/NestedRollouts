module

public import NestedRollouts.Statistics.Estimation.NestedLimitStatement
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! # Bounded coordinates for nested designs

The Brownian covariance `min x y` admits the usual decomposition by successive
increments. For the role of Brownian and triangular covariance kernels in signed
designs see Dette, Pepelyshev and Zhigljavsky, arXiv:1501.01774, §2 and Appendix B,
and Dette, Konstantinou and Zhigljavsky, arXiv:1511.01881, §3. Here centering
subtracts the square of the first moment. A cap below one keeps the resulting
quadratic form coercive in the tail sums scaled by square roots of gaps. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset Filter
open scoped Topology NNReal

noncomputable section

variable {k : ℕ} {q : ℝ}

/-- Net weight applied to the increment ending at round `i`. -/
def tailWeight (w : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j, if i ≤ j then w j else 0

/-- Normalized coefficient of the Brownian increment ending at `i`. -/
def scaledTail (p w : Fin k → ℝ) (i : Fin k) : ℝ :=
  Real.sqrt (jump p i) * tailWeight w i

lemma Schedule.jump_pos {p : Fin k → ℝ} (hp : Schedule q p) (i : Fin k) :
    0 < jump p i := by
  rw [jump, sub_pos, previous]
  split
  · apply hp.1
    simp only [Fin.lt_def]
    omega
  · exact (hp.2.1 i).1

lemma Schedule.last {p : Fin k → ℝ} (hp : Schedule q p) {i : Fin k} (hi : p i = q)
    (j : Fin k) : j ≤ i :=
  hp.1.le_iff_le.mp ((hp.2.1 j).2.trans_eq hi.symm)

lemma sum_jump_prefix (p : Fin k → ℝ) (j : Fin k) :
    (∑ i, if i ≤ j then jump p i else 0) = p j := by
  rw [← sum_filter]
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    induction j using Fin.induction with
    | zero =>
      have h : univ.filter (fun i : Fin (k+1) => i ≤ 0) = {0} := by
        ext i
        simp
      rw [h, sum_singleton]
      simp [jump, previous]
    | succ j ih =>
      have h : univ.filter (fun i : Fin (k+1) => i ≤ j.succ) =
          insert j.succ (univ.filter (fun i => i ≤ j.castSucc)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert,
          Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [h, sum_insert, ih, jump]
      · simp [previous]
        exact sub_add_cancel _ (p j.castSucc)
      · simp

/-- Summation by parts for arbitrary real values at the positive rounds. -/
theorem sum_tailWeight_jump (w f : Fin k → ℝ) :
    ∑ i, tailWeight w i * jump f i = ∑ j, w j * f j := by
  simp only [tailWeight, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = w j * ∑ i, if i ≤ j then jump f i else 0 := by
      simp only [mul_sum, mul_ite, ite_mul, zero_mul, mul_zero]
    _ = _ := by rw [sum_jump_prefix]

lemma energy_min_eq {p : Fin k → ℝ} (hp : Monotone p) (w : Fin k → ℝ) :
    energy min p w = ∑ i, (tailWeight w i) ^ 2 * jump p i := by
  have h (j l : Fin k) :
      w j * w l * min (p j) (p l) =
      ∑ i, (if i ≤ j then w j else 0) * (if i ≤ l then w l else 0) * jump p i := by
    rw [← hp.map_min, ← sum_jump_prefix p (min j l), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hj : i ≤ j <;> by_cases hl : i ≤ l <;> simp [hj, hl, le_min_iff]
  simp only [energy, h]
  rw [show (∑ j, ∑ l, ∑ i, (if i ≤ j then w j else 0) *
      (if i ≤ l then w l else 0) * jump p i) =
      ∑ j, ∑ i, ∑ l, (if i ≤ j then w j else 0) *
      (if i ≤ l then w l else 0) * jump p i from sum_congr rfl fun _ _ => sum_comm, sum_comm]
  simp only [tailWeight, sq, sum_mul_sum]
  simp only [sum_mul]

/-- The exact rank-one correction to the successive-increments formula. -/
theorem bridge_energy_eq {p : Fin k → ℝ} (hp : Monotone p) (w : Fin k → ℝ) :
    energy bridge p w =
      (∑ i, (tailWeight w i) ^ 2 * jump p i) - (∑ i, tailWeight w i * jump p i) ^ 2 := by
  rw [← energy_min_eq hp, sum_tailWeight_jump, sq, sum_mul_sum]
  simp only [energy, bridge, mul_sub, sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Schedule.sum_jump {p : Fin k → ℝ} (hp : Schedule q p) :
    ∑ i, jump p i = q := by
  obtain ⟨j, hj⟩ := hp.2.2
  simpa only [hp.last hj, ite_true, hj] using sum_jump_prefix p j

/-- The cap supplies a uniform lower bound, regardless of how close the nodes are. -/
theorem scaledTail_coercive {p : Fin k → ℝ} (hp : Schedule q p) (w : Fin k → ℝ) :
    (1 - q) * (∑ i, scaledTail p w i ^ 2) ≤ energy bridge p w := by
  have hcs : (∑ i, tailWeight w i * jump p i) ^ 2 ≤
      (∑ i, jump p i) * ∑ i, tailWeight w i ^ 2 * jump p i :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => (hp.jump_pos i).le) (fun i _ => mul_nonneg (sq_nonneg _) (hp.jump_pos i).le)
      (fun _ _ => le_of_eq (by ring))
  have hsq (i : Fin k) : scaledTail p w i ^ 2 = (tailWeight w i)^2 * jump p i := by
    rw [scaledTail, mul_pow, Real.sq_sqrt (hp.jump_pos i).le, mul_comm]
  rw [hp.sum_jump] at hcs
  simp only [hsq, bridge_energy_eq hp.1.monotone]
  linarith



/-- A bounded sequence of bridge energies admits a simultaneous limit of nodes
and scaled tails. The limiting nodes may coincide or reach the baseline. -/
theorem exists_tendsto_scaledTail {B : ℝ} (hq : q < 1) (p w : ℕ → Fin k → ℝ)
    (hp : ∀ n, Schedule q (p n)) (hB : ∀ n, energy bridge (p n) (w n) ≤ B) :
    ∃ (z v : Fin k → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i, z i ∈ Set.Icc 0 q) ∧ (∃ i, z i = q) ∧
      (∀ i, Tendsto (fun n => p (φ n) i) atTop (𝓝 (z i))) ∧
      (∀ i, Tendsto (fun n => scaledTail (p (φ n)) (w (φ n)) i) atTop (𝓝 (v i))) := by
  let R := Real.sqrt (B / (1-q))
  have bound (n : ℕ) (i : Fin k) : |scaledTail (p n) (w n) i| ≤ R := by
    apply Real.abs_le_sqrt
    refine (single_le_sum (f := fun j => scaledTail (p n) (w n) j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans ?_
    rw [le_div_iff₀ (sub_pos.mpr hq), mul_comm]
    exact (scaledTail_coercive (hp n) (w n)).trans (hB n)
  let data (n : ℕ) := (p n, scaledTail (p n) (w n))
  have box (n : ℕ) : data n ∈ Set.Icc ((fun _ => 0), fun _ => -R)
      ((fun _ => q), fun _ => R) :=
    ⟨⟨fun i => ((hp n).2.1 i).1.le, fun i => (abs_le.mp (bound n i)).1⟩,
      ⟨fun i => ((hp n).2.1 i).2, fun i => (abs_le.mp (bound n i)).2⟩⟩
  obtain ⟨a, ha, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq box
  have hnode (i : Fin k) : Tendsto (fun n => p (φ n) i) atTop (𝓝 (a.1 i)) :=
    (((continuous_apply i).comp continuous_fst).tendsto a).comp hlim
  refine ⟨a.1, a.2, φ, hφ, fun i => ⟨ha.1.1 i, ha.2.1 i⟩, ?_, hnode, fun i =>
    (((continuous_apply i).comp continuous_snd).tendsto a).comp hlim⟩
  obtain ⟨j, hj⟩ := (hp 0).2.2
  refine ⟨j, le_antisymm (ha.2.1 j) (ge_of_tendsto (hnode j) (.of_forall fun n => ?_))⟩
  obtain ⟨l, hl⟩ := (hp (φ n)).2.2
  exact hl.symm.trans_le ((hp (φ n)).1.monotone ((hp 0).last hj l))

end

end NestedRollouts.Statistics.Estimation.NestedRollout

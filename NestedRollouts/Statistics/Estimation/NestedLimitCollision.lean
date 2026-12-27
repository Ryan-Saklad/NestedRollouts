module

public import NestedRollouts.Statistics.Estimation.NestedLimitBridge
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

/-! # Limits of signed interpolation formulas

A Lipschitz function changes by at most the gap times its Lipschitz constant.
The change divided by the square root of the gap therefore tends to zero at a
collision. In the limit each surviving increment places opposite masses at its
endpoints. After collecting equal locations, unused positive rounds get weight
zero. Neither step imposes a bound on the individual weights. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset Filter
open scoped Topology NNReal

noncomputable section

variable {k : ℕ} {q : ℝ}

/-- Divided difference at the square-root scale. Its value at a collision is zero. -/
def scaledDifference (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f x - f y) / Real.sqrt (x - y)

lemma Schedule.previous_mem {p : Fin k → ℝ} (hp : Schedule q p) (hq : 0 < q)
    (i : Fin k) : previous p i ∈ Set.Icc 0 q := by
  rw [previous]
  split
  · exact ⟨(hp.2.1 _).1.le, (hp.2.1 _).2⟩
  · exact ⟨le_rfl, hq.le⟩

lemma previous_tendsto {p : ℕ → Fin k → ℝ} {z : Fin k → ℝ}
    (h : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (z i))) (i : Fin k) :
    Tendsto (fun n => previous (p n) i) atTop (𝓝 (previous z i)) := by
  by_cases hi : 0 < i.val
  · simpa only [previous, dite_eq_left hi] using h ⟨i.val - 1, by omega⟩
  · simp only [previous, dite_eq_right hi]
    exact tendsto_const_nhds

lemma scaledDifference_tendsto {x y : ℕ → ℝ} {a b : ℝ}
    (hx : ∀ n, x n ∈ Set.Icc 0 q) (hy : ∀ n, y n ∈ Set.Icc 0 q)
    (hlt : ∀ n, y n < x n) (ha : Tendsto x atTop (𝓝 a)) (hb : Tendsto y atTop (𝓝 b))
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f (Set.Icc 0 q)) :
    Tendsto (fun n => scaledDifference f (x n) (y n)) atTop (𝓝 (scaledDifference f a b)) := by
  have hs := (ha.sub hb).sqrt
  rcases (le_of_tendsto_of_tendsto' hb ha (fun n => (hlt n).le)).eq_or_lt with he|he
  · subst b
    have hlim : Tendsto (fun n => (L : ℝ) * Real.sqrt (x n - y n)) atTop (𝓝 0) := by
      simpa only [sub_self, Real.sqrt_zero, mul_zero] using hs.const_mul (L : ℝ)
    rw [show scaledDifference f a a = 0 by simp [scaledDifference]]
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
    have hn := sub_pos.mpr (hlt n)
    have hf' := hf.dist_le_mul _ (hx n) _ (hy n)
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos hn] at hf'
    rw [Real.dist_eq, sub_zero, scaledDifference, abs_div,
      abs_of_pos (Real.sqrt_pos.2 hn), div_le_iff₀ (Real.sqrt_pos.2 hn), mul_assoc,
      Real.mul_self_sqrt hn.le]
    exact hf'
  · have fl {z : ℕ → ℝ} {c : ℝ} (hz : ∀ n, z n ∈ Set.Icc 0 q)
        (hc : Tendsto z atTop (𝓝 c)) : Tendsto (fun n => f (z n)) atTop (𝓝 (f c)) :=
      (hf.continuousOn _ (isClosed_Icc.mem_of_tendsto hc (.of_forall hz))).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hc, .of_forall hz⟩)
    exact ((fl hx ha).sub (fl hy hb)).div hs (Real.sqrt_pos.2 (sub_pos.2 he)).ne'

/-- Exact expansion into the normalized gap coordinates. -/
theorem sum_eq_scaledDifferences {p : Fin k → ℝ} (hp : Schedule q p) (w : Fin k → ℝ)
    {f : ℝ → ℝ} (hf : f 0 = 0) :
    (∑ i, w i * f (p i)) = ∑ i, scaledTail p w i * scaledDifference f (p i) (previous p i) := by
  rw [← sum_tailWeight_jump w (fun i => f (p i))]
  refine sum_congr rfl fun i _ => ?_
  have hprev : previous (fun j => f (p j)) i = f (previous p i) := by
    rw [previous, previous]
    split <;> simp [hf]
  have hpos : Real.sqrt (p i - previous p i) ≠ 0 :=
    (Real.sqrt_pos.2 (hp.jump_pos i)).ne'
  rw [jump, hprev, scaledTail, jump, scaledDifference]
  field_simp

/-- Each Lipschitz test vanishing at the baseline has a limit along the same
subsequence, including when some positive node tends to zero. -/
theorem tendsto_scaledDifferences (hq : 0 < q) {p w : ℕ → Fin k → ℝ} {z v : Fin k → ℝ}
    (hp : ∀ n, Schedule q (p n))
    (hz : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (z i)))
    (hv : ∀ i, Tendsto (fun n => scaledTail (p n) (w n) i) atTop (𝓝 (v i)))
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f (Set.Icc 0 q)) (h0 : f 0 = 0) :
    Tendsto (fun n => ∑ i, w n i * f (p n i)) atTop
      (𝓝 (∑ i, v i * scaledDifference f (z i) (previous z i))) := by
  simp_rw [fun n => sum_eq_scaledDifferences (hp n) (w n) h0]
  refine tendsto_finsetSum _ fun i _ => (hv i).mul
    (scaledDifference_tendsto (fun n => ?_) (fun n => (hp n).previous_mem hq i)
      (fun n => sub_pos.mp ((hp n).jump_pos i)) (hz i) (previous_tendsto hz i) hf)
  exact ⟨((hp _).2.1 i).1.le, ((hp _).2.1 i).2⟩

/-- Complete the distinct positive limits, keeping the endpoint `q`, to a full
strictly increasing array. No regularity of the original ordering is needed. -/
lemma schedule_containing {z : Fin k → ℝ} (hq : 0 < q)
    (hz : ∀ i, z i ∈ Set.Icc 0 q) (he : ∃ i, z i = q) :
    ∃ t : Fin k → ℝ, Schedule q t ∧ ∀ i, z i = 0 ∨ z i ∈ Set.range t := by
  let : Infinite (Set.Ioc 0 q) := Set.Ioc.infinite hq
  let c (i : Fin k) : Set.Ioc 0 q :=
    if h : 0 < z i then ⟨z i, h, (hz i).2⟩ else ⟨q, hq, le_rfl⟩
  obtain ⟨s, hs, hk⟩ := Infinite.exists_superset_card_eq (univ.image c) k
    (card_image_le.trans (by simp))
  let t (i : Fin k) := (s.orderEmbOfFin hk i).val
  have hr (i : Fin k) (hi : 0 < z i) : z i ∈ Set.range t := by
    have hc : c i ∈ Set.range (s.orderEmbOfFin hk) := by
      rw [range_orderEmbOfFin]
      exact hs (mem_image_of_mem c (mem_univ i))
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, by simp [t, hj, c, hi]⟩
  obtain ⟨j, hj⟩ := he
  have hq' : q ∈ Set.range t := hj ▸ hr j (hq.trans_eq hj.symm)
  exact ⟨t, ⟨fun _ _ h => (s.orderEmbOfFin hk).strictMono h,
    fun i => (s.orderEmbOfFin hk i).property, hq'⟩, fun i =>
      ((hz i).1.eq_or_lt).elim (fun h => Or.inl h.symm) (fun h => Or.inr (hr i h))⟩

/-- Realize the limit of the normalized formulas by signed masses on a strict
schedule. Equal nodes contribute at the same location, points outside the
positive limiting support automatically receive zero weight. -/
theorem realize_scaledDifferences (hq : 0 < q) {z : Fin k → ℝ} (v : Fin k → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc 0 q) (he : ∃ i, z i = q) :
    ∃ t u : Fin k → ℝ, Schedule q t ∧ ∀ f : ℝ → ℝ, f 0 = 0 →
      (∑ i, v i * scaledDifference f (z i) (previous z i)) = ∑ j, u j * f (t j) := by
  obtain ⟨t, ht, hs⟩ := schedule_containing hq hz he
  let c (i : Fin k) := v i / Real.sqrt (jump z i)
  let δ (x : ℝ) (j : Fin k) : ℝ := if t j = x then 1 else 0
  let u (j : Fin k) := ∑ i, c i * (δ (z i) j - δ (previous z i) j)
  refine ⟨t, u, ht, fun f hf => ?_⟩
  have ha (x : ℝ) (hx : x = 0 ∨ x ∈ Set.range t) : ∑ j, δ x j * f (t j) = f x := by
    rcases hx with rfl | ⟨i, rfl⟩
    · have hn (j : Fin k) : t j ≠ 0 := (ht.2.1 j).1.ne'
      simp [δ, hn, hf]
    · simp [δ, ht.1.injective.eq_iff]
  have hb (i : Fin k) : previous z i = 0 ∨ previous z i ∈ Set.range t := by
    unfold previous
    split
    · exact hs _
    · exact Or.inl rfl
  simp only [u, sum_mul]
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, sub_mul, ← mul_sum, sum_sub_distrib, ha _ (hs i), ha _ (hb i)]
  unfold c jump scaledDifference
  ring


/-- Sequential compactness against all fixed Lipschitz tests with zero baseline.
The limit is realized on exactly `k` distinct positive rounds. -/
theorem exists_schedule_limit {B : ℝ} (hq : 0 < q) (hq' : q < 1)
    (p w : ℕ → Fin k → ℝ) (hp : ∀ n, Schedule q (p n))
    (hB : ∀ n, energy bridge (p n) (w n) ≤ B) :
    ∃ (t u : Fin k → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Schedule q t ∧
      ∀ (f : ℝ → ℝ) (L : ℝ≥0), LipschitzOnWith L f (Set.Icc 0 q) → f 0 = 0 →
        Tendsto (fun n => ∑ i, w (φ n) i * f (p (φ n) i)) atTop (𝓝 (∑ i, u i * f (t i))) := by
  obtain ⟨z, v, φ, hφ, hz, he, hl, hv⟩ := exists_tendsto_scaledTail hq' p w hp hB
  obtain ⟨t, u, ht, hu⟩ := realize_scaledDifferences hq v hz he
  refine ⟨t, u, φ, hφ, ht, fun f L hf h0 => ?_⟩
  rw [← hu f h0]
  exact tendsto_scaledDifferences hq (p := p ∘ φ) (w := w ∘ φ)
    (fun n => hp (φ n)) hl hv hf h0

end

end NestedRollouts.Statistics.Estimation.NestedRollout

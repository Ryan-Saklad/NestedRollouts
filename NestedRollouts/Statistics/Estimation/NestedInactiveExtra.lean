module

public import NestedRollouts.Statistics.Estimation.NestedInactive
public import NestedRollouts.Statistics.Estimation.NestedInactiveExtraStatement
public import Mathlib.Order.Fin.Tuple

@[expose] public section

/-! # Adding a rollout round without moving old rates

A temporary unused node below all existing rates permits the insertion
argument to be applied at any chosen active interior rate. A strictly
profitable new node exists in each neighbourhood of that rate.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset Filter Topology Inactive

noncomputable section

variable {d k : ℕ} {q : ℝ} {p w : Fin k → ℝ} {a : Fin k}

private theorem prepend (hp : Schedule q p) (hw : ExactWeights d p w) :
    ∃ y : ℝ, y < q ∧ Schedule q (Fin.cons y p) ∧ ExactWeights d (Fin.cons y p) (Fin.cons 0 w) ∧
      price (Fin.cons y p) (Fin.cons 0 w) = price p w := by
  obtain ⟨i, hi⟩ := hp.2.2
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image univ p (show (univ : Finset (Fin k)).Nonempty
    from ⟨i, mem_univ _⟩)
  have hy (j : Fin k) : p m / 2 < p j :=
    (half_lt_self (hp.2.1 m).1).trans_le (hm j (mem_univ j))
  have hy' : p m / 2 < q := (hy m).trans_le (hp.2.1 m).2
  refine ⟨p m / 2, hy', ⟨Fin.strictMono_cons.mpr ⟨hy, hp.1⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simpa using And.intro (half_pos (hp.2.1 m).1) hy'.le
    | succ j => simpa using hp.2.1 j
  · exact ⟨i.succ, by simpa using hi⟩
  · intro j hj hjd
    simpa [Fin.sum_univ_succ] using hw j hj hjd
  · simp [price, energy, Fin.sum_univ_succ]

/-- The new rate may be chosen arbitrarily close to a specified active
interior rate. The other rates remain fixed and are reweighted. -/
theorem extraRoundNear (hq : q < 1) (hp : Schedule q p) (hw : ExactWeights d p w)
    (ha : w a ≠ 0) (ha' : p a < q) {S : Set ℝ} (hS : S ∈ 𝓝 (p a)) :
    ∃ p' w' : Fin (k + 1) → ℝ, Schedule q p' ∧ ExactWeights d p' w' ∧
      (∀ i, ∃ j, p' j = p i) ∧ (∃ j, p' j ∈ S ∧ ∀ i, p' j ≠ p i) ∧
      price p' w' < price p w := by
  obtain ⟨y, hy, hp', hw', he⟩ := prepend hp hw
  let r : Fin (k + 1) → ℝ := Fin.cons y p
  let u : Fin (k + 1) → ℝ := Fin.cons 0 w
  have h₀ : u 0 = 0 := Fin.cons_zero _ _
  have h₁ : r 0 < q := by simpa [r] using hy
  have h₂ : u a.succ ≠ 0 := by simpa [u] using ha
  have h₃ : r a.succ < q := by simpa [r] using ha'
  have h₄ : S ∈ 𝓝 (r a.succ) := by simpa [r] using hS
  obtain ⟨x, hxs, hx, hx', hf, hlin⟩ := corner hp' hq h₂ h₃ h₄
  obtain ⟨t, ht⟩ := (reweight_better h₀ hlin).exists
  let e := Tuple.sort (slot r 0 x)
  refine ⟨_, _, slot_schedule hp' h₁ hx hx' hf,
    exact_permute (reweight_exact hp' hq hw' h₀ a.succ x t) e, ?_, ?_, ?_⟩
  · intro i
    refine ⟨e.symm i.succ, ?_⟩
    change slot r 0 x (e (e.symm i.succ)) = p i
    rw [e.apply_symm_apply, slot, ite_eq_right (Fin.succ_ne_zero _)]
    exact Fin.cons_succ _ _ _
  · refine ⟨e.symm 0, ?_⟩
    change slot r 0 x (e (e.symm 0)) ∈ S ∧ ∀ i, slot r 0 x (e (e.symm 0)) ≠ p i
    rw [e.apply_symm_apply, slot, ite_eq_left rfl]
    exact ⟨hxs, fun i => by simpa using hf i.succ⟩
  · rw [price_permute]
    exact ht.trans_eq he

theorem nestedExtra : NestedExtra := by
  intro d k q p w hd _ hq hp hw
  obtain ⟨a, ha', ha⟩ := interior_active hd hp hq hw
  obtain ⟨p', w', hp', hw', hold, _, hlt⟩ := extraRoundNear hq hp hw ha ha' univ_mem
  exact ⟨p', w', hp', hw', hold, hlt⟩

end

end NestedRollouts.Statistics.Estimation.NestedRollout

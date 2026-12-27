module

public import NestedRollouts.Statistics.Estimation.NestedChebStatement

@[expose] public section

/-! # Moving the first positive node of a shifted Chebyshev grid

The comparison concerns the correlation criterion in the nested-design question
of CausalSmith CSWP-2026-004v2 §4.1 (doi:10.5281/zenodo.22882630).
The numbers of rounds and moment equations and the cap stay fixed.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

/-- In normalized coordinates, any schedule containing the first `d` odd
points of a Lobatto grid of order `r ≥ 2*d` with nonzero weights, starting
at its first such point, admits a strict local improvement. Only its first
positive round moves and only the selected weights need change. -/
def NestedActiveAtOddNodes : Prop :=
  ∀ {k d r : ℕ} {q : ℝ} {z w : Fin k → ℝ} {c : Fin k} {S : Finset (Fin k)},
    1 ≤ d → 2 * d ≤ r → 0 < q → q < 1 → Schedule q (fun i => q * z i) →
    ExactWeights d (fun i => q * z i) w → c ∈ S → S.card = d →
    (∀ i, c ≤ i) → z c = oddNode r 0 → (∀ i : Fin d, ∃ j ∈ S, z j = oddNode r i) →
    (∀ i ∈ S, w i ≠ 0) → ∀ ε : ℝ, 0 < ε →
    ∃ p' w' : Fin k → ℝ, Schedule q p' ∧ ExactWeights d p' w' ∧
      price p' w' < price (fun i => q * z i) w ∧ q * z c < p' c ∧ p' c < q * z c + ε ∧
      (∀ i, i ≠ c → p' i = q * z i) ∧ (∀ i, i ∉ S → w' i = w i) ∧
      (∀ i, |w' i - w i| < ε)

/-- If the first `d` odd-numbered Lobatto nodes have nonzero weight and there
are at least `2*d` positive rounds, a new schedule and exact weights strictly
reduce the correlation price. Index 0 denotes the first positive round. -/
def NestedOddActive : Prop :=
  ∀ {k d : ℕ} {q : ℝ}, 1 ≤ d → ∀ hdk : 2 * d ≤ k, 0 < q → q < 1 →
    ∀ w : Fin k → ℝ, Schedule q (lobatto k q) → ExactWeights d (lobatto k q) w →
    (∀ i : Fin d, w ⟨2 * i.val, by omega⟩ ≠ 0) →
      ∃ p' w' : Fin k → ℝ, Schedule q p' ∧ ExactWeights d p' w' ∧
        price p' w' < price (lobatto k q) w

/-- In particular, no fully active shifted Chebyshev grid minimizes the price
when the number of positive rounds is at least twice the positive degree. -/
def NestedActive : Prop :=
  ∀ {k d : ℕ} {q : ℝ}, 1 ≤ d → 2 * d ≤ k → 0 < q → q < 1 →
    ∀ w : Fin k → ℝ, Schedule q (lobatto k q) → ExactWeights d (lobatto k q) w →
    (∀ i, w i ≠ 0) → ∃ p' w' : Fin k → ℝ,
      Schedule q p' ∧ ExactWeights d p' w' ∧ price p' w' < price (lobatto k q) w

end NestedRollouts.Statistics.Estimation.NestedRollout

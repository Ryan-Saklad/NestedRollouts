module

public import NestedRollouts.Statistics.Estimation.NestedPairStatement
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # Three-round estimation of a full-population contrast

The untreated round is deterministic. Both random measurements use the
same threshold ranks, one independent rank per unit. -/

namespace NestedRollouts.Statistics.Estimation.Examples

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open NestedRollouts.Statistics.Estimation.NestedRollout

/-- The measured contrast at two positive probabilities and the untreated baseline. -/
def twoPointValue {n : ℕ} (f : Response n) (w : Fin 2 → ℝ) (z : Fin n → Bool × Bool) : ℝ :=
  w 0 * f (fun i => (z i).1) + w 1 * f (fun i => (z i).2) -
    (w 0 + w 1) * f (fun _ => false)

/-- The actual finite design variance under independent per-unit threshold pairs. -/
def twoPointRisk {n : ℕ} (f : Response n) (p w : Fin 2 → ℝ) : ℝ :=
  variance (tensor (fun _ : Fin n => pairAtom (p 0) (p 1))) (twoPointValue f w)

/-- At cap 4/5 and mean degree one, the shifted Chebyshev grid has strictly larger
worst variance than the grid with interior probability 16/25. The lower witness
works for every unbiased choice of coefficients on the first grid. The competing
bound holds for every static response obeying the measured-round variance cap.
This is a measured-round version of the nested sampling question in
CausalSmith CSWP-2026-004v2, §4.1. For the every-rate condition see
`UniformSeparation`. -/
def TwoPointSeparation : Prop :=
  ∀ n : ℕ,
    let grid := lobatto 2 (4 / 5)
    let other := ![(16 : ℝ) / 25, 4 / 5]
    let rule := ![(5 : ℝ) / 16, 1]
    Schedule (4/5) grid ∧ Schedule (4/5) other ∧ ExactWeights 1 other rule ∧
    (∀ g : Response (n + 3), RoundCap (136/125) other g →
      twoPointRisk g other rule ≤ 19771/12000) ∧
    (∃ f : Response (n + 3), MeanOrder 1 f ∧ RoundCap (136/125) grid f ∧
      ∀ w, ExactWeights 1 grid w → 953/570 ≤ twoPointRisk f grid w) ∧
    (19771:ℝ)/12000 < 953/570

end

end NestedRollouts.Statistics.Estimation.Examples

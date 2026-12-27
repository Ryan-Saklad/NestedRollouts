module

public import NestedRollouts.Statistics.Estimation.NestedDominanceStatement
public import NestedRollouts.Statistics.Estimation.NestedGap
public import NestedRollouts.Statistics.Estimation.NestedActive

@[expose] public section

/-! # Strict loss on the shifted Chebyshev grid

This is a negative answer to the exact question in CausalSmith
CSWP-2026-004v2 §4.1, with an eventual gap in the actual assignment problem.
The finite four-unit case is proved independently in Examples.NestedUniform. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

theorem lobattoImprovement : LobattoImprovement := by
  intro d k q hd hk hq hq' h w hw
  have hp := lobatto_valid (by omega : 1 ≤ k) hq
  by_cases hz : ∃ i, w i = 0
  · exact inactive_improvable hd (by omega) hq hq' h hp hw hz
  exact nestedActive hd hk hq hq' w hp hw (not_exists.mp hz)

theorem lobattoGap : LobattoGap := by
  intro d k q hd hk hq hq' h
  have hp := lobatto_valid (by omega : 1 ≤ k) hq
  obtain ⟨w, hw⟩ := optimalGrid (by omega : d ≤ k) hp hq'
  obtain ⟨t,u,ht,hu,hlt⟩ := lobattoImprovement hd hk hq hq' h w hw.2.2.1
  exact hw.gap hq' ht hu hlt

end

end NestedRollouts.Statistics.Estimation.NestedRollout

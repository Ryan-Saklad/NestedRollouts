module

public import NestedRollouts.Statistics.Estimation.NestedGapStatement
public import NestedRollouts.Statistics.Estimation.NestedOptimal
public import NestedRollouts.Statistics.Estimation.NestedInactiveExtra
public import NestedRollouts.Statistics.Estimation.NestedLinear

@[expose] public section

/-! # Converting strict price improvements to a uniform strict variance gap

The limiting design is attained. This lets a single improved design
separate even the large-population worst risks, including changing rules. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open Filter

variable {k l d : ℕ} {q : ℝ} {p w : Fin k → ℝ}

theorem Optimal.gap {S : Set (Fin k → ℝ)} (h : Optimal d q S p w)
    (hq : q < 1) {t u : Fin l → ℝ} (ht : Schedule q t) (hu : ExactWeights d t u)
    (hlt : price t u < price p w) : StrictGap d q S l := by
  obtain ⟨C, hC, hC'⟩ := exists_between hlt
  exact ⟨t, u, C, ht, hu, hC, fun _ => roundBudget_of_price ht hq le_rfl,
    h.2.2.2.2.2 C hC'⟩

private theorem terminal_improvable (hl : 2 ≤ l) (hq : 1/2 < q) (hq' : q < 1)
    (hp : Schedule q p) (hw : ExactWeights 1 p w)
    (hterm : ¬ ∃ i, p i < q ∧ w i ≠ 0) :
    ∃ t u : Fin l → ℝ, Schedule q t ∧ ExactWeights 1 t u ∧ price t u < price p w := by
  obtain ⟨t, u, ht, hu, _, _, hprice⟩ := earlierImprovement hl hq hq'
  have he : ∀ i, p i < q → w i = 0 := by
    intro i hi
    by_contra hn
    exact hterm ⟨i, hi, hn⟩
  rw [price_eq_of_terminal hp hq' hw he]
  exact ⟨t, u, ht, hu, hprice⟩

theorem inactive_improvable (hd : 1 ≤ d) (hk : 2 ≤ k)
    (hq : 0 < q) (hq' : q < 1) (h : 2 ≤ d ∨ 1/2 < q)
    (hp : Schedule q p) (hw : ExactWeights d p w) (hz : ∃ i, w i = 0) :
    ∃ t u : Fin k → ℝ, Schedule q t ∧ ExactWeights d t u ∧ price t u < price p w := by
  by_cases hd' : 2 ≤ d
  · exact nestedInactive hd' hq hq' hp hw hz
  obtain rfl : d = 1 := by omega
  by_cases hi : ∃ i, p i < q ∧ w i ≠ 0
  · exact nestedInactiveOfInterior hd hq hq' hp hw hz hi
  exact terminal_improvable hk (h.resolve_left hd') hq' hp hw hi

theorem allRoundsActive : AllRoundsActive := by
  intro k d q p w hd hk hq hq' h hopt i hi
  obtain ⟨t, u, ht, hu, hlt⟩ := inactive_improvable hd hk hq hq' h
    hopt.2.1 hopt.2.2.1 ⟨i, hi⟩
  exact (not_lt_of_ge (hopt.2.2.2.2.1 t (Set.mem_univ _) ht u hu)) hlt

theorem moreMeasurements : MoreMeasurements := by
  intro k d q hd hdk hq hq' h
  obtain ⟨p, w, hopt⟩ := optimalRollout (hd.trans hdk) hdk hq hq'
  have hp := hopt.2.1
  have hw := hopt.2.2.1
  by_cases hd' : 2 ≤ d
  · obtain ⟨t,u,ht,hu,_,hlt⟩ := nestedExtra hd' hq hq' hp hw
    exact hopt.gap hq' ht hu hlt
  obtain rfl : d = 1 := by omega
  by_cases hi : ∃ i, p i < q ∧ w i ≠ 0
  · obtain ⟨i, hi, hi'⟩ := hi
    obtain ⟨t,u,ht,hu,_,_,hlt⟩ := extraRoundNear hq' hp hw hi' hi univ_mem
    exact hopt.gap hq' ht hu hlt
  obtain ⟨t,u,ht,hu,hlt⟩ := terminal_improvable (by omega : 2 ≤ k+1)
    (h.resolve_left hd') hq' hp hw hi
  exact hopt.gap hq' ht hu hlt

end

end NestedRollouts.Statistics.Estimation.NestedRollout

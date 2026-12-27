module

public import NestedRollouts.Statistics.Estimation.NestedInactiveStatement
public import NestedRollouts.Statistics.Estimation.NestedInactiveEndpoint
public import NestedRollouts.Statistics.Estimation.NestedInactiveInsertion
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-! # No unused rounds in optimal nested designs at degree at least two

A spare interior round can take part of the weight near an active
interior rate. An unused final round instead allows a common increase
of the odds. Both improvements keep exactly the given number of rounds.
-/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset Filter Topology

noncomputable section

variable {d k : ℕ} {q x : ℝ} {p w : Fin k → ℝ} {o a : Fin k}

namespace Inactive

theorem slot_injective (hp : Schedule q p) (o : Fin k) (h : ∀ i, x ≠ p i) :
    Function.Injective (slot p o x) := by
  intro i j he
  by_cases hi : i = o
  · by_cases hj : j = o
    · exact hi.trans hj.symm
    · exact (h j (by simpa [slot, hi, hj] using he)).elim
  · by_cases hj : j = o
    · exact (h i (by simpa [slot, hi, hj] using he.symm)).elim
    · exact hp.1.injective (by simpa [slot, hi, hj] using he)

theorem slot_schedule (hp : Schedule q p) (ho : p o < q)
    (hx : 0 < x) (hx' : x < q) (h : ∀ i, x ≠ p i) :
    Schedule q (slot p o x ∘ Tuple.sort (slot p o x)) := by
  let e := Tuple.sort (slot p o x)
  refine ⟨(Tuple.monotone_sort _).strictMono_of_injective
    ((slot_injective hp o h).comp e.injective), ?_, ?_⟩
  · intro i
    change 0 < slot p o x (e i) ∧ slot p o x (e i) ≤ q
    by_cases hi : e i = o
    · simpa [slot, hi] using And.intro hx hx'.le
    · simpa [slot, hi] using hp.2.1 (e i)
  · obtain ⟨i, hi⟩ := hp.2.2
    have hio : i ≠ o := by rintro rfl; exact ho.ne hi
    refine ⟨e.symm i, ?_⟩
    change slot p o x (e (e.symm i)) = q
    rw [e.apply_symm_apply, slot, ite_eq_right hio, hi]

theorem exact_permute (hw : ExactWeights d p w) (e : Equiv.Perm (Fin k)) :
    ExactWeights d (p ∘ e) (w ∘ e) := by
  intro j hj hjd
  exact (Equiv.sum_comp e (fun i => w i * (p i)^j)).trans (hw j hj hjd)

theorem price_permute (p w : Fin k → ℝ) (e : Equiv.Perm (Fin k)) :
    price (p ∘ e) (w ∘ e) = price p w := by
  unfold price energy
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i => ∑ j, |w i| * |w j| * corr (p i) (p j)))
  refine sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp e (fun j => |w (e i)| * |w j| * corr (p (e i)) (p j))

/-- At least two moment equations force a nonzero interior weight. -/
theorem interior_active (hd : 2 ≤ d) (hp : Schedule q p)
    (hq : q < 1) (hw : ExactWeights d p w) :
    ∃ a, p a < q ∧ w a ≠ 0 := by
  have hc : 1 < (nodes w).card := hd.trans (card_nodes hp hq hw)
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp hc
  by_cases he : p a = q
  · have hb' : p b ≠ q := by rw [← he]; exact hp.1.injective.ne hab.symm
    exact ⟨b, lt_of_le_of_ne (hp.2.1 b).2 hb', mem_nodes.mp hb⟩
  · exact ⟨a, lt_of_le_of_ne (hp.2.1 a).2 he, mem_nodes.mp ha⟩

end Inactive

open Inactive

/-- With an unused interior round and an active interior one, reassign
the former to a fresh rate and compensate through interpolation. -/
theorem inactiveInterior (hq : q < 1) (hp : Schedule q p) (hw : ExactWeights d p w)
    (ho : w o = 0) (ho' : p o < q) (ha : w a ≠ 0) (ha' : p a < q) :
    ∃ p' w' : Fin k → ℝ, Schedule q p' ∧ ExactWeights d p' w' ∧ price p' w' < price p w := by
  obtain ⟨x, _, hx, hx', h, hlin⟩ := corner hp hq ha ha' univ_mem
  obtain ⟨t, ht⟩ := (reweight_better ho hlin).exists
  let e := Tuple.sort (slot p o x)
  refine ⟨_, _, slot_schedule hp ho' hx hx' h,
    exact_permute (reweight_exact hp hq hw ho a x t) e, ?_⟩
  rwa [price_permute]

theorem nestedInactiveOfInterior : NestedInactiveOfInterior := by
  intro d k q p w hd _ hq hp hw hz hi
  obtain ⟨o, ho⟩ := hz
  by_cases he : p o = q
  · apply inactiveEndpoint hd hq hp hw
    intro i hi
    rwa [hp.1.injective (hi.trans he.symm)]
  obtain ⟨a, ha', ha⟩ := hi
  exact inactiveInterior hq hp hw ho (lt_of_le_of_ne (hp.2.1 o).2 he) ha ha'

theorem nestedInactive : NestedInactive := by
  intro d k q p w hd hq hq' hp hw hz
  exact nestedInactiveOfInterior (by omega) hq hq' hp hw hz (interior_active hd hp hq' hw)

end

end NestedRollouts.Statistics.Estimation.NestedRollout

module

public import NestedRollouts.Statistics.Estimation.NestedJointStatement
public import NestedRollouts.Statistics.Estimation.NestedLimitBridge
import NestedRollouts.Foundations.Probability.Product

@[expose] public section

/-! # Marginals of one nested assignment history

A threshold is crossed precisely when the activation time lies in its prefix.
The intersection of two such prefixes ends at their earlier endpoint. Applying
the finite product pushforward theorem gives the assignment laws for any number
of units, including when responses depend on the entire assignment. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n k : ℕ} {p : Fin k → ℝ} {q : ℝ}

theorem activationMass_law (hp : Schedule q p) (hq : q ≤ 1) :
    IsProbVec (activationMass q p) := by
  constructor
  · rintro (_|i)
    · exact sub_nonneg.mpr hq
    · exact (hp.jump_pos i).le
  · rw [Fintype.sum_option]
    simp only [activationMass, hp.sum_jump, sub_add_cancel]

theorem jointLaw_isProbVec (hp : Schedule q p) (hq : q ≤ 1) (n : ℕ) :
    IsProbVec (jointLaw q p n) :=
  isProbVec_tensor fun _ => activationMass_law hp hq

theorem assignment_monotone (r : Fin n → Option (Fin k)) (a : Fin n) :
    Monotone fun i => assignment i r a := by
  intro i j hij
  simp only [assignment]
  cases r a with
  | none => exact le_rfl
  | some l =>
    by_cases hi : l ≤ i
    · simp [active, hi, hi.trans hij]
    · simp [active, hi]

theorem active_law (hp : Schedule q p) (i : Fin k) :
    pushMass (active i) (activationMass q p) = bernoulliVec (p i) := by
  have ht : pushMass (active i) (activationMass q p) true = p i := by
    simpa [pushMass, Fintype.sum_option, active, activationMass] using sum_jump_prefix p i
  have hs := pushMass_sum (active i) (activationMass q p)
  rw [Fintype.sum_bool, ht, Fintype.sum_option] at hs
  simp only [activationMass, hp.sum_jump, sub_add_cancel] at hs
  funext b
  cases b with
  | true => exact ht
  | false => rw [bernoulliVec_apply_false]; linarith

theorem active_pair_law (hp : Schedule q p) (i j : Fin k) :
    pushMass (fun a => (active i a, active j a)) (activationMass q p) = pairAtom (p i) (p j) := by
  let both (a : Option (Fin k)) := (active i a, active j a)
  let m := pushMass both (activationMass q p)
  have htt : m (true, true) = min (p i) (p j) := by
    rw [← hp.1.monotone.map_min]
    simpa [m, both, pushMass, Fintype.sum_option, active, activationMass, le_min_iff]
      using sum_jump_prefix p (min i j)
  have h1 : pushMass Prod.fst m = bernoulliVec (p i) := by
    unfold m
    rw [pushMass_comp]
    exact active_law hp i
  have h2 : pushMass Prod.snd m = bernoulliVec (p j) := by
    unfold m
    rw [pushMass_comp]
    exact active_law hp j
  have hi := congrFun h1 true
  have hj := congrFun h2 true
  have hi' := congrFun h1 false
  simp [pushMass, Fintype.sum_prod_type, bernoulliVec] at hi hj hi'
  change m = _
  funext b
  rcases b with ⟨a, b⟩
  cases a <;> cases b <;> simp only [pairAtom] <;> linarith

/-- The full assignment at any one round is an independent Bernoulli product. -/
theorem assignment_law (hp : Schedule q p) (n : ℕ) (i : Fin k) :
    pushMass (assignment i) (jointLaw q p n) = tensor (fun _ : Fin n => bernoulliVec (p i)) := by
  simpa only [active_law hp] using! pushMass_map_tensor (fun _ : Fin n => active i)
    (fun _ : Fin n => activationMass q p)

/-- The product of the two-round atoms follows from the same joint law for
every pair, with no ordering requirement on the pair. -/
theorem assignment_pair_law (hp : Schedule q p) (n : ℕ) (i j : Fin k) :
    pushMass (fun r a => (assignment i r a, assignment j r a)) (jointLaw q p n) =
      tensor (fun _ : Fin n => pairAtom (p i) (p j)) := by
  simpa only [active_pair_law hp] using! pushMass_map_tensor
    (fun _ : Fin n => fun a => (active i a, active j a)) (fun _ : Fin n => activationMass q p)

theorem assignment_mean (hp : Schedule q p) (f : Response n) (i : Fin k) :
    expectation (jointLaw q p n) (fun r => f (assignment i r)) = atMean f (p i) := by
  rw [atMean, ← assignment_law hp n i]
  exact (pushMass_integral (assignment i) (jointLaw q p n) f).symm

theorem assignment_product (hp : Schedule q p) (f g : Response n) (i j : Fin k) :
    expectation (jointLaw q p n) (fun r => f (assignment i r) * g (assignment j r)) =
      pairMoment f g (p i) (p j) := by
  rw [pairMoment, ← assignment_pair_law hp n i j]
  exact (pushMass_integral (fun r a => (assignment i r a, assignment j r a)) (jointLaw q p n)
    (fun z : Fin n → Bool × Bool => f (fun a => (z a).1) * g (fun a => (z a).2))).symm

theorem assignment_covariance (hp : Schedule q p) (hq : q ≤ 1)
    (f g : Response n) (i j : Fin k) :
    covariance (jointLaw q p n) (fun r => f (assignment i r)) (fun r => g (assignment j r)) =
      pairCov f g (p i) (p j) := by
  rw [covariance_eq_sub (jointLaw_isProbVec hp hq n).sum_eq_one, assignment_product hp,
    assignment_mean hp, assignment_mean hp, pairCov]

end

end NestedRollouts.Statistics.Estimation.NestedRollout

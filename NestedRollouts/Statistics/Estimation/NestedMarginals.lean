module

public import NestedRollouts.Statistics.Estimation.NestedMoments

@[expose] public section

/-! # The nested pair law and its marginals -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n : ℕ}

theorem pairAtom_law {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    IsProbVec (pairAtom p q) := by
  refine ⟨fun b => ?_, ?_⟩
  · rcases b with ⟨a,b⟩
    cases a <;> cases b <;> simp only [pairAtom]
    · rcases le_total p q with h | h
      · rw [min_eq_left h]
        linarith
      rw [min_eq_right h]
      linarith
    · exact sub_nonneg.mpr (min_le_right _ _)
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact le_min hp hq
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, pairAtom]
    ring

theorem pairMoment_const (a b : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (hq' : q ≤ 1) : pairMoment (n := n) (fun _ => a) (fun _ => b) p q = a * b :=
  expectation_const_of_sum
    (isProbVec_tensor (fun _ : Fin n => pairAtom_law hp hp' hq hq')).sum_eq_one _

theorem pairMoment_one_right (f : Response n) {p q : ℝ} (hpq : p ≤ q) :
    pairMoment f (fun _ => 1) p q = atMean f p := by
  induction n with
  | zero =>
    simp only [pairMoment, atMean, expectation, tensor, Fintype.sum_unique,
      Finset.univ_eq_empty, prod_empty, one_mul, mul_one]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [pairMoment_succ _ _ hpq, atMean_succ]
    have e (b : Bool) : branch (n := n) (fun _ => 1) b = fun _ => 1 := rfl
    rw [e, e, ih, ih]
    ring

theorem pairMoment_one_left (g : Response n) {p q : ℝ} (hpq : p ≤ q) :
    pairMoment (fun _ => 1) g p q = atMean g q := by
  induction n with
  | zero =>
    simp only [pairMoment, atMean, expectation, tensor, Fintype.sum_unique,
      Finset.univ_eq_empty, prod_empty, one_mul]
    exact congrArg g (Subsingleton.elim _ _)
  | succ n ih =>
    rw [pairMoment_succ _ _ hpq, atMean_succ]
    have e (b : Bool) : branch (n := n) (fun _ => 1) b = fun _ => 1 := rfl
    rw [e, e, ih, ih]
    ring

theorem pairMarginalL (f : Response n) {p q : ℝ} (hpq : p ≤ q) :
    expectation (tensor (fun _ : Fin n => pairAtom p q))
      (fun z => f (fun i => (z i).1)) = atMean f p := by
  simpa only [pairMoment, mul_one] using pairMoment_one_right f hpq

theorem pairMarginalR (g : Response n) {p q : ℝ} (hpq : p ≤ q) :
    expectation (tensor (fun _ : Fin n => pairAtom p q))
      (fun z => g (fun i => (z i).2)) = atMean g q := by
  simpa only [pairMoment, one_mul] using pairMoment_one_left g hpq

theorem pairCov_eq (f g : Response n) {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) :
    covariance (tensor (fun _ : Fin n => pairAtom p q))
      (fun z => f (fun i => (z i).1)) (fun z => g (fun i => (z i).2)) = pairCov f g p q := by
  have hw := isProbVec_tensor (fun _ : Fin n => pairAtom_law hp (hpq.trans hq) (hp.trans hpq) hq)
  rw [covariance_eq_sub hw.sum_eq_one, pairMarginalL f hpq, pairMarginalR g hpq]
  rfl

end

end NestedRollouts.Statistics.Estimation.NestedRollout

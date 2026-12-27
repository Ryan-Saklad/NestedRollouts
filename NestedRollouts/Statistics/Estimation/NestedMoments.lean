module

public import NestedRollouts.Statistics.Estimation.NestedPairStatement

@[expose] public section

/-! # Moments under a shared threshold rank

The decompositions isolate one coordinate of the Bernoulli product. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n : ℕ}

/-- Restrict the response to assignments with a specified first bit. -/
def branch (f : Response (n + 1)) (b : Bool) : Response n :=
  fun z => f (Fin.cons b z)

theorem atMean_succ (f : Response (n + 1)) (p : ℝ) :
    atMean f p = p * atMean (branch f true) p + (1 - p) * atMean (branch f false) p := by
  unfold atMean expectation
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [tensor, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    branch, bernoulliVec_apply_true, bernoulliVec_apply_false, mul_sum, mul_assoc]

/-- At a deterministic endpoint all coordinates equal the prescribed status. -/
theorem atMean_endpoint (f : Response n) (b : Bool) :
    atMean f (if b then 1 else 0) = f (fun _ => b) := by
  induction n with
  | zero =>
    simp only [atMean, expectation, tensor, Fintype.sum_unique,
      Finset.univ_eq_empty, prod_empty, one_mul]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [atMean_succ, ih, ih]
    cases b <;> simp [branch] <;> apply congrArg f <;> funext i <;>
      cases i using Fin.cases <;> simp

theorem atMean_treated (f : Response n) : atMean f 1 = f (fun _ => true) :=
  atMean_endpoint f true

theorem atMean_untreated (f : Response n) : atMean f 0 = f (fun _ => false) :=
  atMean_endpoint f false

theorem pairMoment_succ (f g : Response (n + 1)) {p q : ℝ} (hpq : p ≤ q) :
    pairMoment f g p q =
    p * pairMoment (branch f true) (branch g true) p q +
    (q-p) * pairMoment (branch f false) (branch g true) p q +
    (1-q) * pairMoment (branch f false) (branch g false) p q := by
  have left (b : Bool × Bool) (z : Fin n → Bool × Bool) :
      (fun i => ((Fin.cons b z : Fin (n+1) → Bool × Bool) i).1) = Fin.cons b.1 (fun i => (z i).1) := by
    funext i
    cases i using Fin.cases <;> simp
  have right (b : Bool × Bool) (z : Fin n → Bool × Bool) :
      (fun i => ((Fin.cons b z : Fin (n+1) → Bool × Bool) i).2) = Fin.cons b.2 (fun i => (z i).2) := by
    funext i
    cases i using Fin.cases <;> simp
  have eq : 1 - p - q + p = 1 - q := by ring
  unfold pairMoment expectation
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool × Bool)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [tensor, Fintype.sum_bool, Fin.consEquiv_apply, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, branch, left, right, pairAtom, min_eq_left hpq,
    sub_self, eq, zero_mul, sum_const_zero, add_zero, mul_sum, mul_assoc]
  ring

theorem pairMoment_flip (f g : Response n) (p q : ℝ) :
    pairMoment f g p q = pairMoment g f q p := by
  let e : (Fin n → Bool × Bool) ≃ (Fin n → Bool × Bool) :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.prodComm _ _)
  unfold pairMoment expectation
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have he (i : Fin n) : pairAtom q p (e z i) = pairAtom p q (z i) := by
    change pairAtom q p (z i).swap = pairAtom p q (z i)
    rcases z i with ⟨a,b⟩
    cases a <;> cases b <;> simp [pairAtom, min_comm q p]
    ring
  simp only [tensor, he]
  rw [mul_comm (f _)]
  rfl

theorem pairCov_flip (f g : Response n) (p q : ℝ) :
    pairCov f g p q = pairCov g f q p := by
  rw [pairCov, pairCov, pairMoment_flip, mul_comm]

theorem pairMoment_diag (f g : Response n) (p : ℝ) :
    pairMoment f g p p = atMean (fun z => f z * g z) p := by
  induction n with
  | zero =>
    simp only [pairMoment, atMean, expectation, Fintype.sum_unique, tensor,
      Finset.univ_eq_empty, prod_empty, one_mul]
    exact congrArg₂ (· * ·) (congrArg f (Subsingleton.elim _ _))
      (congrArg g (Subsingleton.elim _ _))
  | succ n ih =>
    rw [pairMoment_succ f g (le_refl p), atMean_succ, sub_self, zero_mul, add_zero, ih, ih]
    rfl

theorem pairCov_diag (f : Response n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    pairCov f f p p = atVar f p := by
  have hv := isProbVec_tensor (fun _ : Fin n => isProbVec_bernoulliVec hp hp')
  rw [pairCov, pairMoment_diag, atVar, variance_eq_sub hv.sum_eq_one]
  simp only [atMean, sq]

theorem atVar_succ (f : Response (n+1)) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    atVar f p = p * atVar (branch f true) p + (1-p) * atVar (branch f false) p +
      p*(1-p) * (atMean (branch f true) p - atMean (branch f false) p)^2 := by
  simp only [← pairCov_diag _ hp hp', pairCov]
  rw [pairMoment_succ f f (le_refl p), atMean_succ]
  ring

theorem pairCov_succ (f g : Response (n + 1)) {p q : ℝ} (hpq : p ≤ q) :
    pairCov f g p q =
    p * pairCov (branch f true) (branch g true) p q +
    (q-p) * pairCov (branch f false) (branch g true) p q +
    (1-q) * pairCov (branch f false) (branch g false) p q +
    p*(1-q) * ((atMean (branch f true) p - atMean (branch f false) p) *
      (atMean (branch g true) q - atMean (branch g false) q)) := by
  simp only [pairCov]
  rw [pairMoment_succ f g hpq, atMean_succ, atMean_succ]
  ring

end

end NestedRollouts.Statistics.Estimation.NestedRollout

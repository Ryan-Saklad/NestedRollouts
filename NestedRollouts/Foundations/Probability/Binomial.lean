module

public import Mathlib.Topology.Algebra.Polynomial
public import NestedRollouts.Foundations.Probability.Product
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The binomial law

`binomialMass n k p = C(n, k) pᵏ (1 - p)ⁿ⁻ᵏ` (`binomialMass_eq`), the value at
`p` of the Bernstein polynomial. It is Mathlib's binomial measure on atoms
(`binomial_real_singleton_eq_binomialMass`), and it is the law of the number of
coordinates in an event `A` under iid draws from any vector of total mass one
(`pushMass_card_filter_tensor`, no sign condition on the vector).

The identities `∑ₖ binomialMass n k p = 1`, the mean `n p`, the variance
`n p (1 - p)` and the alternating sum `∑ₖ (-1)ᵏ binomialMass n k p = (1 - 2p)ⁿ`
hold for every real `p`. The count of an even or odd number of successes has
mass `(1 ± (1 - 2p)ⁿ) / 2` (`sum_binomialMass_even`, `sum_binomialMass_odd`).

The lower tail `P(count ≤ k)` is the polynomial `binomialLowerCDF n k` in `p`,
whose derivative is `-n` times one Bernstein polynomial of degree `n - 1`
(`binomialLowerCDF_derivative`). It is antitone on `[0, 1]`, so Mathlib's
binomial measure is stochastically increasing in `p`
(`binomial_real_Iio_antitone`, `binomial_real_Ici_monotone`).

`parityBinomialMass n b k = C(n, k) / 2ⁿ⁻¹` on the counts of parity `b` is the
fair binomial law conditioned on the parity of the count. For `n > 0` it is a
probability vector, and the two parity classes have the same expectation of
every polynomial of degree below `n` (`sum_parityBinomialMass_mul_eval_eq`): a
parity is invisible to the first `n - 1` moments of the count. -/

@[expose] public section

namespace NestedRollouts.Foundations.Probability

open Finset Polynomial
open scoped fwdDiff

noncomputable section

/-- The binomial mass of `k` successes in `n` independent trials with success
probability `p`: the value at `p` of the Bernstein polynomial `C(n, k) Xᵏ (1 - X)ⁿ⁻ᵏ`. -/
def binomialMass (n k : ℕ) (p : ℝ) : ℝ := (bernsteinPolynomial ℝ n k).eval p

theorem binomialMass_eq (n k : ℕ) (p : ℝ) :
    binomialMass n k p = n.choose k * p ^ k * (1 - p) ^ (n - k) := by
  simp [binomialMass, bernsteinPolynomial]

theorem binomialMass_of_lt {n k : ℕ} (h : n < k) (p : ℝ) : binomialMass n k p = 0 := by
  simp [binomialMass_eq, Nat.choose_eq_zero_of_lt h]

theorem binomialMass_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n k : ℕ) :
    0 ≤ binomialMass n k p := by
  rw [binomialMass_eq]
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- Every count `k ≤ n` has positive mass when `0 < p < 1`. -/
theorem binomialMass_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {n k : ℕ} (hk : k ≤ n) :
    0 < binomialMass n k p := by
  rw [binomialMass_eq]
  have : 0 < 1 - p := by linarith
  have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  positivity

theorem binomialMass_half (n k : ℕ) : binomialMass n k (1 / 2) = n.choose k / 2 ^ n := by
  rcases le_or_gt k n with hk | hk
  · rw [binomialMass_eq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hk, one_div, inv_pow, div_eq_mul_inv]
  · rw [binomialMass_of_lt hk, Nat.choose_eq_zero_of_lt hk]; simp

/-- The binomial masses sum to one at every real `p`. -/
theorem sum_binomialMass (n : ℕ) (p : ℝ) : ∑ k ∈ range (n + 1), binomialMass n k p = 1 := by
  simpa [binomialMass, Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ n)

theorem isProbVec_binomialMass {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    IsProbVec (fun k : Fin (n + 1) => binomialMass n k p) :=
  ⟨fun k => binomialMass_nonneg h0 h1 n k, by
    rw [Fin.sum_univ_eq_sum_range (fun k => binomialMass n k p)]; exact sum_binomialMass n p⟩

/-- The mean of the binomial law is `n p`, at every real `p`. -/
theorem sum_binomialMass_mul (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), binomialMass n k p * k = n * p := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, nsmul_eq_mul,
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by rw [binomialMass, mul_comm]

/-- The variance of the binomial law is `n p (1 - p)`, at every real `p`. -/
theorem sum_binomialMass_mul_sub_sq (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), binomialMass n k p * (k - n * p) ^ 2 = n * p * (1 - p) := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_smul, nsmul_eq_mul, Polynomial.eval_natCast,
    Polynomial.eval_X, Polynomial.eval_one, smul_eq_mul] at h
  rw [show (n : ℝ) * p * (1 - p) = n * p * (1 - p) from rfl, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [binomialMass]; ring

/-- Mathlib's binomial measure has the binomial masses as atoms. -/
theorem binomial_real_singleton_eq_binomialMass (n k : ℕ) (p : unitInterval) :
    (ProbabilityTheory.binomial n p).real {k} = binomialMass n k p := by
  rw [ProbabilityTheory.binomial_real_singleton, binomialMass_eq]

/-- The alternating binomial sum: `∑ₖ (-1)ᵏ binomialMass n k p = (1 - 2p)ⁿ`. -/
theorem sum_binomialMass_mul_neg_one_pow (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), binomialMass n k p * (-1) ^ k = (1 - 2 * p) ^ n := by
  rw [show 1 - 2 * p = -p + (1 - p) by ring, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [binomialMass_eq, neg_pow]; ring

/-- An even number of successes has mass `(1 + (1 - 2p)ⁿ) / 2`. -/
theorem sum_binomialMass_even (n : ℕ) (p : ℝ) :
    ∑ k ∈ (range (n + 1)).filter Even, binomialMass n k p = (1 + (1 - 2 * p) ^ n) / 2 := by
  have h1 := sum_binomialMass n p
  have h2 := sum_binomialMass_mul_neg_one_pow n p
  rw [Finset.sum_filter]
  have split : ∑ k ∈ range (n + 1), (if Even k then binomialMass n k p else 0) =
      (∑ k ∈ range (n + 1), binomialMass n k p +
        ∑ k ∈ range (n + 1), binomialMass n k p * (-1) ^ k) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.even_or_odd k with h | h
    · rw [if_pos h, h.neg_one_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr h), h.neg_one_pow]; ring
  rw [split, h1, h2]

/-- An odd number of successes has mass `(1 - (1 - 2p)ⁿ) / 2`. -/
theorem sum_binomialMass_odd (n : ℕ) (p : ℝ) :
    ∑ k ∈ (range (n + 1)).filter Odd, binomialMass n k p = (1 - (1 - 2 * p) ^ n) / 2 := by
  have total := sum_binomialMass n p
  rw [← Finset.sum_filter_add_sum_filter_not _ Even, sum_binomialMass_even] at total
  have odd : (range (n + 1)).filter (fun k => ¬Even k) = (range (n + 1)).filter Odd :=
    Finset.filter_congr fun k _ => Nat.not_even_iff_odd
  rw [odd] at total
  linarith

section Count

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

/-- The number of coordinates in an event `A` under iid draws from `w` has the
binomial law with success probability `eventMass w A`. Only `∑ w = 1` is used;
`w` may take negative values. -/
theorem pushMass_card_filter_tensor (w : S → ℝ) (hw : ∑ x, w x = 1) (A : Set S)
    [DecidablePred (· ∈ A)] (k : ℕ) :
    pushMass (fun r : I → S => (univ.filter fun i => r i ∈ A).card) (tensor fun _ : I => w) k =
      binomialMass (Fintype.card I) k (eventMass w A) := by
  classical
  set a := eventMass w A with ha
  have hb : ∑ x, (if x ∈ A then 0 else w x) = 1 - a := by
    rw [← hw, ha, eventMass_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  let F : (I → S) → Finset I := fun r => univ.filter fun i => r i ∈ A
  have inner (T : Finset I) :
      (∑ r : I → S, if F r = T then tensor (fun _ : I => w) r else 0) =
        a ^ T.card * (1 - a) ^ (Fintype.card I - T.card) := by
    have term (r : I → S) : (if F r = T then tensor (fun _ : I => w) r else 0) =
        ∏ i, (if (r i ∈ A ↔ i ∈ T) then w (r i) else 0) := by
      rw [Finset.prod_ite_zero]
      have iff : F r = T ↔ ∀ i ∈ univ, (r i ∈ A ↔ i ∈ T) := by
        simp only [F, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, true_implies]
      by_cases h : F r = T
      · rw [if_pos h, if_pos (iff.mp h)]; simp [tensor]
      · rw [if_neg h, if_neg (fun h' => h (iff.mpr h'))]
    rw [Finset.sum_congr rfl fun r _ => term r,
      ← Fintype.prod_sum (fun (i : I) (x : S) => if (x ∈ A ↔ i ∈ T) then w x else 0)]
    have coord (i : I) : (∑ x, if (x ∈ A ↔ i ∈ T) then w x else 0) =
        if i ∈ T then a else 1 - a := by
      by_cases hi : i ∈ T
      · simp only [hi, iff_true, ite_true]; rw [ha, eventMass_def]
      · simp only [hi, iff_false, ite_false]; rw [← hb]
        exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ A <;> simp [hx]
    rw [Finset.prod_congr rfl fun i _ => coord i, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 2
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
  calc pushMass (fun r : I → S => (F r).card) (tensor fun _ : I => w) k
      = ∑ r : I → S, ∑ T ∈ powersetCard k univ,
          (if F r = T then tensor (fun _ : I => w) r else 0) := by
        unfold pushMass
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_powersetCard]
    _ = ∑ T ∈ powersetCard k univ, a ^ T.card * (1 - a) ^ (Fintype.card I - T.card) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun T _ => inner T
    _ = _ := by
        rw [Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2],
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
          binomialMass_eq, mul_assoc]


end Count


section LowerTail

/-- The binomial lower tail `P(count ≤ k)` as a polynomial in the success
probability: `∑_{j ≤ k} C(n, j) Xʲ (1 - X)ⁿ⁻ʲ`. -/
def binomialLowerCDF (n k : ℕ) : ℝ[X] := ∑ j ∈ range (k + 1), bernsteinPolynomial ℝ n j

theorem eval_binomialLowerCDF (n k : ℕ) (p : ℝ) :
    (binomialLowerCDF n k).eval p = ∑ j ∈ range (k + 1), binomialMass n j p := by
  simp [binomialLowerCDF, binomialMass, Polynomial.eval_finsetSum]

/-- The derivative of the binomial lower tail is `-n` times one Bernstein
basis polynomial of degree `n - 1`. -/
theorem binomialLowerCDF_derivative (n k : ℕ) : (binomialLowerCDF n k).derivative =
    -(n : ℝ[X]) * bernsteinPolynomial ℝ (n - 1) k := by
  induction k with
  | zero => simpa [binomialLowerCDF] using bernsteinPolynomial.derivative_zero ℝ n
  | succ k ih =>
    change (∑ j ∈ range ((k + 1) + 1), bernsteinPolynomial ℝ n j).derivative = _
    rw [sum_range_succ, Polynomial.derivative_add, bernsteinPolynomial.derivative_succ]
    change (binomialLowerCDF n k).derivative + _ = _
    rw [ih]; ring

/-- The binomial lower tail decreases in the success probability on `[0, 1]`. -/
theorem antitoneOn_eval_binomialLowerCDF (n k : ℕ) :
    AntitoneOn (fun p : ℝ => (binomialLowerCDF n k).eval p) (Set.Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (binomialLowerCDF n k).continuous.continuousOn
    (binomialLowerCDF n k).differentiable.differentiableOn
  intro p hp
  have hprob : p ∈ Set.Icc (0 : ℝ) 1 := interior_subset hp
  rw [((binomialLowerCDF n k).hasDerivAt p).deriv, binomialLowerCDF_derivative]
  have massNonneg : 0 ≤ binomialMass (n - 1) k p := binomialMass_nonneg hprob.1 hprob.2 _ _
  change ((-(n : ℝ[X])) * bernsteinPolynomial ℝ (n - 1) k).eval p ≤ 0
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_natCast]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) massNonneg

/-- Mathlib's binomial measure gives the counts below `k` the sum of their
binomial masses, for every `k`. -/
theorem binomial_real_Iio_eq_sum (n k : ℕ) (p : unitInterval) :
    (ProbabilityTheory.binomial n p).real (Set.Iio k) = ∑ j ∈ range k, binomialMass n j p := by
  classical
  rw [← MeasureTheory.integral_indicator_one measurableSet_Iio, ProbabilityTheory.integral_binomial]
  have term (j : ℕ) : ((n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j)) •
      (Set.Iio k).indicator (1 : ℕ → ℝ) j = if j < k then binomialMass n j p else 0 := by
    by_cases hj : j < k <;> simp [hj, binomialMass_eq]
  rw [sum_congr rfl fun j _ => term j, ← sum_filter]
  apply sum_subset
  · intro j hj
    simp only [mem_filter, mem_Iic, mem_range] at hj ⊢
    exact hj.2
  · intro j hj hj'
    simp only [mem_filter, mem_Iic, mem_range, not_and, not_lt] at hj hj'
    exact binomialMass_of_lt (by omega) _

/-- Increasing the success probability decreases the probability of fewer
than `k` successes. -/
theorem binomial_real_Iio_antitone (n k : ℕ) :
    Antitone (fun p : unitInterval => (ProbabilityTheory.binomial n p).real (Set.Iio k)) := by
  cases k with
  | zero =>
    intro p q _
    simp
  | succ j =>
    intro p q pq
    change (ProbabilityTheory.binomial n q).real (Set.Iio (j + 1)) ≤
      (ProbabilityTheory.binomial n p).real (Set.Iio (j + 1))
    rw [binomial_real_Iio_eq_sum, binomial_real_Iio_eq_sum, ← eval_binomialLowerCDF,
      ← eval_binomialLowerCDF]
    exact antitoneOn_eval_binomialLowerCDF n j p.property q.property pq

/-- Increasing the success probability increases the probability of at least
`k` successes. -/
theorem binomial_real_Ici_monotone (n k : ℕ) :
    Monotone (fun p : unitInterval => (ProbabilityTheory.binomial n p).real (Set.Ici k)) := by
  intro p q pq
  change (ProbabilityTheory.binomial n p).real (Set.Ici k) ≤
    (ProbabilityTheory.binomial n q).real (Set.Ici k)
  rw [← Set.compl_Iio, MeasureTheory.measureReal_compl measurableSet_Iio,
    MeasureTheory.measureReal_compl measurableSet_Iio, MeasureTheory.probReal_univ,
    MeasureTheory.probReal_univ]
  exact sub_le_sub_left (binomial_real_Iio_antitone n k pq) _

end LowerTail

section Parity

/-- The fair binomial law conditioned on a count of parity `b`:
`C(n, k) / 2ⁿ⁻¹` on the counts `k` with `k ≡ b (mod 2)`, and zero elsewhere. -/
def parityBinomialMass (n : ℕ) (b : ZMod 2) (k : ℕ) : ℝ :=
  if (k : ZMod 2) = b then (n.choose k : ℝ) / 2 ^ (n - 1) else 0

theorem parityBinomialMass_nonneg (n : ℕ) (b : ZMod 2) (k : ℕ) : 0 ≤ parityBinomialMass n b k := by
  unfold parityBinomialMass; split <;> positivity

theorem parityBinomialMass_pos_iff {n : ℕ} {b : ZMod 2} {k : ℕ} :
    0 < parityBinomialMass n b k ↔ k ≤ n ∧ (k : ZMod 2) = b := by
  unfold parityBinomialMass
  by_cases h : (k : ZMod 2) = b
  · simp only [h, ite_true, and_true]
    constructor
    · intro pos; by_contra hk
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hk)] at pos; simp at pos
    · intro hk; exact div_pos (by exact_mod_cast Nat.choose_pos hk) (by positivity)
  · simp [h]

/-- For `n > 0`, the parity-conditioned law is twice the fair binomial mass on its parity class. -/
theorem parityBinomialMass_eq {n : ℕ} (hn : 0 < n) (b : ZMod 2) (k : ℕ) :
    parityBinomialMass n b k = if (k : ZMod 2) = b then 2 * binomialMass n k (1 / 2) else 0 := by
  unfold parityBinomialMass
  split
  · rw [binomialMass_half]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.succ_sub_one, pow_succ]; field_simp
  · rfl

private theorem parity_class_even (b : ZMod 2) (hb : b = 0) (k : ℕ) :
    (k : ZMod 2) = b ↔ Even k := by
  subst hb; exact ZMod.natCast_eq_zero_iff_even

private theorem parity_class_odd (b : ZMod 2) (hb : b = 1) (k : ℕ) :
    (k : ZMod 2) = b ↔ Odd k := by
  subst hb
  rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (k : ZMod 2) with hx | hx <;> simp [hx]

/-- For `n > 0`, each parity class carries exactly half of the fair binomial
law, so the parity-conditioned law is a probability vector on `0, …, n`. -/
theorem sum_parityBinomialMass {n : ℕ} (hn : 0 < n) (b : ZMod 2) :
    ∑ k ∈ range (n + 1), parityBinomialMass n b k = 1 := by
  have zero : (1 - 2 * (1 / 2 : ℝ)) ^ n = 0 := by
    rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num]; exact zero_pow hn.ne'
  simp only [parityBinomialMass_eq hn, ← Finset.sum_filter, ← Finset.mul_sum]
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) b with rfl | rfl
  · have h := sum_binomialMass_even n (1 / 2)
    rw [zero] at h
    rw [Finset.filter_congr fun k _ => parity_class_even 0 rfl k, h]; norm_num
  · have h := sum_binomialMass_odd n (1 / 2)
    rw [zero] at h
    rw [Finset.filter_congr fun k _ => parity_class_odd 1 rfl k, h]; norm_num

theorem isProbVec_parityBinomialMass {n : ℕ} (hn : 0 < n) (b : ZMod 2) :
    IsProbVec (fun k : Fin (n + 1) => parityBinomialMass n b k) :=
  ⟨fun k => parityBinomialMass_nonneg n b k, by
    rw [Fin.sum_univ_eq_sum_range (fun k => parityBinomialMass n b k)]
    exact sum_parityBinomialMass hn b⟩

/-- The `n`-th forward difference of a polynomial of degree below `n`
vanishes: `∑ₖ (-1)ᵏ C(n, k) P(k) = 0`. -/
theorem sum_choose_mul_neg_one_pow_mul_eval_eq_zero {n : ℕ} {P : ℝ[X]} (hP : P.natDegree < n) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-1) ^ k * P.eval (k : ℝ) = 0 := by
  have h : Δ_[(1 : ℝ)]^[n] P.eval 0 = 0 := by
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP]; rfl
  rw [fwdDiff_iter_eq_sum_shift] at h
  have h' : (-1 : ℝ) ^ n * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-1) ^ k * P.eval (k : ℝ) = 0 := by
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have split : (-1 : ℝ) ^ n = (-1) ^ (n - k) * (-1) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk']
    rw [split, zsmul_eq_mul]
    push_cast
    simp only [zero_add, nsmul_eq_mul, mul_one]
    have sq : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℝ) ^ (n - k) * (-1) ^ k * ((n.choose k : ℝ) * (-1) ^ k * P.eval (k : ℝ))
        = (-1) ^ (n - k) * (n.choose k) * P.eval (k : ℝ) * ((-1) ^ k * (-1) ^ k) := by ring
      _ = _ := by rw [sq, mul_one]
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact absurd h0 (pow_ne_zero _ (by norm_num))
  · exact h0

/-- The two parity-conditioned fair binomial laws give every polynomial of
degree below `n` the same expectation. -/
theorem sum_parityBinomialMass_mul_eval_eq {n : ℕ} {P : ℝ[X]} (hP : P.natDegree < n) :
    ∑ k ∈ range (n + 1), parityBinomialMass n 0 k * P.eval (k : ℝ) =
      ∑ k ∈ range (n + 1), parityBinomialMass n 1 k * P.eval (k : ℝ) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h := sum_choose_mul_neg_one_pow_mul_eval_eq_zero hP
  have term (k : ℕ) : parityBinomialMass n 0 k * P.eval (k : ℝ) -
      parityBinomialMass n 1 k * P.eval (k : ℝ) =
      (2 ^ (n - 1) : ℝ)⁻¹ * ((n.choose k : ℝ) * (-1) ^ k * P.eval (k : ℝ)) := by
    unfold parityBinomialMass
    rcases Nat.even_or_odd k with he | ho
    · have h0 : (k : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).mpr he
      rw [if_pos h0, if_neg (by rw [h0]; decide), he.neg_one_pow]; ring
    · have h1 : (k : ZMod 2) ≠ 0 := fun h0 =>
        (Nat.not_even_iff_odd.mpr ho) ((ZMod.natCast_eq_zero_iff_even).mp h0)
      have h1' : (k : ZMod 2) = 1 := by
        rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (k : ZMod 2) with hx | hx
        · exact absurd hx h1
        · exact hx
      rw [if_neg h1, if_pos h1', ho.neg_one_pow]; ring
  rw [Finset.sum_congr rfl fun k _ => term k, ← Finset.mul_sum, h, mul_zero]

end Parity

end

end NestedRollouts.Foundations.Probability

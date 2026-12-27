module

public import NestedRollouts.Statistics.Estimation.NestedRolloutStatement

@[expose] public section

/-! # The exact pair law of nested Bernoulli assignments

A unit has one uniform rank. Its two indicators are thresholded at the two
round probabilities. The vectors use independent ranks across units. The
static experiment permits interference through the whole assignment. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n k : ℕ}

/-- A static population mean as a function of the current assignment vector. -/
abbrev Response (n : ℕ) := (Fin n → Bool) → ℝ

/-- Couple the two treatment indicators by a single uniform rank. -/
def pairAtom (p q : ℝ) : Bool × Bool → ℝ
  | (true, true) => min p q
  | (true, false) => p - min p q
  | (false, true) => q - min p q
  | (false, false) => 1 - p - q + min p q

/-- Mean response at a single rollout probability. -/
def atMean (f : Response n) (p : ℝ) : ℝ :=
  expectation (tensor (fun _ : Fin n => bernoulliVec p)) f

/-- Variance at a single round under Bernoulli assignment. -/
def atVar (f : Response n) (p : ℝ) : ℝ :=
  variance (tensor (fun _ : Fin n => bernoulliVec p)) f

/-- Product moment for two rounds with independent ranks across units. -/
def pairMoment (f g : Response n) (p q : ℝ) : ℝ :=
  expectation (tensor (fun _ : Fin n => pairAtom p q))
    (fun z => f (fun i => (z i).1) * g (fun i => (z i).2))

/-- Covariance between two response functions measured at different rounds. -/
def pairCov (f g : Response n) (p q : ℝ) : ℝ :=
  pairMoment f g p q - atMean f p * atMean g q

/-- Design variance of the weighted contrast. The deterministic baseline has zero variance. -/
def risk (f : Response n) (p w : Fin k → ℝ) : ℝ :=
  energy (pairCov f f) p w

/-- Polynomial restriction on the mean curve. Individual outcomes may have higher degree. -/
def MeanOrder (d : ℕ) (f : Response n) : Prop :=
  ∃ a : ℕ → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, atMean f t = ∑ i ∈ range (d + 1), a i * t ^ i

/-- The variance bound is imposed at the measured rounds. -/
def RoundCap (v : ℝ) (p : Fin k → ℝ) (f : Response n) : Prop :=
  ∀ i, atVar f (p i) ≤ v

/-- A centered contrast between two assignments multiplied by a statistic
of the remaining units. -/
def probe (h : Response n) : Response (n+2) :=
  fun z => ((if z 0 then (1 : ℝ) else 0) - (if z (Fin.succ 0) then 1 else 0)) *
    h (fun i => z i.succ.succ)

/-- The indicator correlation controls the covariance of arbitrary functions of
the two assignments. This form of Witsenhausen's tensorization theorem bounds
the geometric mean by the arithmetic mean of the two variances. -/
def NestedCorrelation : Prop :=
  ∀ {n : ℕ} (f g : Response n) {p q : ℝ}, 0 < p → p < 1 → 0 < q → q < 1 →
    2 * |pairCov f g p q| ≤ corr p q * (atVar f p + atVar g q)

/-- For any real weights, a common round variance bound gives the
correlation quadratic form as a variance upper bound. -/
def CorrelationBound : Prop :=
  ∀ {n k : ℕ} {p w : Fin k → ℝ} {q v : ℝ} {f : Response n}, Schedule q p → q < 1 →
    RoundCap v p f → risk f p w ≤ v * price p w

end

end NestedRollouts.Statistics.Estimation.NestedRollout

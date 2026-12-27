module

public import NestedRollouts.Statistics.Estimation.NestedLimitStatement
public import NestedRollouts.Statistics.Estimation.NestedPairStatement

@[expose] public section

/-! # A common assignment experiment for all rollout times

In the staggered Bernoulli design of Cortez, Eichhorn and Yu (2022), a unit
retains one uniform rank through all rounds. Its activation time is the first
threshold it crosses, or none if the rank lies above the final cap. Keeping
only these intervals gives an exact finite representation. The design
question motivating the probe comparison is from CausalSmith CSWP-2026-004v2,
§3 (doi:10.5281/zenodo.22882630). -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n k : ℕ}

/-- The intervals between thresholds and the remaining interval above the cap. -/
def activationMass (q : ℝ) (p : Fin k → ℝ) : Option (Fin k) → ℝ
  | none => 1 - q
  | some i => jump p i

/-- Once a unit has entered treatment, it remains treated. -/
def active (i : Fin k) : Option (Fin k) → Bool
  | none => false
  | some j => decide (j ≤ i)

/-- Each unit has its own independent activation time shared by all rounds. -/
def jointLaw (q : ℝ) (p : Fin k → ℝ) (n : ℕ) : (Fin n → Option (Fin k)) → ℝ :=
  tensor fun _ : Fin n => activationMass q p

/-- The observed assignment vector at round `i`. -/
def assignment (i : Fin k) (r : Fin n → Option (Fin k)) : Fin n → Bool :=
  fun a => active i (r a)

/-- Signed contrasts with the observed, deterministic untreated response. -/
def rolloutContrast (f : Response n) (w : Fin k → ℝ) (r : Fin n → Option (Fin k)) : ℝ :=
  ∑ i, w i * (f (assignment i r) - f (fun _ => false))

/-- A single probability vector realizes the complete nested assignment history.
Its one-round and two-round laws are the specified products and its contrast
variance equals the covariance expression for every static response and weight. -/
def JointRolloutLaw : Prop :=
  ∀ {n k : ℕ} {q : ℝ} {p : Fin k → ℝ}, Schedule q p → q ≤ 1 →
    IsProbVec (jointLaw q p n) ∧
    (∀ r : Fin n → Option (Fin k), ∀ a, Monotone fun i => assignment i r a) ∧
    (∀ i, pushMass (assignment i) (jointLaw q p n) =
      tensor (fun _ : Fin n => bernoulliVec (p i))) ∧
    (∀ i j, pushMass (fun r a => (assignment i r a, assignment j r a)) (jointLaw q p n) =
      tensor (fun _ : Fin n => pairAtom (p i) (p j))) ∧
    ∀ (f : Response n) (w : Fin k → ℝ),
      variance (jointLaw q p n) (rolloutContrast f w) = risk f p w

/-- Polynomial restrictions on the mean alone and exact moment weights make
the measured contrast unbiased for the all-treated minus untreated mean. -/
def RolloutUnbiased : Prop :=
  ∀ {n k d : ℕ} {q : ℝ} {p w : Fin k → ℝ} {f : Response n},
    Schedule q p → q ≤ 1 → MeanOrder d f → ExactWeights d p w →
    expectation (jointLaw q p n) (rolloutContrast f w) = atMean f 1 - atMean f 0

/-- The risk of a two-unit probe dominates the bridge energy modulated by
the means of its remaining statistic. There is no restriction on its values. -/
def ProbeEnergy : Prop :=
  ∀ {n k : ℕ} {p : Fin k → ℝ} {q : ℝ}, Schedule q p → q < 1 →
    ∀ (h : Response n) (w : Fin k → ℝ),
      2 * energy bridge p (fun i => w i * atMean h (p i)) ≤ risk (probe h) p w

end

end NestedRollouts.Statistics.Estimation.NestedRollout

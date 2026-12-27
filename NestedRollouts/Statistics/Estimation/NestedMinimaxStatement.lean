module

public import NestedRollouts.Statistics.Estimation.NestedPairStatement

@[expose] public section

/-! # Large-population minimax claims for nested assignment

The lower class requires a zero mean at every rate and a common variance bound
everywhere. The upper class only constrains variance at the measured rates
and permits arbitrary polynomial means of the stated degree. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {k : ℕ}

/-- A small class used for necessary conditions. -/
def ZeroBudget (n : ℕ) (p w : Fin k → ℝ) (C : ℝ) : Prop :=
  ∀ f : Response n, (∀ t ∈ Set.Icc (0 : ℝ) 1, atMean f t = 0) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, atVar f t ≤ 1) → risk f p w ≤ C

/-- Full static response class with a variance bound at the measured rates. -/
def RoundBudget (n d : ℕ) (p w : Fin k → ℝ) (C : ℝ) : Prop :=
  ∀ f : Response n, MeanOrder d f → RoundCap 1 p f → risk f p w ≤ C

/-- The budget can be approached at arbitrarily large population sizes.
Both estimators and measurement rates may vary with the size. -/
def Approachable (d k : ℕ) (q C : ℝ) : Prop :=
  ∀ ε > 0, ∀ m : ℕ, ∃ n ≥ m, ∃ p w : Fin k → ℝ, Schedule q p ∧
    ExactWeights d p w ∧ ZeroBudget n p w (C + ε)

/-- The same lower-class feasibility question on a fixed schedule. -/
def ApproachableOn (d : ℕ) (p : Fin k → ℝ) (C : ℝ) : Prop :=
  ∀ ε > 0, ∀ m : ℕ, ∃ n ≥ m, ∃ w : Fin k → ℝ, ExactWeights d p w ∧
    ZeroBudget n p w (C + ε)

/-- A budget approachable by moving schedules against the smaller response
class is equivalent to a single design working for every population against
the larger class, with an exact correlation certificate. -/
def NestedMinimax : Prop :=
  ∀ {d k : ℕ} {q C : ℝ}, 0 < q → q < 1 →
    (Approachable d k q C ↔ ∃ p w : Fin k → ℝ, Schedule q p ∧ ExactWeights d p w ∧
      price p w ≤ C ∧ ∀ n, RoundBudget n d p w C)

/-- The exact threshold also holds with the measurement schedule fixed and
the weights permitted to vary with population size. -/
def NestedGridMinimax : Prop :=
  ∀ {d k : ℕ} {q C : ℝ} {p : Fin k → ℝ}, Schedule q p → q < 1 →
    (ApproachableOn d p C ↔ ∃ w : Fin k → ℝ, ExactWeights d p w ∧
      price p w ≤ C ∧ ∀ n, RoundBudget n d p w C)

/-- Even without optimizing the weights, the correlation bound is the
sharp simultaneous bound against zero-mean responses over all populations. -/
def FixedSharp : Prop :=
  ∀ {k : ℕ} {q C : ℝ} {p w : Fin k → ℝ}, Schedule q p → q < 1 →
    ((∀ n, ZeroBudget n p w C) ↔ price p w ≤ C)

end

end NestedRollouts.Statistics.Estimation.NestedRollout

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import NestedRollouts.Statistics.Estimation.Examples.NestedSeparation
public import NestedRollouts.Statistics.Estimation.Examples.NestedUniform
public import NestedRollouts.Statistics.Estimation.NestedAdditive
public import NestedRollouts.Statistics.Estimation.NestedConvex
public import NestedRollouts.Statistics.Estimation.NestedCorrelation
public import NestedRollouts.Statistics.Estimation.NestedDominance
public import NestedRollouts.Statistics.Estimation.NestedGap
public import NestedRollouts.Statistics.Estimation.NestedJointContrast
public import NestedRollouts.Statistics.Estimation.NestedLinear
public import NestedRollouts.Statistics.Estimation.NestedLinearTerminal
public import NestedRollouts.Statistics.Estimation.NestedMinimax
public import NestedRollouts.Statistics.Estimation.NestedOptimal
public import NestedRollouts.Statistics.Estimation.NestedTransfer

/-! # Solutions: worst-case variance and optimal measurement rates in nested Bernoulli rollouts

All definitions match `Challenge.lean` identically. Every theorem bridges directly to the
standalone `NestedRollouts.Statistics.Estimation` development. -/

@[expose] public section

noncomputable section

namespace NestedRollouts.Main

open Finset

/-! ## Shared definitions (matching Challenge.lean) -/

/-- Finite probability vector on `α`. -/
def IsProbVec {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Finite expectation `∑ a, w a * f a`. -/
def expectation {α : Type*} [Fintype α] (w f : α → ℝ) : ℝ :=
  ∑ a, w a * f a

/-- Finite variance `∑ a, w a * (f a - E[f])²`. -/
def variance {α : Type*} [Fintype α] (w f : α → ℝ) : ℝ :=
  expectation w fun a => (f a - expectation w f) ^ 2

/-- Bernoulli probability vector on `Bool` with parameter `p`. -/
def bernoulliVec (p : ℝ) : Bool → ℝ :=
  fun b => if b then p else 1 - p

/-- Independent product of coordinate laws `p i`. -/
def tensor {ι : Type*} {V : ι → Type*} [Fintype ι] (p : (i : ι) → V i → ℝ)
    (r : ∀ i, V i) : ℝ :=
  ∏ i, p i (r i)

/-- Pushforward of finite masses `p` along `f`. -/
def pushMass {X A : Type*} [Fintype X] [DecidableEq A] (f : X → A) (p : X → ℝ) (a : A) : ℝ :=
  ∑ i, if f i = a then p i else 0

/-- Strictly increasing positive rollout probabilities ending at cap `q`. -/
def Schedule {k : ℕ} (q : ℝ) (p : Fin k → ℝ) : Prop :=
  StrictMono p ∧ (∀ i, 0 < p i ∧ p i ≤ q) ∧ ∃ i, p i = q

/-- Polynomial-exactness moment equations `∑ i, w i * (p i)^j = 1` for `1 ≤ j ≤ d`. -/
def ExactWeights {k : ℕ} (d : ℕ) (p w : Fin k → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ d → ∑ i, w i * (p i) ^ j = 1

/-- Brownian-bridge covariance `min p q - p * q` of two shared-rank indicators. -/
def bridge (p q : ℝ) : ℝ := min p q - p * q

/-- Indicator correlation `bridge p q / (√(p(1-p)) √(q(1-q)))`. -/
def corr (p q : ℝ) : ℝ :=
  bridge p q / (Real.sqrt (p * (1 - p)) * Real.sqrt (q * (1 - q)))

/-- Quadratic form `∑ i, ∑ j, w i * w j * K (p i) (p j)`. -/
def energy {k : ℕ} (K : ℝ → ℝ → ℝ) (p w : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * K (p i) (p j)

/-- Limiting correlation price `|w|ᵀ R_p |w|`. -/
def price {k : ℕ} (p w : Fin k → ℝ) : ℝ :=
  energy corr p (fun i => |w i|)

/-- Shifted Chebyshev–Lobatto positive rates `q (1 - cos(i π / k)) / 2` (`i = 1, …, k`). -/
def lobatto (k : ℕ) (q : ℝ) (i : Fin k) : ℝ :=
  q * (1 - Real.cos (Real.pi * ((i.val : ℝ) + 1) / k)) / 2

/-- Static population response as a function of the binary treatment vector. -/
abbrev Response (n : ℕ) := (Fin n → Bool) → ℝ

/-- Coupled one-unit pair law for nested thresholds `p` and `q`. -/
def pairAtom (p q : ℝ) : Bool × Bool → ℝ
  | (true, true) => min p q
  | (true, false) => p - min p q
  | (false, true) => q - min p q
  | (false, false) => 1 - p - q + min p q

/-- Mean response `m_f(p)` under i.i.d. `Bernoulli(p)` assignment. -/
def atMean {n : ℕ} (f : Response n) (p : ℝ) : ℝ :=
  expectation (tensor (fun _ : Fin n => bernoulliVec p)) f

/-- Variance `v_f(p)` under i.i.d. `Bernoulli(p)` assignment. -/
def atVar {n : ℕ} (f : Response n) (p : ℝ) : ℝ :=
  variance (tensor (fun _ : Fin n => bernoulliVec p)) f

/-- Coupled two-round covariance `Cov(f(Z(p)), g(Z(q)))`. -/
def pairCov {n : ℕ} (f g : Response n) (p q : ℝ) : ℝ :=
  expectation (tensor (fun _ : Fin n => pairAtom p q))
    (fun z => f (fun i => (z i).1) * g (fun i => (z i).2)) - atMean f p * atMean g q

/-- Design variance `Var(T_{p,w})` expanded via pairwise covariances. -/
def risk {n k : ℕ} (f : Response n) (p w : Fin k → ℝ) : ℝ :=
  energy (pairCov f f) p w

/-- Mean curve is a polynomial of degree at most `d` on `[0, 1]`. -/
def MeanOrder {n : ℕ} (d : ℕ) (f : Response n) : Prop :=
  ∃ a : ℕ → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, atMean f t = ∑ i ∈ range (d + 1), a i * t ^ i

/-- Variance bounded by `v` at every measured round `p i`. -/
def RoundCap {n k : ℕ} (v : ℝ) (p : Fin k → ℝ) (f : Response n) : Prop :=
  ∀ i, atVar f (p i) ≤ v

/-- Single-unit activation-time probabilities (`none` = never treated before cap `q`). -/
def activationMass {k : ℕ} (q : ℝ) (p : Fin k → ℝ) : Option (Fin k) → ℝ
  | none => 1 - q
  | some i => p i - if _h : 0 < i.val then p ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0

/-- Independent joint law of unit activation times across `n` units. -/
def jointLaw {k : ℕ} (q : ℝ) (p : Fin k → ℝ) (n : ℕ) : (Fin n → Option (Fin k)) → ℝ :=
  tensor fun _ : Fin n => activationMass q p

/-- Treatment vector at round `i` induced by activation times `r`. -/
def assignment {n k : ℕ} (i : Fin k) (r : Fin n → Option (Fin k)) : Fin n → Bool :=
  fun a => match r a with | none => false | some j => decide (j ≤ i)

/-- Measured linear rollout contrast `∑ i, w_i (f(Z(p_i)) - f(0))`. -/
def rolloutContrast {n k : ℕ} (f : Response n) (w : Fin k → ℝ)
    (r : Fin n → Option (Fin k)) : ℝ :=
  ∑ i, w i * (f (assignment i r) - f (fun _ => false))

/-- Upper bound `C` against zero-mean responses with variance `≤ 1` on `[0, 1]`. -/
def ZeroBudget {k : ℕ} (n : ℕ) (p w : Fin k → ℝ) (C : ℝ) : Prop :=
  ∀ f : Response n, (∀ t ∈ Set.Icc (0 : ℝ) 1, atMean f t = 0) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, atVar f t ≤ 1) → risk f p w ≤ C

/-- Upper bound `C` against mean-degree-`d` responses with variance `≤ 1` at measured rounds. -/
def RoundBudget {k : ℕ} (n d : ℕ) (p w : Fin k → ℝ) (C : ℝ) : Prop :=
  ∀ f : Response n, MeanOrder d f → RoundCap 1 p f → risk f p w ≤ C

/-- `C` is approachable along arbitrarily large `n` by moving `k`-round designs against `Z_n`. -/
def Approachable (d k : ℕ) (q C : ℝ) : Prop :=
  ∀ ε > 0, ∀ m : ℕ, ∃ n ≥ m, ∃ p w : Fin k → ℝ, Schedule q p ∧
    ExactWeights d p w ∧ ZeroBudget n p w (C + ε)

/-- `C` is approachable along arbitrarily large `n` on a fixed schedule `p` against `Z_n`. -/
def ApproachableOn {k : ℕ} (d : ℕ) (p : Fin k → ℝ) (C : ℝ) : Prop :=
  ∀ ε > 0, ∀ m : ℕ, ∃ n ≥ m, ∃ w : Fin k → ℝ, ExactWeights d p w ∧
    ZeroBudget n p w (C + ε)

/-- Witness in `Z_n` forcing estimator variance strictly above `C`. -/
def Above {k : ℕ} (n : ℕ) (p w : Fin k → ℝ) (C : ℝ) : Prop :=
  ∃ f : Response n, (∀ t ∈ Set.Icc (0 : ℝ) 1, atMean f t = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, atVar f t ≤ 1) ∧ C < risk f p w

/-- Attained limiting optimum over schedule set `S` with all-`n` upper and eventual lower bounds. -/
def Optimal {k : ℕ} (d : ℕ) (q : ℝ) (S : Set (Fin k → ℝ)) (p w : Fin k → ℝ) : Prop :=
  p ∈ S ∧ Schedule q p ∧ ExactWeights d p w ∧
    (∀ n, RoundBudget n d p w (price p w)) ∧
    (∀ t ∈ S, Schedule q t → ∀ u, ExactWeights d t u → price p w ≤ price t u) ∧
    ∀ C < price p w, ∃ m : ℕ, ∀ n ≥ m,
      ∀ t ∈ S, Schedule q t → ∀ u, ExactWeights d t u → Above n t u C

/-- One fixed `l`-round rule beats every `k`-round rule in `S` on `Z_n` for all large `n`. -/
def StrictGap {k : ℕ} (d : ℕ) (q : ℝ) (S : Set (Fin k → ℝ)) (l : ℕ) : Prop :=
  ∃ (p w : Fin l → ℝ) (C : ℝ), Schedule q p ∧ ExactWeights d p w ∧ price p w < C ∧
    (∀ n, RoundBudget n d p w (price p w)) ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S, Schedule q t → ∀ u, ExactWeights d t u → Above n t u C

/-- Additive response `a + ∑ i, b_i z_i`. -/
def additiveResponse {n : ℕ} (a : ℝ) (b : Fin n → ℝ) : Response n :=
  fun z => a + ∑ i, if z i then b i else 0

/-- Variance at most `1` throughout `[0, q]`. -/
def ThroughCap {n : ℕ} (q : ℝ) (f : Response n) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) q, atVar f t ≤ 1

/-- Additive minimax risk under a unit variance cap on [0,q], `((1 - q) / q) / (t_* (1 - t_*))` with `t_* = min q (1/2)`. -/
def additiveValue (q : ℝ) : ℝ :=
  ((1 - q) / q) / (min q (1 / 2) * (1 - min q (1 / 2)))

/-- Direct two-round variance under independent coupled threshold pairs. -/
def twoPointRisk {n : ℕ} (f : Response n) (p w : Fin 2 → ℝ) : ℝ :=
  variance (tensor (fun _ : Fin n => pairAtom (p 0) (p 1)))
    (fun z => w 0 * f (fun i => (z i).1) + w 1 * f (fun i => (z i).2) -
      (w 0 + w 1) * f (fun _ => false))

/-! ## Bridge to NestedRollouts.Statistics.Estimation -/

section Bridge

private theorem pairAtom_eq_lib (p q : ℝ) :
    pairAtom p q = NestedRollouts.Statistics.Estimation.NestedRollout.pairAtom p q := by
  funext ⟨a, b⟩; cases a <;> cases b <;> rfl

private theorem pairCov_eq_lib {n : ℕ} (f g : Response n) (p q : ℝ) :
    pairCov f g p q = NestedRollouts.Statistics.Estimation.NestedRollout.pairCov f g p q := by
  unfold pairCov NestedRollouts.Statistics.Estimation.NestedRollout.pairCov
    NestedRollouts.Statistics.Estimation.NestedRollout.pairMoment
  rw [pairAtom_eq_lib]
  rfl

private theorem risk_eq_lib {n k : ℕ} (f : Response n) (p w : Fin k → ℝ) :
    risk f p w = NestedRollouts.Statistics.Estimation.NestedRollout.risk f p w := by
  unfold risk NestedRollouts.Statistics.Estimation.NestedRollout.risk
    energy NestedRollouts.Statistics.Estimation.NestedRollout.energy
  simp_rw [pairCov_eq_lib]

private theorem twoPointRisk_eq_lib {n : ℕ} (f : Response n) (p w : Fin 2 → ℝ) :
    twoPointRisk f p w = NestedRollouts.Statistics.Estimation.Examples.twoPointRisk f p w := by
  unfold twoPointRisk NestedRollouts.Statistics.Estimation.Examples.twoPointRisk
    NestedRollouts.Statistics.Estimation.Examples.twoPointValue
  rw [pairAtom_eq_lib]
  rfl

private theorem activationMass_eq_lib {k : ℕ} (q : ℝ) (p : Fin k → ℝ) :
    activationMass q p = NestedRollouts.Statistics.Estimation.NestedRollout.activationMass q p := by
  funext o; cases o <;> rfl

private theorem jointLaw_eq_lib {k : ℕ} (q : ℝ) (p : Fin k → ℝ) (n : ℕ) :
    jointLaw q p n = NestedRollouts.Statistics.Estimation.NestedRollout.jointLaw q p n := by
  unfold jointLaw NestedRollouts.Statistics.Estimation.NestedRollout.jointLaw
  rw [activationMass_eq_lib]
  rfl

private theorem assignment_eq_lib {n k : ℕ} (i : Fin k) (r : Fin n → Option (Fin k)) :
    assignment i r = NestedRollouts.Statistics.Estimation.NestedRollout.assignment i r := by
  funext a; unfold assignment NestedRollouts.Statistics.Estimation.NestedRollout.assignment
  cases r a <;> rfl

private theorem rolloutContrast_eq_lib {n k : ℕ} (f : Response n) (w : Fin k → ℝ) :
    rolloutContrast f w = NestedRollouts.Statistics.Estimation.NestedRollout.rolloutContrast f w := by
  funext r
  unfold rolloutContrast NestedRollouts.Statistics.Estimation.NestedRollout.rolloutContrast
  simp_rw [assignment_eq_lib]

private theorem ZeroBudget_iff_lib {k : ℕ} (n : ℕ) (p w : Fin k → ℝ) (C : ℝ) :
    ZeroBudget n p w C ↔ NestedRollouts.Statistics.Estimation.NestedRollout.ZeroBudget n p w C := by
  unfold ZeroBudget NestedRollouts.Statistics.Estimation.NestedRollout.ZeroBudget
  simp_rw [risk_eq_lib]
  rfl

private theorem RoundBudget_iff_lib {k : ℕ} (n d : ℕ) (p w : Fin k → ℝ) (C : ℝ) :
    RoundBudget n d p w C ↔
      NestedRollouts.Statistics.Estimation.NestedRollout.RoundBudget n d p w C := by
  unfold RoundBudget NestedRollouts.Statistics.Estimation.NestedRollout.RoundBudget
  simp_rw [risk_eq_lib]
  rfl

private theorem Approachable_iff_lib (d k : ℕ) (q C : ℝ) :
    Approachable d k q C ↔
      NestedRollouts.Statistics.Estimation.NestedRollout.Approachable d k q C := by
  unfold Approachable NestedRollouts.Statistics.Estimation.NestedRollout.Approachable
  simp_rw [ZeroBudget_iff_lib]
  rfl

private theorem ApproachableOn_iff_lib {k : ℕ} (d : ℕ) (p : Fin k → ℝ) (C : ℝ) :
    ApproachableOn d p C ↔
      NestedRollouts.Statistics.Estimation.NestedRollout.ApproachableOn d p C := by
  unfold ApproachableOn NestedRollouts.Statistics.Estimation.NestedRollout.ApproachableOn
  simp_rw [ZeroBudget_iff_lib]
  rfl

private theorem Above_iff_lib {k : ℕ} (n : ℕ) (p w : Fin k → ℝ) (C : ℝ) :
    Above n p w C ↔ NestedRollouts.Statistics.Estimation.NestedRollout.Above n p w C := by
  unfold Above NestedRollouts.Statistics.Estimation.NestedRollout.Above
  simp_rw [risk_eq_lib]
  rfl

private theorem Optimal_iff_lib {k : ℕ} (d : ℕ) (q : ℝ) (S : Set (Fin k → ℝ)) (p w : Fin k → ℝ) :
    Optimal d q S p w ↔ NestedRollouts.Statistics.Estimation.NestedRollout.Optimal d q S p w := by
  unfold Optimal NestedRollouts.Statistics.Estimation.NestedRollout.Optimal
  simp_rw [RoundBudget_iff_lib, Above_iff_lib]
  rfl

private theorem StrictGap_iff_lib {k : ℕ} (d : ℕ) (q : ℝ) (S : Set (Fin k → ℝ)) (l : ℕ) :
    StrictGap d q S l ↔ NestedRollouts.Statistics.Estimation.NestedRollout.StrictGap d q S l := by
  unfold StrictGap NestedRollouts.Statistics.Estimation.NestedRollout.StrictGap
  simp_rw [RoundBudget_iff_lib, Above_iff_lib]
  rfl

end Bridge

/-! ## Principal theorem proofs -/

section Proofs

/-- Exact finite nested rollout law, marginals, variance, and unbiasedness (Eq. (1) and Section 2.1). -/
theorem joint_rollout_law :
    (∀ {n k : ℕ} {q : ℝ} {p : Fin k → ℝ}, Schedule q p → q ≤ 1 →
      IsProbVec (jointLaw q p n) ∧
      (∀ r : Fin n → Option (Fin k), ∀ a, Monotone fun i => assignment i r a) ∧
      (∀ i, pushMass (assignment i) (jointLaw q p n) =
        tensor (fun _ : Fin n => bernoulliVec (p i))) ∧
      (∀ i j, pushMass (fun r a => (assignment i r a, assignment j r a)) (jointLaw q p n) =
        tensor (fun _ : Fin n => pairAtom (p i) (p j))) ∧
      ∀ (f : Response n) (w : Fin k → ℝ),
        variance (jointLaw q p n) (rolloutContrast f w) = risk f p w) ∧
    (∀ {n k d : ℕ} {q : ℝ} {p w : Fin k → ℝ} {f : Response n},
      Schedule q p → q ≤ 1 → MeanOrder d f → ExactWeights d p w →
      expectation (jointLaw q p n) (rolloutContrast f w) = atMean f 1 - atMean f 0 ∧
      expectation (jointLaw q p n) (rolloutContrast f w) =
        f (fun _ => true) - f (fun _ => false)) := by
  refine ⟨?_, ?_⟩
  · intro n k q p hp hq
    simp only [jointLaw_eq_lib, assignment_eq_lib, rolloutContrast_eq_lib, risk_eq_lib,
      pairAtom_eq_lib]
    exact NestedRollouts.Statistics.Estimation.NestedRollout.jointRolloutLaw hp hq
  · intro n k d q p w f hp hq hf hw
    simp only [jointLaw_eq_lib, rolloutContrast_eq_lib]
    exact ⟨NestedRollouts.Statistics.Estimation.NestedRollout.rolloutUnbiased hp hq hf hw,
      NestedRollouts.Statistics.Estimation.NestedRollout.rolloutContrast_endpoints hp hq hf hw⟩

/-- Tensorized indicator correlation bound and price upper bound (Lemma 3). -/
theorem tensorized_correlation :
    (∀ {n : ℕ} (f g : Response n) {p q : ℝ}, 0 < p → p < 1 → 0 < q → q < 1 →
      2 * |pairCov f g p q| ≤ corr p q * (atVar f p + atVar g q)) ∧
    (∀ {n k : ℕ} {p w : Fin k → ℝ} {q v : ℝ} {f : Response n}, Schedule q p → q < 1 →
      RoundCap v p f → risk f p w ≤ v * price p w) := by
  refine ⟨?_, ?_⟩
  · intro n f g p q hp0 hp1 hq0 hq1
    rw [pairCov_eq_lib]
    exact NestedRollouts.Statistics.Estimation.NestedRollout.nestedCorrelation f g hp0 hp1 hq0 hq1
  · intro n k p w q v f hp hq hcap
    rw [risk_eq_lib]
    exact NestedRollouts.Statistics.Estimation.NestedRollout.correlationBound hp hq hcap

/-- Limiting design criterion — threshold equivalences (Theorem 1). -/
theorem limiting_design_criterion :
    (∀ {k : ℕ} {q C : ℝ} {p w : Fin k → ℝ}, Schedule q p → q < 1 →
      ((∀ n, ZeroBudget n p w C) ↔ price p w ≤ C)) ∧
    (∀ {d k : ℕ} {q C : ℝ} {p : Fin k → ℝ}, Schedule q p → q < 1 →
      (ApproachableOn d p C ↔ ∃ w : Fin k → ℝ, ExactWeights d p w ∧
        price p w ≤ C ∧ ∀ n, RoundBudget n d p w C)) ∧
    (∀ {d k : ℕ} {q C : ℝ}, 0 < q → q < 1 →
      (Approachable d k q C ↔ ∃ p w : Fin k → ℝ, Schedule q p ∧ ExactWeights d p w ∧
        price p w ≤ C ∧ ∀ n, RoundBudget n d p w C)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k q C p w hp hq
    simp only [ZeroBudget_iff_lib]
    exact NestedRollouts.Statistics.Estimation.NestedRollout.fixedSharp hp hq
  · intro d k q C p hp hq
    simp only [ApproachableOn_iff_lib, RoundBudget_iff_lib]
    exact NestedRollouts.Statistics.Estimation.NestedRollout.nestedGridMinimax hp hq
  · intro d k q C hq0 hq1
    simp only [Approachable_iff_lib, RoundBudget_iff_lib]
    exact NestedRollouts.Statistics.Estimation.NestedRollout.nestedMinimax hq0 hq1

/-- Limiting design criterion — attainment and uniform lower witnesses (Theorem 1). -/
theorem limiting_optimum_attained :
    (∀ {d k : ℕ} {q : ℝ} {p : Fin k → ℝ}, d ≤ k → Schedule q p → q < 1 →
      ∃ w, Optimal d q {p} p w) ∧
    (∀ {d k : ℕ} {q : ℝ}, 1 ≤ k → d ≤ k → 0 < q → q < 1 →
      ∃ p w : Fin k → ℝ, Optimal d q Set.univ p w) := by
  refine ⟨?_, ?_⟩
  · intro d k q p hdk hp hq
    simp only [Optimal_iff_lib]
    exact NestedRollouts.Statistics.Estimation.NestedRollout.optimalGrid hdk hp hq
  · intro d k q hk hdk hq0 hq1
    simp only [Optimal_iff_lib]
    exact NestedRollouts.Statistics.Estimation.NestedRollout.optimalRollout hk hdk hq0 hq1

/-- When the shifted grid loses (Theorem 2). -/
theorem shifted_lobatto_suboptimal :
    ∀ {d k : ℕ} {q : ℝ}, 1 ≤ d → 2 * d ≤ k → 0 < q → q < 1 → (2 ≤ d ∨ 1 / 2 < q) →
      (∀ w, ExactWeights d (lobatto k q) w →
        ∃ t u : Fin k → ℝ, Schedule q t ∧ ExactWeights d t u ∧
          price t u < price (lobatto k q) w) ∧
      StrictGap d q {lobatto k q} k := by
  intro d k q hd hdk hq0 hq1 hreg
  refine ⟨NestedRollouts.Statistics.Estimation.NestedRollout.lobattoImprovement hd hdk hq0 hq1 hreg,
    ?_⟩
  rw [StrictGap_iff_lib]
  exact NestedRollouts.Statistics.Estimation.NestedRollout.lobattoGap hd hdk hq0 hq1 hreg

/-- Four units suffice (Theorem 4). -/
theorem four_unit_uniform_separation :
    ∀ n : ℕ,
      let grid := lobatto 2 (12 / 23)
      let other := ![(1 : ℝ) / 2, 12 / 23]
      let rule := ![(1 : ℝ) / 46, 91 / 48]
      Schedule (12 / 23) grid ∧ Schedule (12 / 23) other ∧ ExactWeights 1 other rule ∧
      (∀ g : Response (n + 4), RoundCap (121269 / 800) other g →
        twoPointRisk g other rule ≤ 69608 / 125) ∧
      (∃ f : Response (n + 4), MeanOrder 1 f ∧ (∀ t, atMean f t = 0) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, atVar f t ≤ 121269 / 800) ∧
        ∀ w, ExactWeights 1 grid w → 1767491 / 3174 ≤ twoPointRisk f grid w) ∧
      (69608 : ℝ) / 125 < 1767491 / 3174 := by
  intro n
  simp only [twoPointRisk_eq_lib]
  exact NestedRollouts.Statistics.Estimation.Examples.uniformSeparation n

/-- Measured-rate separation on three units (Example 5). -/
theorem three_unit_measured_separation :
    ∀ n : ℕ,
      let grid := lobatto 2 (4 / 5)
      let other := ![(16 : ℝ) / 25, 4 / 5]
      let rule := ![(5 : ℝ) / 16, 1]
      Schedule (4 / 5) grid ∧ Schedule (4 / 5) other ∧ ExactWeights 1 other rule ∧
      (∀ g : Response (n + 3), RoundCap (136 / 125) other g →
        twoPointRisk g other rule ≤ 19771 / 12000) ∧
      (∃ f : Response (n + 3), MeanOrder 1 f ∧ RoundCap (136 / 125) grid f ∧
        ∀ w, ExactWeights 1 grid w → 953 / 570 ≤ twoPointRisk f grid w) ∧
      (19771 : ℝ) / 12000 < 953 / 570 := by
  intro n
  simp only [twoPointRisk_eq_lib]
  exact NestedRollouts.Statistics.Estimation.Examples.twoPointSeparation n

/-- Strict gain from an extra round and full activity of optimizers when `d ≥ 2` or `q > 1/2` (Theorem 8). -/
theorem more_measurements_strict_gain :
    (∀ {k d : ℕ} {q : ℝ}, 1 ≤ d → d ≤ k → 0 < q → q < 1 → (2 ≤ d ∨ 1 / 2 < q) →
      StrictGap d q (Set.univ : Set (Fin k → ℝ)) (k + 1)) ∧
    (∀ {k d : ℕ} {q : ℝ} {p w : Fin k → ℝ}, 1 ≤ d → 2 ≤ k → 0 < q → q < 1 →
      (2 ≤ d ∨ 1 / 2 < q) → Optimal d q Set.univ p w → ∀ i, w i ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro k d q hd hdk hq0 hq1 hreg
    rw [StrictGap_iff_lib]
    exact NestedRollouts.Statistics.Estimation.NestedRollout.moreMeasurements hd hdk hq0 hq1 hreg
  · intro k d q p w hd hk hq0 hq1 hreg hopt
    rw [Optimal_iff_lib] at hopt
    exact NestedRollouts.Statistics.Estimation.NestedRollout.allRoundsActive hd hk hq0 hq1 hreg hopt

/-- Additivity and low caps (Proposition 9). -/
theorem linear_and_additive_regime :
    (∀ {n k : ℕ} {q : ℝ} {p : Fin k → ℝ}, 1 ≤ n → Schedule q p → q < 1 →
      (∃ w, ExactWeights 1 p w ∧ (∀ i, p i < q → w i = 0) ∧
        ∀ (a : ℝ) (b : Fin n → ℝ), ThroughCap q (additiveResponse a b) →
          risk (additiveResponse a b) p w ≤ additiveValue q) ∧
      ∃ (a : ℝ) (b : Fin n → ℝ), MeanOrder 1 (additiveResponse a b) ∧
        ThroughCap q (additiveResponse a b) ∧
        ∀ u, ExactWeights 1 p u → additiveValue q ≤ risk (additiveResponse a b) p u) ∧
    (∀ {n k : ℕ} {q : ℝ} {p : Fin k → ℝ}, 1 ≤ n → Schedule q p → q ≤ 1 / 2 →
      (∃ w, ExactWeights 1 p w ∧ (∀ i, p i < q → w i = 0) ∧
        ∀ f : Response n, RoundCap 1 p f → risk f p w ≤ 1 / q ^ 2) ∧
      ∃ f : Response n, MeanOrder 1 f ∧ ThroughCap q f ∧
        ∀ u, ExactWeights 1 p u → 1 / q ^ 2 ≤ risk f p u) ∧
    (∀ {k : ℕ} {q : ℝ} {p : Fin k → ℝ}, Schedule q p → q < 1 →
      (∃ w : Fin k → ℝ, ExactWeights 1 p w ∧ ∀ i, p i < q → w i = 0) ∧
      ∀ w : Fin k → ℝ, ExactWeights 1 p w → (∀ i, p i < q → w i = 0) → price p w = 1 / q ^ 2) ∧
    (∀ {k : ℕ} {q : ℝ}, 2 ≤ k → 1 / 2 < q → q < 1 →
      ∃ p w : Fin k → ℝ, Schedule q p ∧ ExactWeights 1 p w ∧ (∀ i, 0 ≤ w i) ∧
        (∃ i, p i = 1 / 2 ∧ 0 < w i) ∧ price p w < 1 / q ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k q p hn hp hq
    simp only [risk_eq_lib]
    exact NestedRollouts.Statistics.Estimation.NestedRollout.additiveOptimal hn hp hq
  · intro n k q p hn hp hq
    simp only [risk_eq_lib]
    exact NestedRollouts.Statistics.Estimation.NestedRollout.lowCapFinite hn hp hq
  · exact NestedRollouts.Statistics.Estimation.NestedRollout.terminalPrice
  · exact NestedRollouts.Statistics.Estimation.NestedRollout.earlierImprovement

/-- Fixed-grid convex quadratic program (Section 6). -/
theorem fixed_grid_convex_qp :
    ∀ {k : ℕ} {q : ℝ} {p : Fin k → ℝ}, Schedule q p → q < 1 →
      (∀ (u v : Fin k → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        energy corr p (fun i => a * u i + b * v i) ≤
          a * energy corr p u + b * energy corr p v) ∧
      ∀ w, IsLeast {c : ℝ | ∃ h : Fin k → ℝ, (∀ i, w i ≤ h i ∧ -w i ≤ h i) ∧
        energy corr p h = c} (price p w) :=
  NestedRollouts.Statistics.Estimation.NestedRollout.fixedQuadratic

end Proofs

end NestedRollouts.Main

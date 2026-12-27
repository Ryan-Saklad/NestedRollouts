module

public import NestedRollouts.Statistics.Estimation.NestedMinimaxStatement
public import NestedRollouts.Statistics.Estimation.NestedJoint
public import NestedRollouts.Statistics.Estimation.NestedCorrelation

@[expose] public section

/-! # Testing a finite variance budget

Unused assignment bits allow a fixed test in every larger population.
Rescaling the response permits a variance bound other than one. -/

namespace NestedRollouts.Statistics.Estimation.NestedRollout

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

variable {n m k d : ℕ} {p w : Fin k → ℝ} {q C : ℝ}

private def ignoreFirst (f : Response n) : Response (n+1) :=
  fun z => f (fun i => z i.succ)

private theorem branch_ignore (f : Response n) (b : Bool) : branch (ignoreFirst f) b = f := by
  funext z
  simp [branch, ignoreFirst]

private theorem mean_ignore (f : Response n) (t : ℝ) :
    atMean (ignoreFirst f) t = atMean f t := by
  rw [atMean_succ, branch_ignore, branch_ignore]
  ring

private theorem cov_ignore (f : Response n) (s t : ℝ) :
    pairCov (ignoreFirst f) (ignoreFirst f) s t = pairCov f f s t := by
  wlog h : s ≤ t generalizing s t
  · rw [pairCov_flip, pairCov_flip f, this t s (le_of_not_ge h)]
  rw [pairCov_succ _ _ h]
  simp only [branch_ignore]
  ring

/-- A valid bound transfers to every smaller population. -/
theorem ZeroBudget.mono (h : ZeroBudget n p w C) (hm : m ≤ n) : ZeroBudget m p w C := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    apply ih
    intro f hf hv
    have hz (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        atMean (ignoreFirst f) t = 0 := by rw [mean_ignore, hf t ht]
    have h1 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        atVar (ignoreFirst f) t ≤ 1 := by
      rw [← pairCov_diag _ ht.1 ht.2, cov_ignore, pairCov_diag _ ht.1 ht.2]
      exact hv t ht
    simpa only [risk, energy, cov_ignore] using h _ hz h1

theorem atMean_times (c : ℝ) (f : Response n) (t : ℝ) :
    atMean (fun z => c * f z) t = c * atMean f t := by
  exact expectation_const_mul _ _ _

theorem pairCov_times (c : ℝ) (f : Response n) (s t : ℝ) :
    pairCov (fun z => c * f z) (fun z => c * f z) s t = c^2 * pairCov f f s t := by
  have H : pairMoment (fun z => c * f z) (fun z => c * f z) s t =
      c ^ 2 * pairMoment f f s t := by
    unfold pairMoment
    rw [← expectation_const_mul]
    congr 1
    funext z
    ring
  rw [pairCov, pairCov, H, atMean_times, atMean_times]
  ring

theorem risk_times (c : ℝ) (f : Response n) :
    risk (fun z => c * f z) p w = c^2 * risk f p w := by
  simp only [risk, energy, mul_sum, pairCov_times]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ZeroBudget.rescale (h : ZeroBudget n p w C) (f : Response n)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, atMean f t = 0)
    {v : ℝ} (hv : 0 < v) (hcap : ∀ t ∈ Set.Icc (0 : ℝ) 1, atVar f t ≤ v) :
    risk f p w ≤ v * C := by
  let c := (Real.sqrt v)⁻¹
  have hc : c^2 = v⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt hv.le]
  have h0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      atMean (fun z => c * f z) t = 0 := by rw [atMean_times, hf t ht, mul_zero]
  have h1 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      atVar (fun z => c * f z) t ≤ 1 := by
    rw [← pairCov_diag _ ht.1 ht.2, pairCov_times, pairCov_diag _ ht.1 ht.2, hc,
      inv_mul_le_iff₀ hv, mul_one]
    exact hcap t ht
  have hr := h _ h0 h1
  rwa [risk_times, hc, inv_mul_le_iff₀ hv] at hr

/-- Every normalized zero-mean budget passes every fixed finite modulated
test after padding unused units. -/
theorem ZeroBudget.test (h : ZeroBudget n p w C) (hp : Schedule q p) (hq : q < 1)
    (hm : m + 2 ≤ n) (f : Response m) {v : ℝ} (hv : 0 < v)
    (hcap : ∀ t ∈ Set.Icc (0 : ℝ) 1, atVar (probe f) t ≤ v) :
    2 * energy bridge p (fun i => w i * atMean f (p i)) ≤ v * C :=
  (probe_energy_le hp hq f w).trans
    ((h.mono hm).rescale (probe f) (fun t _ => atMean_probe f t) hv hcap)

theorem RoundBudget.zero (h : RoundBudget n d p w C) (hp : Schedule q p) (hq : q < 1) :
    ZeroBudget n p w C := by
  intro f hf hv
  exact h f ⟨fun _ => 0, fun t ht => by simp [hf t ht]⟩
    (fun i => hv _ ⟨(hp.2.1 i).1.le, (hp.2.1 i).2.trans hq.le⟩)

theorem roundBudget_of_price (hp : Schedule q p) (hq : q < 1)
    (h : price p w ≤ C) : RoundBudget n d p w C := by
  intro f _ hv
  exact (correlationBound hp hq hv).trans (by simpa only [one_mul] using h)

end

end NestedRollouts.Statistics.Estimation.NestedRollout

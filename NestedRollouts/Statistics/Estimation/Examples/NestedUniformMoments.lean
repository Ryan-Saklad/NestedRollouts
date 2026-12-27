module

public import NestedRollouts.Statistics.Estimation.Examples.NestedUniformStatement
public import NestedRollouts.Statistics.Estimation.Examples.NestedSeparation

@[expose] public section

/-! # Four units and an every-rate variance bound

Two auxiliary treatment bits adjust the variance and covariance of a
zero-mean contrast. The polynomial variance bound is simultaneous. -/

namespace NestedRollouts.Statistics.Estimation.Examples

open Finset NestedRollouts.Foundations.Decision NestedRollouts.Foundations.Probability

noncomputable section

open NestedRollouts.Statistics.Estimation.NestedRollout

variable {n : ℕ}

/-- Choose between two values by the first auxiliary bit. -/
def oneAux (n : ℕ) (a b : ℝ) : Response (n+1) :=
  fun z => if z 0 then b else a

/-- The two auxiliary bits have multiplier 19, 15, 20 when respectively
zero, one, or two of the bits are treated. -/
def twoAux (n : ℕ) : Response (n+2) :=
  fun z => if z 0 then oneAux n 15 20 (fun i => z i.succ)
    else oneAux n 19 15 (fun i => z i.succ)

private theorem oneAux_moment {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    (a b c d : ℝ) : pairMoment (oneAux n a b) (oneAux n c d) p q =
      p * (b*d) + (q-p) * (a*d) + (1-q) * (a*c) := by
  have H (a b : ℝ) : branch (oneAux n a b) true = fun _ => b := by
    funext z
    simp [branch, oneAux]
  have L (a b : ℝ) : branch (oneAux n a b) false = fun _ => a := by
    funext z
    simp [branch, oneAux]
  rw [pairMoment_succ _ _ hpq, H, H, L, L]
  simp only [pairMoment_const _ _ hp (hpq.trans hq) (hp.trans hpq) hq]

theorem four_cov {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) :
    pairCov (probe (twoAux n)) (probe (twoAux n)) p q =
      2 * (p - p*q) * (p * (p * 400 + (q-p) * 300 + (1-q) * 225) +
        (q-p) * (p * 300 + (q-p) * 380 + (1-q) * 285) +
        (1-q) * (p * 225 + (q-p) * 285 + (1-q) * 361)) := by
  have H : branch (twoAux n) true = oneAux n 15 20 := by
    funext z
    simp [branch, twoAux]
  have L : branch (twoAux n) false = oneAux n 19 15 := by
    funext z
    simp [branch, twoAux]
  rw [pairCov_probe, bridge, min_eq_left hpq, pairMoment_succ _ _ hpq, H, L]
  simp only [oneAux_moment hp hq hpq]
  ring

theorem four_var {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    atVar (probe (twoAux n)) p =
      2 * p * (1-p) * (361 - 272*p + 311*p^2) := by
  rw [← pairCov_diag _ hp hp', four_cov hp hp' (le_refl p)]
  ring

theorem four_cap {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    atVar (probe (twoAux n)) p ≤ 121269 / 800 := by
  let u := p - 1/2
  have hu : -(1/2) ≤ u := by dsimp [u]; linarith
  rw [four_var hp hp']
  have he : 2*p*(1-p)*(361-272*p+311*p^2) =
      1211/8 + 39*u/2 - 450*u^2 - 78*u^3 - 622*u^4 := by unfold u; ring
  rw [he]
  rcases le_total 0 u with h | h
  · nlinarith only [sq_nonneg (u-13/600), pow_nonneg h 3, sq_nonneg (u^2)]
  · nlinarith only [h, mul_le_mul_of_nonneg_right hu (sq_nonneg u),
      sq_nonneg u, sq_nonneg (u^2)]

end

end NestedRollouts.Statistics.Estimation.Examples

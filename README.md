# Worst-Case Variance and Optimal Measurement Rates in Nested Bernoulli Rollouts

Self-contained Lean 4 formalization of the limiting minimax variance criterion, four-unit disproof
of shifted Chebyshev-Lobatto optimality, strict measurement-count thresholds, additive and low-cap
linear regimes, and fixed-grid convexity for nested Bernoulli rollout designs.

## Mathematical Overview

In a nested Bernoulli rollout on $n$ units, each unit independently draws a uniform activation rank
$U_l \in [0, 1]$ and enters treatment at rate $t$ whenever $U_l \le t$. A static response
$f : \{0,1\}^n \to \mathbb{R}$ has mean curve $m_f(t) = \mathbb{E}[f(Z(t))]$
of polynomial degree at most $d$ and variance $v_f(t) = \operatorname{Var}(f(Z(t)))$ bounded by $1$
at the measured rates unless otherwise specified.
Given $1 \le d \le k$ and a maximum treatment cap $q \in (0, 1)$, an experimenter chooses a
strictly increasing schedule $0 < p_1 < \cdots < p_k = q$ and exact weights $w \in \mathbb{R}^k$
satisfying $\sum_{i=1}^k w_i p_i^j = 1$ for $1 \le j \le d$, forming the unbiased contrast
$T_{p,w} = \sum_{i=1}^k w_i (f(Z(p_i)) - f(\mathbf{0}))$. Let $K(s, t) = \min(s, t) - s t$ be
the Brownian-bridge covariance, let $R(s, t) = K(s, t) / (\sqrt{s(1-s)}\sqrt{t(1-t)})$ be the
one-unit indicator correlation, and define the absolute-weight correlation price

$$
P(p, w) = \sum_{i, j} \lvert w_i \rvert \lvert w_j \rvert R(p_i, p_j).
$$

1. **Eq. (1) and Section 2.1 (`joint_rollout_law`) and Lemma 3 (Tensorized correlation,
   `tensorized_correlation`):** A finite independent per-unit activation-time probability vector
   realizes monotone nested assignments with exact i.i.d. Bernoulli marginals, coupled pair laws,
   contrast variance equal to the pairwise covariance form, and unbiasedness for
   $f(\mathbf{1}) - f(\mathbf{0})$. For arbitrary functions $f, g$ and $s, t \in (0, 1)$,
   $2 \lvert \operatorname{Cov}(f(Z(s)), g(Z(t))) \rvert \le R(s, t) (v_f(s) + v_g(t))$, yielding
   $\operatorname{Var}(T_{p,w}) \le v P(p, w)$ whenever $v_f(p_i) \le v$ at every measured round.
2. **Theorem 1 (Limiting design criterion, `limiting_design_criterion`,
   `limiting_optimum_attained`):** For fixed $d, k, q$, the worst-case variance of a fixed
   exact rule converges to $P(p, w)$. On a fixed grid, the limiting minimax variance is the
   minimum of $P$ over exact weights. When schedules and weights can both vary with population
   size, the limiting minimax variance is the minimum of $P$ over all strict schedules and exact
   weights, even if competing rates coalesce or weights diverge. Both minima are attained.
   Each optimum bounds the measured-rate minimax variance from above for every population size.
   For every strictly smaller threshold, all competing rules eventually admit zero-mean witnesses
   exceeding it under a cap on all of $[0, 1]$.
3. **Theorem 2 (When the shifted grid loses, `shifted_lobatto_suboptimal`):** For the shifted
   Chebyshev-Lobatto schedule $p_i^{\mathrm{Ch}} = \frac{q}{2}(1 - \cos(i \pi / k))$, whenever
   $k \ge 2d$ and either $d \ge 2$ or $q > 1/2$, every exact rule on $p^{\mathrm{Ch}}$ admits a
   strictly lower-price competitor on $k$ positive rounds, and one fixed rule beats every exact
   rule on $p^{\mathrm{Ch}}$ tested only against zero-mean responses for all sufficiently large $n$.
4. **Theorem 4 (Four units suffice, `four_unit_uniform_separation`) and Example 5
   (`three_unit_measured_separation`):** At $d = 1$, $k = 2$, $q = 12/23$, and variance cap
   $121269/800$, a single zero-mean four-unit response (extending to any $n + 4$ units) obeying the
   cap on the entire interval $[0, 1]$ forces variance at least $1767491/3174$ on every exact rule
   at $(q/2, q)$, whereas $(1/2, q)$ with weights $(1/46, 91/48)$ achieves at most
   $69608/125 < 1767491/3174$ even under the measured-rate cap. Under the measured-rate cap alone,
   $n + 3$ units suffice at $q = 4/5$ and cap $136/125$, separating $(16/25, 4/5)$ with bound
   $19771/12000$ from $(2/5, 4/5)$ with lower bound $953/570$.
5. **Theorem 8 (Strict gain from an extra round, `more_measurements_strict_gain`):** Whenever
   $1 \le d \le k$ and either $d \ge 2$ or $q > 1/2$, adding one positive round strictly reduces
   the limiting minimax variance (with one fixed $(k+1)$-round rule beating all $k$-round rules on
   zero-mean responses for all sufficiently large $n$), and every minimizing $k$-round design
   ($k \ge 2$) puts nonzero weight on all $k$ positive rounds.
6. **Proposition 9 (Additivity and low caps, `linear_and_additive_regime`) and Section 6
   (`fixed_grid_convex_qp`):** At $d = 1$ and $n \ge 1$, under a variance cap of $1$
   throughout $[0,q]$, every grid has additive minimax variance $((1-q)/q)/(s(1-s))$ with
   $s = \min(q, 1/2)$. For $q \le 1/2$, the value $1/q^2$ also holds on the full mean-degree-one
   class even if the cap applies only at measured rates. For $q > 1/2$ and $k \ge 2$, a nonnegative
   rule placing positive weight at $1/2$ strictly beats the terminal-only price $1 / q^2$. On any
   fixed schedule, the correlation quadratic form is convex and $P(p, w)$ equals
   its minimum over coordinatewise majorants $h \ge w$ and $h \ge -w$.

## Key Literature Context

- M. Cortez-Rodriguez, M. Eichhorn, and C. L. Yu, *Staggered rollout designs enable causal
  inference under interference without network knowledge*, NeurIPS 35, 2022 (nested Bernoulli
  design and polynomial extrapolation estimator).
- CausalSmith, *Chebyshev rollout schedules for polynomial extrapolation under
  low-order interference*, CausalSmith working paper CSWP-2026-004v2,
  doi:10.5281/zenodo.22882630, August 2026 (poses the exact nested optimality question in
  Section 4.1).
- CausalSmith, *Common-uniform rollout covariance design*, downgraded research record
  (monomial covariance and single-response midpoint comparison).
- J. Tan and V. Syrgkanis, [*CausalSmith: A formally grounded, self-improving agentic framework
  for automated research in causal inference*](https://arxiv.org/abs/2607.22511v4).
- H. S. Witsenhausen, *On sequences of pairs of dependent random variables*, SIAM J. Appl. Math.
  28:100-113, 1975 (maximal correlation tensorization).
- H. Dette, A. Pepelyshev, and A. Zhigljavsky, *Optimal designs in regression with correlated
  errors*, Ann. Statist. 44:113-152, 2016 (see also 2013 and Dette, Konstantinou, and Zhigljavsky
  2017 on triangular covariance kernels and Brownian increments).
- G. Elfving, *Optimum allocation in linear regression theory*, Ann. Math. Statist. 23:255-262,
  1952; P. G. Hoel and A. Levine, *Optimal spacing and weighting in polynomial prediction*,
  Ann. Math. Statist. 35:1553-1560, 1964.
- R. J. Duffin and A. C. Schaeffer, *A refinement of an inequality of the brothers Markoff*,
  Trans. Amer. Math. Soc. 50:517-528, 1941; A. Yu. Shadrin, 1992; G. Nikolov, *Duffin and
  Schaeffer inequality revisited*, Constr. Math. Anal. 8:81-92, 2025.
- K. Hübner, *An exact extremal polynomial for the multigrid V-cycle bound of Lottes*,
  Hexagon 2612.06031v2, December 2026.

## Verification

This repository is self-contained on Lean `v4.37.1` and Mathlib with no external third-party Lean
dependencies:

- [Challenge.lean](Challenge.lean) imports **only Mathlib** and states all ten principal theorems
  in elementary finite probability.
- [Solution.lean](Solution.lean) proves every statement in [comparator.json](comparator.json)
  using only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`.

```sh
lake exe cache get
lake build
```

## Authorship and Licence

Ryan Saklad directed the work of Claude Opus 5.6, GPT 6.3 Astra, and Gemini 4 Neon, which produced
most of the arguments, Lean 4 proofs, and exposition.

Copyright 2026 Ryan Saklad. Apache License 2.0 (see `LICENSE`).

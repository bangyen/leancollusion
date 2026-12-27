# Leancollusion

A Lean 4 formalization of the game theory behind collusion-detection screens.

## What this is

The simulation repositories
[bangyen/oligopoly](https://github.com/bangyen/oligopoly) and
[bangyen/regulator](https://github.com/bangyen/regulator) study collusion
detection computationally: they simulate firms (including Q-learning agents),
compute Nash benchmarks, and calibrate detection screens against those
benchmarks. Every number in those repos reproduces from seeded scripts.

This repository formalizes the **linear Cournot model**, one of the markets in
oligopoly: its equilibrium, the markup screen's scale, and when collusion can be
sustained. The regulator simulations use a different market, so the theorems do
not apply to them directly: see the limitations below.


- **Theorem 1** (`Leancollusion.CournotNash`): the n-firm linear Cournot game has exactly one
  pure Nash equilibrium, in which every firm produces qᵢ = (a−k)/(b(n+1)). MathEconLib proves
  that this is an equilibrium. The proof that there is no other, symmetric or not, is added here.
- **Theorem 2** (`Leancollusion.MonopolyGap`): joint-monopoly output is strictly below Nash
  output for n ≥ 2, with price gap Δp = (a−k)(n−1)/(2(n+1)) > 0. Hence the markup screen
  S = (p̄ − pᴺ)/(pᴹ − pᴺ) is well-defined, with S(Nash) = 0 and S(monopoly) = 1.
- **Theorem 3** (`Leancollusion.RepeatedCollusion`): for δ ≤ 1, the incentive constraint for
  sharing the joint-monopoly output under grim-trigger Nash reversion holds iff
  δ ≥ δ* = (n+1)²/(n²+6n+1). For two firms this is the textbook 9/17.
- **Theorem 4** (`Leancollusion.SubgamePerfect`): in the infinitely repeated game, sharing the
  joint-monopoly output under grim trigger is a **subgame-perfect equilibrium iff δ ≥ δ\***, for
  0 ≤ δ < 1 and n ≥ 2. Firms may choose any nonnegative quantity and deviate in any way, as often
  as they like.
- **Theorem 5** (`Leancollusion.PartialCollusion`): less patient firms can still collude in part.
  Grim trigger sustains a common quantity below Nash iff the markup screen, at the price it gives,
  reads at most 8nδ/((n+1)² − δ(n−1)²). For any δ > 0, some such agreement gives every firm more
  than the Nash profit. The bound reaches 1, full collusion, exactly at δ = δ\*.
- **Theorem 6** (`Leancollusion.OptimalPunishment`): with any pure strategies, not just grim
  trigger, no equilibrium shares the monopoly output equally in every period unless
  δ ≥ ((n−1)/(n+1))². With at least six firms this is exact: one period of flooding the
  market, then a return to collusion, reaches it. It is strictly below δ\*.
- **Theorem 7** (`Leancollusion.SmallCartels`): with two to five firms, a one-period punishment
  where every firm produces the same quantity sustains the monopoly output iff δ ≥ (n+1)²/(16n).
  For two firms that is 9/32, against 9/17 for grim trigger.
- **Theorem 8** (`Leancollusion.SymmetricPunishment`): longer punishments do no better, as long as
  all firms always act alike. If any such subgame-perfect equilibrium shares the monopoly output,
  a one-period punishment does too. So Theorem 7's threshold is exact among symmetric strategies.
- **Theorem 9** (`Leancollusion.TargetedCartels`): two to five firms do better by punishing only
  the cheater. For up to three periods the other firms expand and the cheater produces less than
  they do at first, and then all return to collusion. This sustains the monopoly output from
  δ = 11/70, 32/125, 361/1000 and 4/9 up, for two, three, four and five firms. Symmetric
  strategies need more in each case.
- **Theorem 10** (`Leancollusion.TargetedCartels`): five firms thereby reach the limit in
  Theorem 6. So with at least five firms, the monopoly output can be shared equally in a
  subgame-perfect equilibrium iff δ ≥ ((n−1)/(n+1))².
- **Theorem 11** (`Leancollusion.ScreenCap`): a cap on the markup screen for any pure strategies.
  If every firm produces the same quantity in every period of an equilibrium, the screen
  reads at most 4n√δ/((n−1)(n+1−(n−1)√δ)). The cap reaches 1 exactly at the limit in
  Theorem 6, and is attained when δ ≥ ((n+1)/(2(n−1)))².
- **Theorem 12** (`Leancollusion.EveryPeriod`): below the limit in Theorem 6, that cap holds in
  every period of every subgame-perfect equilibrium in pure strategies. Firms may produce
  different quantities and change them over time in any way. So impatient firms can never reach
  the monopoly price, even for one period.
- **Theorem 13** (`Leancollusion.MoreFirms`): more firms make collusion harder. The thresholds in
  Theorems 4 and 6 rise with n, and the cap in Theorems 11 and 12 falls to zero. No equilibrium
  brings total output down to the monopoly level below the limit, however the firms split it.
- **Theorem 14** (`Leancollusion.MeasurementError`): if the screen uses estimates a′ and k′ of
  demand and costs, competitive firms read 2((a−a′) + n(k−k′))/((n−1)(a′−k′)) and not 0. An error
  in costs counts n times as much as one in demand, and underestimated costs look like collusion.
- **Theorem 15** (`Leancollusion.UnequalCosts`): with a different marginal cost for each firm, the
  Cournot game still has at most one pure Nash equilibrium. When every firm produces, its price
  depends only on the average cost, so the screen needs only that.
- **Theorem 16** (`Leancollusion.Bertrand`): when firms compete in prices, collusion is all or
  nothing. Any common price above cost, up to the monopoly price, can be sustained iff
  δ ≥ 1 − 1/n, and grim trigger does as well as any strategies can.
- **Theorem 17** (`Leancollusion.EmptyThreats`): if threats need not be credible, the limit in
  Theorem 6 is exact for any n ≥ 2. Some Nash equilibrium of the repeated game shares the
  monopoly output equally in every period iff δ ≥ ((n−1)/(n+1))².
- **Theorem 18** (`Leancollusion.FiniteHorizon`): with a known last period, collusion unravels. The
  only subgame-perfect play in the Cournot game is the Nash equilibrium in every period, whatever
  the discount factor. The same holds for any stage game with one Nash equilibrium.
- **Theorem 19** (`Leancollusion.CredibleThreats`, `Leancollusion.TwoPeriodsAhead`): credible
  threats do need more patience. To share the monopoly output in a subgame-perfect equilibrium,
  two, three and four firms need δ ≥ 5/32, 127/500 and 0.3601, above the limits of 1/9, 1/4 and
  9/25 that empty threats reach. With Theorem 9, each threshold is known to within one percent.
- **Theorem 20** (`Leancollusion.LimitAttained`): at the limit in Theorem 6 itself, a
  subgame-perfect equilibrium shares the monopoly output equally iff there are at least five
  firms.
- **Theorem 21** (`Leancollusion.SustainableOutputs`): with a different marginal cost for each firm,
  some Nash equilibrium of the repeated game sustains given constant outputs iff no firm gains by
  one period of its best deviation followed by zero forever.
- **Theorem 22** (`Leancollusion.SlowDetection`): if cheating is noticed m periods late, grim
  trigger is a Nash equilibrium of the repeated game iff δ^(m+1) ≥ δ\*. So slow detection makes
  collusion harder.
- **Theorem 23** (`Leancollusion.Randomizing`): if firms may draw their quantity from a finite
  lottery, then in a single period none of them does so in equilibrium.
- **Theorem 24** (`Leancollusion.NoisyDetection`): if firms only see an alarm, with false alarms of
  probability α and detection of probability β, then under grim trigger no firm gains by cheating
  iff δ ≥ (n+1)²/((1−α)(n+1)² + 4n(β−α)). With enough noise no δ < 1 is patient enough.
- **Theorem 25** (`Leancollusion.RandomPunishments`): randomizing does not lower the limit in
  Theorem 17, whether it is while colluding or after a departure. This holds for draws with
  finitely many outcomes, and however the firms split the monopoly profit.
- **Theorem 26** (`Leancollusion.PriceWars`): with noisy detection and price wars of T periods, no
  firm gains by cheating iff (n+1)²(1 − δ(1 − α(1−δᵀ))) ≤ 4nδ(β−α)(1−δᵀ). A longer price war
  lowers the value of colluding, since false alarms cost more.
- **Theorem 27** (`Leancollusion.PathReduction`): nothing is gained by punishments that differ
  between firms or that treat the punishers differently. Any subgame-perfect equilibrium that
  shares the monopoly output gives punishment paths, the same for every cheater and with all
  punishers alike, that do as well up to any ε. So the threshold for two to four firms is the
  answer to a problem about one pair of sequences of outputs.

Theorem 4 rests on a general result in `Leancollusion.GrimTrigger`: in any repeated game, grim
trigger is subgame perfect if the punishment is a stage-game Nash equilibrium and no one-period
deviation pays. It allows infinitely many actions and unbounded payoffs.
`Leancollusion.StickAndCarrot` does the same for one-period punishments.

The Cournot game and the definition of Nash equilibrium come from
[MathEconLib](https://github.com/matheconlib/matheconlib), pinned to one commit. They are not
redefined here.

## Scope & Limitations

Please read this before citing anything in this repository.

1. **The regulator simulations are a different game.** Their firms set prices and share customers
   by a logit rule, and the Nash price is found numerically. At the default settings it equals the
   Cournot one (40 for two firms, a = 100 and k = 10), but not in general: with k = 20 it is 54,
   against 46.67 for Cournot. The markup screen's formula is the same, so Theorem 2 shows what its
   scale means in the Cournot model. No theorem here bounds what it reads in those simulations,
   or says anything about detection rates.
2. **The empirical detection findings are out of scope.** Statements like
   "the markup screen detects 100% of cartels with 25% false positives on
   myopic learners" are about *learned price trajectories from Q-learning
   dynamics* in the regulator simulations. No formalization of those
   dynamics exists here, and none is planned. Do not read this repository
   as a "Lean-proven collusion detector."
3. **The repeated-game results have limits.** Theorems 4 and 5 only consider grim trigger with
   Nash reversion, and Theorem 5 only agreements where every firm produces the same quantity.
   Theorem 12 allows any pure strategies, but it is about equilibrium play. Firms that are still
   learning, like the Q-learning agents in the simulations, need not obey it. The caps on the
   screen do **not** say that a low reading means no collusion, or that a high one proves
   it: real demand and costs are not known exactly, and Theorem 14 shows how much that matters.
4. **The subgame-perfect threshold for two to four firms is only known to within one percent.** It
   is proved to be between 5/32 and 11/70 for two firms, between 0.254 and 0.256 for three, and
   between 0.3601 and 0.361 for four. Numerically it is about 0.156944, 0.25583 and 0.36065.
   Those values come from two searches that agree. One looks for the best punishment of a given
   length, up to 26, 14 and 13 periods. The other gives a lower limit for every pure punishment,
   by letting anything feasible follow the first 10, 8 and 8 periods. Theorem 27 proves that
   such punishments are the only ones that need to be searched. The searches themselves are
   numerical and not proved. Longer punishments always did better, and the limits matched no
   polynomial of low degree with small coefficients, so a simple closed form looks unlikely.
5. **The model is simple.** Prices are not truncated at zero, so profits are unbounded below when
   rivals produce a lot, and values in the repeated game are extended reals. The punishments in
   Theorems 6 and 10 sell below cost, possibly at a negative price. Theorems 22, 24
   and 26 have imperfect monitoring, with a delay or an alarm, and punish by returning to the
   Nash equilibrium. Theorems 23 and 25 have random choices with finitely many outcomes, and
   Theorem 25 does not need threats to be credible.
6. **Proof discipline.** No `sorry`, no `admit`, no custom axioms. CI checks that every
   declaration uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Conventions

The code follows MathEconLib's
[design](https://github.com/matheconlib/matheconlib/blob/main/DESIGN.md) and
[contributing](https://github.com/matheconlib/matheconlib/blob/main/CONTRIBUTING.md) guides where
they apply to a separate project. Every equilibrium notion is an instance of its `IsNash` or
`EquilibriumProblem`. Declarations live in the `Leancollusion` namespace, not in `MathEconLib`.

Files that build on a paper say which parts of it they cover. The trigger-strategy,
stick-and-carrot and simple-strategy results are known, and no claim is made that any other result
is new to economics.

## Building

Requires [elan](https://github.com/leanprover/elan):

```sh
lake exe cache get   # prebuilt Mathlib, much faster than compiling it
lake build
```

To check that every declaration depends only on Lean's standard axioms:

```sh
./tools/check_axioms.sh
```

The style checks come from [lean-guards](https://github.com/bangyen/lean-guards), a submodule:

```sh
git submodule update --init
./scripts/check_all.sh
```

## Layout

- `Leancollusion/Basic.lean` — a firm's profit after it alone changes its quantity.
- `Leancollusion/CournotNash.lean` — Theorem 1.
- `Leancollusion/MonopolyGap.lean` — Theorem 2, the monopoly optimum and the screen.
- `Leancollusion/RepeatedCollusion.lean` — Theorem 3 (the grim-trigger incentive
  constraint and its threshold).
- `Leancollusion/DiscountedValue.lean` — discounted values of streams of payoffs.
- `Leancollusion/RepeatedGame.lean` — repeated games: histories, strategies and
  equilibrium.
- `Leancollusion/GrimTrigger.lean` — grim trigger in any repeated game.
- `Leancollusion/SubgamePerfect.lean` — Theorem 4.
- `Leancollusion/Payoffs.lean` — profits when most firms do the same.
- `Leancollusion/PartialCollusion.lean` — Theorem 5.
- `Leancollusion/StickAndCarrot.lean` — one-period punishments in any repeated game.
- `Leancollusion/OptimalPunishment.lean` — Theorem 6.
- `Leancollusion/MirrorPunishment.lean` — the punishment behind Theorem 7.
- `Leancollusion/SmallCartels.lean` — Theorem 7.
- `Leancollusion/OneShot.lean` — one-shot deviations in any repeated game.
- `Leancollusion/SymmetricPunishment.lean` — Theorem 8.
- `Leancollusion/TargetedPunishment.lean` — punishments that depend on who cheated, in any
  repeated game.
- `Leancollusion/PunishmentPath.lean` — punishments of the cheater, given by sequences of numbers.
- `Leancollusion/PathReduction.lean` — Theorem 27.
- `Leancollusion/ThreePeriodPunishment.lean` — punishments of up to three periods, as seven
  inequalities.
- `Leancollusion/TargetedCartels.lean` — Theorems 9 and 10.
- `Leancollusion/ScreenCap.lean` — Theorem 11.
- `Leancollusion/ScreenCapAttained.lean` — when firms attain the cap in Theorem 11.
- `Leancollusion/TotalOutput.lean` — what subgame perfection says about the firms together.
- `Leancollusion/EveryPeriod.lean` — Theorem 12.
- `Leancollusion/MoreFirms.lean` — Theorem 13.
- `Leancollusion/MeasurementError.lean` — Theorem 14.
- `Leancollusion/UnequalCosts.lean` — Theorem 15.
- `Leancollusion/Bertrand.lean` — Theorem 16.
- `Leancollusion/EmptyThreats.lean` — Theorem 17.
- `Leancollusion/FiniteHorizon.lean` — Theorem 18.
- `Leancollusion/CredibleThreats.lean` — Theorem 19 for two firms.
- `Leancollusion/TwoPeriodsAhead.lean` — Theorem 19 for three and four firms.
- `Leancollusion/LimitAttained.lean` — Theorem 20.
- `Leancollusion/SustainableOutputs.lean` — Theorem 21.
- `Leancollusion/SlowDetection.lean` — Theorem 22.
- `Leancollusion/Lottery.lean` — expected profit when firms draw their quantities.
- `Leancollusion/Randomizing.lean` — Theorem 23.
- `Leancollusion/NoisyDetection.lean` — Theorem 24.
- `Leancollusion/RandomPunishments.lean` — Theorem 25.
- `Leancollusion/TemporaryPunishment.lean` — values when an alarm starts a punishment that ends.
- `Leancollusion/PriceWars.lean` — Theorem 26.
- `LeancollusionExamples/` — each main theorem applied to a concrete market.

## References

- James W. Friedman (1971), "A Non-cooperative Equilibrium for Supergames", *Review of Economic
  Studies* 38(1), 1–12. [DOI](https://doi.org/10.2307/2296617)
- Dilip Abreu (1986), "Extremal Equilibria of Oligopolistic Supergames", *Journal of Economic
  Theory* 39(1), 191–225. [DOI](https://doi.org/10.1016/0022-0531(86)90025-6)
- Dilip Abreu (1988), "On the Theory of Infinitely Repeated Games with Discounting",
  *Econometrica* 56(2), 383–396. [DOI](https://doi.org/10.2307/1911077)
- Jean-Pierre Benoit and Vijay Krishna (1985), "Finitely Repeated Games", *Econometrica* 53(4),
  905–922. [DOI](https://doi.org/10.2307/1912660)
- Edward J. Green and Robert H. Porter (1984), "Noncooperative Collusion under Imperfect Price
  Information", *Econometrica* 52(1), 87–100. [DOI](https://doi.org/10.2307/1911462)
- Jean Tirole (1988), *The Theory of Industrial Organization*, MIT Press, Ch. 5 (Cournot) and
  Ch. 6 (tacit collusion).

# Leancollusion

A Lean 4 formalization of the game theory behind collusion-detection screens.

## What this is

The simulation repositories
[bangyen/oligopoly](https://github.com/bangyen/oligopoly) and
[bangyen/regulator](https://github.com/bangyen/regulator) study collusion
detection computationally: they simulate firms (including Q-learning agents),
compute Nash benchmarks, and calibrate detection screens against those
benchmarks. Every number in those repos reproduces from seeded scripts.

This repository formalizes the **linear Cournot model**, one of the markets in oligopoly: its
equilibrium, the markup screen's scale, and when collusion can be sustained. Theorem 16 covers price
competition. The regulator simulations use a different market. Theorems 39 to 46 are about a
simplified version of it, and the others do not apply to it: see the limitations below.

**Notation.** There are n firms with the same constant marginal cost k. At total output Q the price
is a − bQ, with b > 0 and k < a. Next period's profit counts δ times as much as this period's, with
0 ≤ δ < 1. pᴺ and pᴹ are the Nash and monopoly prices, and p̄ is the average observed price. Unless
stated otherwise there are at least two firms and all strategies are pure.

- **Theorem 1** (`Leancollusion.CournotNash`): the n-firm linear Cournot game has exactly one
  pure Nash equilibrium, in which every firm produces qᵢ = (a−k)/(b(n+1)). MathEconLib proves
  that this is an equilibrium. The proof that there is no other, symmetric or not, is added here.
- **Theorem 2** (`Leancollusion.MonopolyGap`): joint-monopoly output is strictly below Nash
  output for n ≥ 2, with price gap Δp = (a−k)(n−1)/(2(n+1)) > 0. Hence the markup screen
  S = (p̄ − pᴺ)/(pᴹ − pᴺ) is well-defined, with S(Nash) = 0 and S(monopoly) = 1.
- **Theorem 3** (`Leancollusion.RepeatedCollusion`): the incentive constraint for sharing the
  joint-monopoly output under grim-trigger Nash reversion holds iff δ ≥ δ* = (n+1)²/(n²+6n+1).
  For two firms this is the textbook 9/17.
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
- **Theorem 9** (`Leancollusion.TargetedCartels`): two to five firms do better by singling out the
  cheater. The punishment lasts up to three periods. At first the other firms expand and the
  cheater produces less than they do, and at the end all return to collusion. This sustains the
  monopoly output from δ = 11/70, 32/125, 361/1000 and 4/9 up, for two, three, four and five
  firms. Symmetric strategies need more in each case.
- **Theorem 10** (`Leancollusion.TargetedCartels`): five firms thereby reach the limit in
  Theorem 6. So with at least five firms, the monopoly output can be shared equally in a
  subgame-perfect equilibrium iff δ ≥ ((n−1)/(n+1))².
- **Theorem 11** (`Leancollusion.ScreenCap`): a cap on the markup screen for any pure strategies.
  If every firm produces the same quantity in every period of an equilibrium, the screen reads at
  most 4n√δ/((n−1)(n+1−(n−1)√δ)). The cap reaches 1 exactly at the limit in Theorem 6. Empty
  threats always attain it below that limit. Credible ones do when δ ≥ ((n+1)/(2(n−1)))², which
  needs at least four firms.
- **Theorem 12** (`Leancollusion.EveryPeriod`): below the limit in Theorem 6, that cap holds in
  every period of every subgame-perfect equilibrium in pure strategies. Firms may produce
  different quantities and change them over time in any way. So impatient firms can never reach
  the monopoly price, even for one period.
- **Theorem 13** (`Leancollusion.MoreFirms`): more firms make collusion harder. The thresholds in
  Theorems 4 and 6 rise with n, and for any fixed δ the cap in Theorems 11 and 12 falls to zero.
  When δ is below the limit in Theorem 6, no subgame-perfect equilibrium ever brings total output
  down to the monopoly level, however the firms split it.
- **Theorem 14** (`Leancollusion.MeasurementError`): if the screen uses estimates a′ and k′ < a′ of
  demand and costs, competitive firms read 2((a−a′) + n(k−k′))/((n−1)(a′−k′)), which is generally
  not 0. An error in costs shifts this n times as much as one in demand. If demand is measured
  correctly, underestimated costs look like collusion.
- **Theorem 15** (`Leancollusion.UnequalCosts`): with a different marginal cost for each firm, the
  Cournot game still has exactly one pure Nash equilibrium, even if some firms are too inefficient
  to produce. When every firm produces, its price depends only on the average cost, so a screen that
  uses the average cost reads 0 there. The monopoly end of the scale is not covered: a joint
  monopoly would use only the cheapest firm.
- **Theorem 16** (`Leancollusion.Bertrand`): when firms sell identical goods, compete in prices and
  the cheapest get all customers, a price that all firms name in every period is sustainable or
  not regardless of its level. Any such price above cost, up to the monopoly price, is part of a
  subgame-perfect equilibrium iff δ ≥ 1 − 1/n, and grim trigger does as well as any pure
  strategies can.
- **Theorem 17** (`Leancollusion.EmptyThreats`): if threats need not be credible, the limit in
  Theorem 6 is exact for any n ≥ 2. Some Nash equilibrium of the repeated game shares the
  monopoly output equally in every period iff δ ≥ ((n−1)/(n+1))².
- **Theorem 18** (`Leancollusion.FiniteHorizon`): with a known last period, collusion unravels. The
  only subgame-perfect play in the Cournot game is the Nash equilibrium in every period, whatever
  the discount factor. The same holds for any stage game with one pure Nash equilibrium.
- **Theorem 19** (`Leancollusion.CredibleThreats`, `Leancollusion.TwoPeriodsAhead`): for two to
  four firms, credible threats need more patience than empty ones. To share the monopoly output in
  a subgame-perfect equilibrium, two, three and four firms need δ ≥ 5/32, 127/500 and 0.3601,
  above the limits of 1/9, 1/4 and 9/25 that empty threats reach. With Theorem 9, each threshold
  is known to within one percent.
- **Theorem 20** (`Leancollusion.LimitAttained`): at the limit in Theorem 6 itself, a
  subgame-perfect equilibrium shares the monopoly output equally iff there are at least five
  firms.
- **Theorem 21** (`Leancollusion.SustainableOutputs`): with a different marginal cost for each firm,
  some Nash equilibrium of the repeated game sustains given constant outputs iff no firm gains by
  one period of its best deviation followed by zero profit forever.
- **Theorem 22** (`Leancollusion.SlowDetection`): if firms react to cheating m periods late, grim
  trigger shares the monopoly output in a Nash equilibrium of the repeated game iff
  δ^(m+1) ≥ δ\*. So slow detection makes collusion harder. At m = 0 they react at once.
- **Theorem 23** (`Leancollusion.Randomizing`): if firms may draw their quantity from a finite
  lottery, then in a single period none of them does so in equilibrium.
- **Theorem 24** (`Leancollusion.NoisyDetection`): suppose that firms sharing the monopoly output
  see only an alarm, with false alarms of probability α < 1 and detection of probability β ≥ α.
  Under grim trigger no single firm gains by cheating iff δ ≥ (n+1)²/((1−α)(n+1)² + 4n(β−α)).
  When 4n(β−α) ≤ α(n+1)², no δ < 1 is patient enough.
- **Theorem 25** (`Leancollusion.RandomPunishments`): one random draw with finitely many outcomes,
  made before the game starts, does not lower the limit in Theorem 17. Strategies may depend on it
  while colluding and after a departure, and the firms may split the monopoly profit in any way,
  as long as they earn all of it in every period.
- **Theorem 26** (`Leancollusion.PriceWars`): with the same alarm and price wars of T periods, no
  single firm gains by cheating iff (n+1)²(1 − δ(1 − α(1−δᵀ))) ≤ 4nδ(β−α)(1−δᵀ). A longer price
  war never raises the value of colluding, since false alarms cost at least as much.
- **Theorem 27** (`Leancollusion.PathReduction`): nothing is gained by punishments that differ
  between firms or that treat the punishers differently. Any subgame-perfect equilibrium that
  shares the monopoly output gives punishment paths, the same for every cheater and with all
  punishers alike, that do as well up to any ε. The converse is proved for paths that start
  exactly at the worst value, and not only within ε of it.
- **Theorem 28** (`Leancollusion.PartialCartel`): suppose that m firms choose their outputs together
  and the o others each choose alone, at the same time, in a single period. The screen then reads
  2(m−1)/((m+o−1)(o+2)). If even one firm stays out, that is below 2/3, however large the cartel.
  The members earn more than at the Nash equilibrium iff m > (o+1)², so a cartel needs at least
  five members to gain when one firm stays out.
- **Theorem 29** (`Leancollusion.PartialCartelStable`): grim trigger sustains that cartel, with
  equal shares for its m ≥ 2 members, in a subgame-perfect equilibrium iff m > (o+1)² and δ ≥
  (m−1)(n+1)²/((m−1)(n+1)² + 4m(m−(o+1)²)). With no outsiders this is δ\*.
- **Theorem 30** (`Leancollusion.CartelScreenCap`): the m members may agree on another quantity
  below Nash, which the o outsiders know and respond to. Grim trigger sustains it iff the screen
  reads at most 8δm(m−o−1)/((n−1)((1−δ)(n+1)² + 4δm(o+1))). For 0 < δ < 1 some such agreement
  exists, and gives every firm more than the Nash profit, iff m > o+1. The reading is always below
  2(m−o−1)/((n−1)(o+1)), however patient the members are. Theorem 5 is the case o = 0.
- **Theorem 31** (`Leancollusion.Enforcement`): suppose that an authority finds the cartel with
  probability ρ in each period, fines each firm F and ends the agreement. No single firm gains by
  leaving the monopoly output iff δ(1−ρ)(1 − ρF/(πᴰ−πᴺ)) ≥ δ\*, where πᴰ is the profit from the best
  cheating and πᴺ the Nash profit. Without fines, detection works like impatience. If the expected
  fine ρF is at least what colluding adds to a firm's profit, no δ < 1 is patient enough.
- **Theorem 32** (`Leancollusion.CartelMembership`): in Theorem 28, each outsider earns as much as
  the whole cartel. A member with an equal share would earn more by leaving, once the others have
  adjusted, iff there are more than two firms in the market.
- **Theorem 33** (`Leancollusion.HiddenCollusion`): at a screen reading of s, the firms together
  gain s(2−s) times what full collusion would add to their Nash profits. So a cartel that keeps the
  reading at one half still gets three quarters. Under grim trigger, firms can choose any reading up
  to the bound in Theorem 5. For any δ > 0 and any positive threshold, some agreement that gives
  every firm more than the Nash profit stays below that threshold.
- **Theorem 34** (`Leancollusion.Leniency`): in Theorem 31, suppose that a firm that departs also
  reports the cartel and is spared the fine. Then collusion lasts iff
  δ(1−ρ) ≥ δ\* + ρF/(πᴰ−πᴺ). This works like a fine 1/(δ(1−ρ)) times as high without leniency.
- **Theorem 35** (`Leancollusion.ThresholdErrors`): suppose that the screen uses estimates a′ and
  k′, which may be off by up to η in demand and ε in costs. Some threshold never flags the Nash
  price and always flags true readings of at least s ≤ 1 iff ((n−1)s+4)η + (4n−(n−1)s)ε <
  s(n−1)(a′−k′). For full collusion, s = 1, two firms and known demand, costs must be known to
  within one seventh of a′−k′. With more firms the limit rises, but it stays below one third. In
  general, the errors hide true readings up to 4(η+nε)/((n−1)(a′−k′−η+ε)), if that is between 0 and
  1.
- **Theorem 36** (`Leancollusion.BuyerLoss`): at a screen reading of s, collusion costs buyers s(4n
  − s(n−1))/(3n+1) of what full collusion would, compared with the Nash equilibrium. When output is
  below the Nash level, they lose more than the firms gain.
- **Theorem 37** (`Leancollusion.PriceNoise`): suppose that prices are seen with noise of mean zero
  whose covariance at a distance of j periods is at most vρʲ, for some 0 ≤ ρ < 1. The screen uses
  the average of T periods and a threshold of one half. The chance of flagging firms at the Nash
  price, and that of missing firms at the monopoly price, are each at most 4v(1+ρ)/((1−ρ)T(pᴹ−pᴺ)²).
  So random noise averages out, unlike the errors in Theorem 35, but more slowly if it lasts.
  Independent noise is the case ρ = 0. The firms' true price is taken to be the same in every
  period.
- **Theorem 38** (`Leancollusion.ScreenDesign`): this joins Theorems 35 and 37. Let M be the right
  side of the condition in Theorem 35 minus the left. If M > 0, one threshold works for all true
  values within the errors and all true readings of at least s. Each kind of mistake then has a
  chance of at most 16(n+1)²v(1+ρ)/((1−ρ)TM²). So worse estimates and milder collusion both mean
  that more periods are needed.
- **Theorem 39** (`Leancollusion.PowerSharesNash`): this is the market of the regulator simulations,
  without shocks. Firms set prices, demand is a minus the average price, costs are positive, and a
  firm's share of demand is proportional to 1/price^γ. The simulations call γ
  `competition_intensity`, and its default is 2. For any γ ≥ 0, a common price P between k and a is
  a Nash equilibrium iff nP(a−P) = (P−k)(γ(n−1)(a−P) + P), and there is exactly one. Firms cannot
  charge different prices in equilibrium, as long as somebody buys.
- **Theorem 40** (`Leancollusion.PowerSharesScale`): in that market the Nash price is below the best
  common price (a+k)/2 iff a+k < γ(a−k), for any number of firms. Otherwise the markup screen's
  scale is not meaningful. For γ = 2 the condition is 3k < a, and for γ ≤ 1 it never holds. With
  `use_enhanced_market_shares` the default power is 0.8. For γ = 2, two firms charge the Cournot
  price iff a = 10k, and three firms charge 4ka/(a+3k).
- **Theorem 41** (`Leancollusion.PowerSharesCollusion`): that market with γ = 2, repeated. Firms
  charge P until anyone departs, and the Nash price N from then on. Let g(p) = (p−k)(a−p), D = (g(P)
  − δg(N))/(1−δ) and A = na − (n−1)P. If g(N) ≤ g(P), this is a subgame-perfect equilibrium iff
  P²(A+k)² ≤ 4((n−1)D + P²)(D + kA). For two firms, a = 100 and k = 10, the price 55 needs δ of
  about 0.243, against 9/17 for the same plan in Theorem 3.
- **Theorem 42** (`Leancollusion.PowerSharesCollusion`): whatever the strategies, P can be sustained
  in a subgame-perfect equilibrium only if the inequality of Theorem 41 holds with g(N) replaced by
  0. In the same example this rules out δ below about 0.034. Theorem 45 shows that the limit is exact.
- **Theorem 43** (`Leancollusion.QualityAverage`): in the market of Theorem 39, let shares be
  proportional to wᵢ/price^γ, where wᵢ > 0 is firm i's quality. In any Nash equilibrium in which
  somebody buys, a firm of higher quality charges at least as much, and the average price is at
  least the Nash price for equal qualities. So the markup screen reads zero or more for competing
  firms that differ in quality. For γ ≤ 1 the average is at least (a+k)/2.
- **Theorem 44** (`Leancollusion.QualityExistence`): such an equilibrium exists, whatever the
  qualities. The proof uses MathEconLib's existence theorem for games with quasiconcave payoffs.
  That there is only one is shown just for equal qualities.
- **Theorem 45** (`Leancollusion.PowerSharesShutdown`): the limit in Theorem 42 is exact for any
  n ≥ 2. If every firm prices at na/(n−1) or more, nobody buys, and no firm can win buyers back
  alone. This is a Nash equilibrium of one period with zero profits, and grim trigger with that
  threat sustains every common price that any strategies can. It needs prices above a.
- **Theorem 46** (`Leancollusion.PowerSharesPriceWar`): in the market of Theorem 41, one period at a
  low price R after any departure, then a return to P, sustains P if two inequalities hold, one for
  departures from P and one for departures from R. For two firms, a = 100 and k = 10, a price war at
  24.5 sustains the price 55 at δ = 0.078, without prices above a.

Theorem 4 rests on a general result in `Leancollusion.GrimTrigger`: in any repeated game, grim
trigger is subgame perfect if the punishment is a stage-game Nash equilibrium and no one-period
deviation pays. It allows infinitely many actions and unbounded payoffs.
`Leancollusion.StickAndCarrot` does the same for one-period punishments.

The Cournot game and the definition of Nash equilibrium come from
[MathEconLib](https://github.com/matheconlib/matheconlib), pinned to one commit. They are not
redefined here.

## Scope & Limitations

Please read this before citing anything in this repository.

1. **The regulator simulations are a different game.** Their firms set prices, and by default share
   customers in proportion to 1/price². Only Theorems 39 to 46 are about that market. They leave out
   demand shocks, and Theorems 41, 42, 45 and 46 are only about plans to charge a common price, by
   firms that plan ahead forever rather than learn. The theorems also leave out the simulations'
   limits on prices, which by default must stay between 1 and 100 and move by at most 20 a period.
   The first limit rules out the threat in Theorem 45, and the second the price war at 24.5 in
   Theorem 46. So the exact limit under the simulations' own rules is not known. Also left out are
   the simulations' other rules for demand and shares, such as logit. At the default costs the Nash
   price for two firms equals the Cournot one (40 for a = 100 and k = 10), but not in general: with
   k = 20 it is 54, against 46.67 for Cournot. No theorem here says what the learning firms in those
   simulations do, or anything about detection rates there. Theorems 37 and 38 bound error rates
   only for firms that keep one price in the Cournot model. In Theorem 31 the chance of detection is
   given and does not come from a screen. In Theorem 33 the authority's threshold is given.
2. **The empirical detection findings are out of scope.** Statements like
   "the markup screen detects 100% of cartels with 25% false positives on
   myopic learners" are about *learned price trajectories from Q-learning
   dynamics* in the regulator simulations. No formalization of those
   dynamics exists here, and none is planned. Do not read this repository
   as a "Lean-proven collusion detector."
3. **The repeated-game results have limits.** Theorems 4, 5, 29 and 30 only consider grim trigger
   with Nash reversion. Theorem 5 only covers agreements where every firm produces the same
   quantity, and Theorem 30 those where every member does. Theorem 12 allows any pure strategies,
   but it is about equilibrium play. Firms that are still learning, like the Q-learning agents in
   the simulations, need not obey it. The caps on the screen do **not** say that a low reading means
   no collusion, or that a high one proves it: real demand and costs are not known exactly, and
   Theorems 14 and 35 show how much that matters. Theorems 28 and 30 show that a cartel can read
   well below 1 just because some firms stay out.
4. **The subgame-perfect threshold for two to four firms is only known to within one percent.** It
   is proved to be between 5/32 and 11/70 for two firms, between 0.254 and 0.256 for three, and
   between 0.3601 and 0.361 for four. Numerically it is about 0.156944, 0.25583 and 0.36065.
   Those values are not proved. `tools/threshold_search.py` finds them in two ways that agree. One
   looks for the best punishment of up to ten periods. The other gives a lower limit for every pure
   punishment, by letting any split of the monopoly profit follow. By Theorem 27 such a limit only
   needs to look at punishments that treat the punishers alike. Longer punishments always did
   slightly better, and no closed form was found.
5. **The model is simple.** Demand is linear, marginal cost is constant, and there are no capacity
   limits or entry. Prices are not truncated at zero, so profits are unbounded below when rivals
   produce a lot, and values in the repeated game are extended reals. The punishments in Theorems
   6, 10, 11, 17 and 21, and those in Theorems 7 and 9 with four or five firms, sell below cost,
   possibly at a negative price.
6. **Imperfect information is only sketched.** In Theorem 22 the strategies react late, but the game
   has public histories. Theorems 24, 26, 31 and 34 say when one firm's best plan is to keep to the
   agreement. The game with alarms is not formalized, and firms are assumed not to learn from their
   own profits. Theorem 23 is about a single period, and Theorem 25 about one draw for the whole
   game and threats that need not be credible.
7. **Proof discipline.** No `sorry`, no `admit`, no custom axioms. CI checks that every
   declaration uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Conventions

The code follows MathEconLib's
[design](https://github.com/matheconlib/matheconlib/blob/main/DESIGN.md) and
[contributing](https://github.com/matheconlib/matheconlib/blob/main/CONTRIBUTING.md) guides where
they apply to a separate project. Every equilibrium notion is an instance of its `IsNash` or
`EquilibriumProblem`. Theorems 24, 26, 31 and 34 are about one firm's best plan and use neither.
Declarations live in the `Leancollusion` namespace, not in `MathEconLib`.

Files that build on a paper say which parts of it they cover. The trigger-strategy,
stick-and-carrot and simple-strategy results are known, and no claim is made that any other result
is new to economics.

## Building

Requires [elan](https://github.com/leanprover/elan):

```sh
lake exe cache get   # prebuilt Mathlib, much faster than compiling it
lake build
```

After building, check that every declaration depends only on Lean's standard axioms:

```sh
./tools/check_axioms.sh
```

The style checks come from [lean-guards](https://github.com/bangyen/lean-guards), a submodule:

```sh
git submodule update --init
./scripts/check_all.sh
```

To repeat the numerical search, which takes about a minute:

```sh
uv run --with numpy --with scipy python tools/threshold_search.py 2.3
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
- `Leancollusion/JointDeviations.lean` — when several firms move together.
- `Leancollusion/PartialCartel.lean` — Theorem 28.
- `Leancollusion/CartelAgreement.lean` — agreements that outsiders respond to.
- `Leancollusion/PartialCartelStable.lean` — Theorem 29.
- `Leancollusion/CartelScreenCap.lean` — Theorem 30.
- `Leancollusion/Enforcement.lean` — Theorem 31.
- `Leancollusion/CartelMembership.lean` — Theorem 32.
- `Leancollusion/HiddenCollusion.lean` — Theorem 33.
- `Leancollusion/Leniency.lean` — Theorem 34.
- `Leancollusion/ThresholdErrors.lean` — Theorem 35.
- `Leancollusion/BuyerLoss.lean` — Theorem 36.
- `Leancollusion/PriceNoise.lean` — Theorem 37.
- `Leancollusion/ScreenDesign.lean` — Theorem 38.
- `Leancollusion/PowerShares.lean` — the market in Theorems 39 to 46.
- `Leancollusion/PriceGap.lean` — the equation for the Nash price there.
- `Leancollusion/DepartureProfit.lean` — the best price against given rivals there.
- `Leancollusion/QualityShares.lean` — equilibria there when firms differ in quality.
- `Leancollusion/PowerSharesNash.lean` — Theorem 39.
- `Leancollusion/PowerSharesScale.lean` — Theorem 40.
- `Leancollusion/PowerSharesCollusion.lean` — Theorems 41 and 42.
- `Leancollusion/PowerSharesShutdown.lean` — Theorem 45.
- `Leancollusion/PowerSharesPriceWar.lean` — Theorem 46.
- `Leancollusion/QualityAverage.lean` — Theorem 43.
- `Leancollusion/QualityExistence.lean` — Theorem 44.
- `LeancollusionExamples/` — each main theorem applied to a concrete market.
- `tools/` — the axiom check and the numerical search.
- `scripts/` — the style checks, a submodule.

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
- Michael Kent Block, Frederick Carl Nold and Joseph Gregory Sidak (1981), "The Deterrent Effect of
  Antitrust Enforcement", *Journal of Political Economy* 89(3), 429–445.
  [DOI](https://doi.org/10.1086/260979)
- Massimo Motta and Michele Polo (2003), "Leniency Programs and Cartel Prosecution", *International
  Journal of Industrial Organization* 21(3), 347–379.
  [DOI](https://doi.org/10.1016/S0167-7187(02)00057-7)
- Stephen W. Salant, Sheldon Switzer and Robert J. Reynolds (1983), "Losses from Horizontal Merger:
  The Effects of an Exogenous Change in Industry Structure on Cournot-Nash Equilibrium", *Quarterly
  Journal of Economics* 98(2), 185–199. [DOI](https://doi.org/10.2307/1885620)
- Jean Tirole (1988), *The Theory of Industrial Organization*, MIT Press, Ch. 1 (monopoly), Ch. 5
  (Cournot and Bertrand) and Ch. 6 (tacit collusion).

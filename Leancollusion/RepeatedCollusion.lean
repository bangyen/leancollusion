/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.MonopolyGap
public import Leancollusion.Payoffs
import Mathlib.Tactic

/-!
# Theorem 3: when the grim-trigger incentive constraint holds

Suppose firms share the joint-monopoly output, and any deviation is punished by playing the Nash
equilibrium forever after. With discount factor `δ` and payoffs normalized by `1 - δ`, deviating
once does not pay when

  `(1 - δ) * π^D + δ * π^N ≤ π^C`,

where `π^C` is a firm's collusive profit per period, `π^D` its best one-period deviation profit and
`π^N` its Nash profit. This file proves that, for `δ ≤ 1`, the constraint holds exactly when
`(n + 1) ^ 2 / (n ^ 2 + 6 * n + 1) ≤ δ`. For two firms the threshold is `9 / 17`.

From Friedman (1971) this takes the trigger-strategy argument. The threshold is worked out here for
the linear Cournot game.

## Definitions

* `collusiveQuantity`, `collusiveProfile`: each firm's share of the joint-monopoly output.
* `deviationQuantity`: the best one-period deviation from it.
* `nashProfit`, `collusiveProfit`, `deviationProfit`: `π^N`, `π^C` and `π^D` in closed form.
* `criticalDiscount`: the threshold.
* `GrimTriggerConstraint`: the incentive constraint, over every deviation.

## Theorems

* `collusiveQuantity_nonneg`: the collusive quantity is feasible.
* `deviationQuantity_nonneg`: the best deviation is feasible.
* `nashProfit_eq`: the closed form for `π^N` is the game's payoff.
* `collusiveProfit_eq`: the closed form for `π^C` is the game's payoff.
* `bestReply_collusiveQuantity`: the best deviation is a best reply.
* `deviation_gap`: how far any deviation falls short of the best one.
* `deviation_le`: so no deviation earns more than `π^D`.
* `deviationProfit_eq`: and the best one earns exactly that.
* `payoff_ordering`: `π^N < π^C < π^D` when there are at least two firms.
* `incentiveConstraint_iff`: the constraint as a bound on `δ`, for any payoffs.
* `nash_loss_eq`: the loss from Nash reversion relative to the gain from cheating.
* `criticalDiscount_eq`: the Cournot payoffs give the threshold.
* `grimTrigger_sustainability`: the threshold for the Cournot game.

This file is only about stage-game payoffs. `Leancollusion.SubgamePerfect` shows that the same
threshold decides whether grim trigger is a subgame-perfect equilibrium of the repeated game.

## References

* James W. Friedman (1971), *A Non-cooperative Equilibrium for Supergames*, Review of Economic
  Studies 38(1), 1–12. [DOI: 10.2307/2296617](https://doi.org/10.2307/2296617).
* Jean Tirole (1988), *The Theory of Industrial Organization*, Ch. 6.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- Each firm's share of the joint-monopoly output. -/
noncomputable def collusiveQuantity (n : ℕ) (a b k : ℝ) : ℝ := monopolyQuantity a b k / n

/-- The collusive quantity is feasible. -/
theorem collusiveQuantity_nonneg (n : ℕ) (hb : 0 < b) (hk : k ≤ a) :
    0 ≤ collusiveQuantity n a b k :=
  div_nonneg (div_nonneg (by linarith) (by linarith)) n.cast_nonneg

/-- The collusive profile: every firm produces its share of the monopoly output. -/
noncomputable def collusiveProfile (n : ℕ) (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) :
    Fin n → {q : ℝ // 0 ≤ q} :=
  fun _ => ⟨collusiveQuantity n a b k, collusiveQuantity_nonneg n hb hk⟩

/-- A firm's best one-period deviation from the collusive profile. -/
noncomputable def deviationQuantity (n : ℕ) (a b k : ℝ) : ℝ :=
  (a - k) * ((n : ℝ) + 1) / (4 * b * n)

/-- The best deviation is feasible. -/
theorem deviationQuantity_nonneg (n : ℕ) (hb : 0 < b) (hk : k ≤ a) :
    0 ≤ deviationQuantity n a b k :=
  div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)

/-- Nash profit per firm and period, `π^N`. -/
noncomputable def nashProfit (n : ℕ) (a b k : ℝ) : ℝ := (a - k) ^ 2 / (b * ((n : ℝ) + 1) ^ 2)

/-- Collusive profit per firm and period, `π^C`. -/
noncomputable def collusiveProfit (n : ℕ) (a b k : ℝ) : ℝ := (a - k) ^ 2 / (4 * b * n)

/-- Profit from the best one-period deviation, `π^D`. -/
noncomputable def deviationProfit (n : ℕ) (a b k : ℝ) : ℝ :=
  (a - k) ^ 2 * ((n : ℝ) + 1) ^ 2 / (16 * b * (n : ℝ) ^ 2)

/-- The critical discount factor `δ*`. -/
noncomputable def criticalDiscount (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 + 6 * n + 1)

/-- The game's payoff at the Nash equilibrium is `nashProfit`. -/
theorem nashProfit_eq (hb : 0 < b) (hk : k ≤ a) (i : Fin n) :
    (game n a b k).payoff i (symmetricProfile n a b k hb hk) = nashProfit n a b k :=
  symmetric_profit_eq a b k hb i

/-- The game's payoff at the collusive profile is `collusiveProfit`. -/
theorem collusiveProfit_eq (hb : 0 < b) (hk : k ≤ a) (i : Fin n) :
    (game n a b k).payoff i (collusiveProfile n a b k hb hk) = collusiveProfit n a b k := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  change profit a b k i (fun _ => collusiveQuantity n a b k) = _
  simp only [profit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    collusiveQuantity, monopolyQuantity, collusiveProfit]
  field_simp
  ring

/-- The best deviation is the best reply when each rival produces its collusive share. -/
theorem bestReply_collusiveQuantity (hb : 0 < b) (hn : 0 < n) :
    bestReply n a b k (collusiveQuantity n a b k) = deviationQuantity n a b k := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold bestReply collusiveQuantity monopolyQuantity deviationQuantity
  field_simp
  ring

/-- How far a deviation to `x` falls short of the best one. -/
theorem deviation_gap (hb : 0 < b) (hk : k ≤ a) (i : Fin n) (x : {q : ℝ // 0 ≤ q}) :
    deviationProfit n a b k -
        (game n a b k).payoff i (Function.update (collusiveProfile n a b k hb hk) i x) =
      b * (x.val - deviationQuantity n a b k) ^ 2 := by
  have hD : deviationProfit n a b k = b * deviationQuantity n a b k ^ 2 := by
    unfold deviationProfit deviationQuantity
    field_simp
    ring
  rw [hD, ← bestReply_collusiveQuantity hb i.pos]
  exact uniform_deviation_gap hb ⟨_, collusiveQuantity_nonneg n hb hk⟩ x i

/-- No deviation from the collusive profile earns more than `deviationProfit`. -/
theorem deviation_le (hb : 0 < b) (hk : k ≤ a) (i : Fin n) (x : {q : ℝ // 0 ≤ q}) :
    (game n a b k).payoff i (Function.update (collusiveProfile n a b k hb hk) i x) ≤
      deviationProfit n a b k :=
  sub_nonneg.mp (deviation_gap hb hk i x ▸ mul_nonneg hb.le (sq_nonneg _))

/-- The deviation to `deviationQuantity` earns exactly that. -/
theorem deviationProfit_eq (hb : 0 < b) (hk : k ≤ a) (i : Fin n) :
    (game n a b k).payoff i (Function.update (collusiveProfile n a b k hb hk) i
      ⟨deviationQuantity n a b k, deviationQuantity_nonneg n hb hk⟩) = deviationProfit n a b k := by
  have hgap := deviation_gap hb hk i
    ⟨deviationQuantity n a b k, deviationQuantity_nonneg n hb hk⟩
  rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hgap
  exact hgap.symm

/-- With at least two firms, colluding beats Nash, and deviating beats colluding. -/
theorem payoff_ordering (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) :
    nashProfit n a b k < collusiveProfit n a b k ∧
      collusiveProfit n a b k < deviationProfit n a b k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsq : 0 < ((n : ℝ) - 1) ^ 2 := pow_pos (by linarith) 2
  have hA : 0 < (a - k) ^ 2 := pow_pos (by linarith) 2
  constructor <;> rw [← sub_pos]
  · have : collusiveProfit n a b k - nashProfit n a b k =
        (a - k) ^ 2 * ((n : ℝ) - 1) ^ 2 / (4 * b * n * ((n : ℝ) + 1) ^ 2) := by
      unfold collusiveProfit nashProfit
      field_simp
      ring
    rw [this]
    positivity
  · have : deviationProfit n a b k - collusiveProfit n a b k =
        (a - k) ^ 2 * ((n : ℝ) - 1) ^ 2 / (16 * b * (n : ℝ) ^ 2) := by
      unfold deviationProfit collusiveProfit
      field_simp
      ring
    rw [this]
    positivity

/-- The incentive constraint holds iff `δ` is at least `(π^D - π^C) / (π^D - π^N)`. This is algebra
in the payoffs, with no bounds on `δ`. It is not the one-shot deviation principle, which is about
strategies in the repeated game. -/
theorem incentiveConstraint_iff {πC πD πN : ℝ} (h : πN < πD) :
    (1 - δ) * πD + δ * πN ≤ πC ↔ (πD - πC) / (πD - πN) ≤ δ := by
  rw [div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> intro h <;> linarith

/-- What a firm loses per period by returning to Nash, relative to its gain from cheating. -/
theorem nash_loss_eq (hb : 0 < b) (hn : 0 < n) :
    (collusiveProfit n a b k - nashProfit n a b k) * ((n : ℝ) + 1) ^ 2 =
      (deviationProfit n a b k - collusiveProfit n a b k) * (4 * n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold collusiveProfit nashProfit deviationProfit
  field_simp
  ring

/-- The Cournot payoffs give the critical discount factor. -/
theorem criticalDiscount_eq (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) :
    (deviationProfit n a b k - collusiveProfit n a b k) /
      (deviationProfit n a b k - nashProfit n a b k) = criticalDiscount n := by
  have hord := payoff_ordering hb hk hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold criticalDiscount
  rw [div_eq_div_iff (by linarith [hord.1, hord.2]) (by positivity)]
  unfold deviationProfit collusiveProfit nashProfit
  field_simp
  ring

/-- The grim-trigger incentive constraint: no firm gains from deviating to any quantity for one
period and then getting the Nash profit forever. -/
def GrimTriggerConstraint (n : ℕ) (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) (δ : ℝ) : Prop :=
  ∀ (i : Fin n) (x : {q : ℝ // 0 ≤ q}),
    (1 - δ) * (game n a b k).payoff i (Function.update (collusiveProfile n a b k hb hk) i x) +
        δ * (game n a b k).payoff i (symmetricProfile n a b k hb hk) ≤
      (game n a b k).payoff i (collusiveProfile n a b k hb hk)

/-- **Theorem 3:** for `δ ≤ 1`, the grim-trigger incentive constraint for sharing the
joint-monopoly output holds iff `(n + 1) ^ 2 / (n ^ 2 + 6 * n + 1) ≤ δ`. The repeated game is in
`Leancollusion.SubgamePerfect`. -/
theorem grimTrigger_sustainability (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ : δ ≤ 1) :
    GrimTriggerConstraint n a b k hb hk.le δ ↔ criticalDiscount n ≤ δ := by
  have hord := payoff_ordering hb hk hn
  rw [← criticalDiscount_eq hb hk hn, ← incentiveConstraint_iff (hord.1.trans hord.2)]
  simp only [GrimTriggerConstraint, nashProfit_eq, collusiveProfit_eq]
  constructor
  · intro h
    rw [← deviationProfit_eq hb hk.le (⟨0, by omega⟩ : Fin n)]
    exact h _ _
  · intro h i x
    linarith [mul_le_mul_of_nonneg_left (deviation_le hb hk.le i x) (sub_nonneg.mpr hδ)]

end Leancollusion

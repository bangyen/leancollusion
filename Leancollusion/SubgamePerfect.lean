/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.GrimTrigger
public import Leancollusion.RepeatedCollusion
import Leancollusion.OneShot
import Mathlib.Tactic

/-!
# Theorem 4: when collusion is a subgame-perfect equilibrium

In the infinitely repeated linear Cournot game, sharing the monopoly output under grim trigger is
subgame perfect exactly when firms are patient enough: `(n + 1) ^ 2 / (n ^ 2 + 6 * n + 1) ≤ δ`.
Firms may choose any nonnegative quantity, and may deviate in any way and as often as they like.

This is about sharing the monopoly output. `Leancollusion.PartialCollusion` shows what less patient
firms can sustain. The punishment is always Nash reversion.
`Leancollusion.OptimalPunishment` finds what the harshest one can do.

From Friedman (1971) this takes the trigger-strategy argument. The threshold is worked out here for
the linear Cournot game.

## Theorems

* `payoff_le`: a firm's profit is bounded above, whatever its rivals do.
* `tendsto_value`: so every value in the repeated Cournot game is a limit.
* `collusion_isSubgamePerfect_iff`: the threshold for subgame perfection.
* `shutdown_payoff`: a firm that shuts down earns zero.
* `value_nonneg`: in equilibrium no firm's value is ever negative.

## References

* James W. Friedman (1971), *A Non-cooperative Equilibrium for Supergames*, Review of Economic
  Studies 38(1), 1–12. [DOI: 10.2307/2296617](https://doi.org/10.2307/2296617).
* Jean Tirole (1988), *The Theory of Industrial Organization*, Ch. 6.
-/

@[expose] public section

namespace Leancollusion

open Filter MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- No firm ever earns more than a monopolist would. -/
theorem payoff_le (hb : 0 < b) (q : Fin n → {q : ℝ // 0 ≤ q}) (i : Fin n) :
    (game n a b k).payoff i q ≤
      monopolyQuantity a b k * (a - b * monopolyQuantity a b k - k) := by
  refine le_trans ?_ (monopoly_optimal hb (q i).val)
  have hle : (q i).val ≤ ∑ j, (q j).val :=
    Finset.single_le_sum (f := fun j => (q j).val) (fun j _ => (q j).property) (Finset.mem_univ i)
  change (q i).val * (a - b * ∑ j, (q j).val - k) ≤ _
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hle hb.le])
    (q i).property

/-- In the repeated Cournot game the discounted averages always converge, possibly to `-∞`. -/
theorem tendsto_value (hb : 0 < b) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) (i : Fin n) :
    Tendsto (fun T => (((1 - δ) * ∑ t ∈ Finset.range T,
        δ ^ t * (game n a b k).payoff i (play σ h t) : ℝ) : EReal)) atTop
      (nhds (value (game n a b k) δ σ h i)) :=
  tendsto_averagePayoff hδ0 hδ1 fun t => payoff_le hb (play σ h t) i

/-- **Theorem 4:** with at least two firms, sharing the joint-monopoly output under grim trigger is
a subgame-perfect equilibrium of the repeated Cournot game iff
`(n + 1) ^ 2 / (n ^ 2 + 6 * n + 1) ≤ δ`. -/
theorem collusion_isSubgamePerfect_iff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect (game n a b k) δ
        (grimTrigger (collusiveProfile n a b k hb hk.le) (symmetricProfile n a b k hb hk.le)) ↔
      criticalDiscount n ≤ δ := by
  constructor
  · intro h
    have hord := payoff_ordering hb hk hn
    let i : Fin n := ⟨0, by omega⟩
    have hbest := deviationProfit_eq hb hk.le i
    have hcon := constraint_of_isSubgamePerfect _ hδ0 hδ1 h i _ fun heq => by
      rw [heq, collusiveProfit_eq] at hbest
      exact hord.2.ne hbest
    rw [hbest, nashProfit_eq, collusiveProfit_eq] at hcon
    rwa [← criticalDiscount_eq hb hk hn, ← incentiveConstraint_iff (hord.1.trans hord.2)]
  · intro h
    exact grimTrigger_isSubgamePerfect _ hδ0 hδ1 (symmetricProfile_isNash n a b k hb hk.le)
      ((grimTrigger_sustainability hb hk hn hδ1.le).2 h)

/-- A firm that shuts down earns zero, whatever its rivals do. -/
theorem shutdown_payoff (q : Fin n → {q : ℝ // 0 ≤ q}) (i : Fin n) (hq : q i = ⟨0, le_rfl⟩) :
    (game n a b k).payoff i q = 0 := by
  change (q i).val * _ = 0
  rw [hq, zero_mul]

/-- A firm can always shut down, so in equilibrium its value is never negative. -/
theorem value_nonneg (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) (i : Fin n) :
    ((0 : ℝ) : EReal) ≤ value (game n a b k) δ σ h i :=
  le_value_of_secure hδ0 hδ1 hσ (fun q hq => (shutdown_payoff q i hq).ge) h

end Leancollusion

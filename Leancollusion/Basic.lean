/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import MathEconLib.Competition.Cournot.Linear
import Mathlib.Tactic

/-!
# Deviations in the linear Cournot game

The game itself is `MathEconLib.Competition.Cournot.game`: `n` firms choose nonnegative quantities,
inverse demand is `a - b * Q`, and every firm has marginal cost `k`. Prices are not truncated at
zero. This file computes a firm's profit after it alone changes its quantity.

## Main statements

* `profit_update`: profit after a unilateral deviation.
* `game_payoff_update`: the same payoff in the game with nonnegative quantities.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k : ℝ}

/-- Firm `i`'s profit after it switches to `x` and its rivals keep their quantities. -/
theorem profit_update (q : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    profit a b k i (Function.update q i x) = x * (a - b * (∑ j, q j - q i + x) - k) := by
  have hsum : ∑ j, Function.update q i x j = ∑ j, q j - q i + x := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase _ q (Finset.mem_univ i)]
    ring
  rw [profit, Function.update_self, hsum]

/-- A deviation in the game with nonnegative quantities, as a deviation in real quantities. -/
theorem game_payoff_update (q : Fin n → {q : ℝ // 0 ≤ q}) (i : Fin n) (x : {q : ℝ // 0 ≤ q}) :
    (game n a b k).payoff i (Function.update q i x) =
      profit a b k i (Function.update (fun j => (q j).val) i x.val) :=
  congrArg (profit a b k i)
    (funext (Function.apply_update (fun _ (y : {q : ℝ // 0 ≤ q}) => y.val) q i x))

end Leancollusion

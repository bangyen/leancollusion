/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.PowerSharesCollusion

/-!
# Theorem 45: the exact limit on collusion in the simulations' market

Theorem 42 says what any strategies need to sustain a common price. Here some strategies reach that
limit. If every firm prices at `n * a / (n - 1)` or more, nobody buys, and no firm can win buyers
back alone, because the average price stays too high. So this is a Nash equilibrium of one period in
which all firms earn zero, and no punishment is worse than that. Grim trigger with this threat
sustains every price that any strategies can.

The threat needs prices above `a`. The simulations do not allow them by default, so there the exact
limit is not known.

## Theorems

* `noBuyers_payoff`: one firm alone cannot win buyers back.
* `noBuyers_isNash`: prices this high are a Nash equilibrium.
* `power_isSustainable_iff`: exactly when a common price can be sustained.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {n : ℕ} {a k δ : ℝ}

/-- If the others price at `S`, which is at least `n * a / (n - 1)`, a firm earns zero at any
price. -/
theorem noBuyers_payoff (hn : 2 ≤ n) (S x : {p : ℝ // 0 < p})
    (hS : n * a / ((n : ℝ) - 1) ≤ S.val) (i : Fin n) :
    (powerGame n a k).payoff i (Function.update (samePrice n S) i x) = 0 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [div_le_iff₀ (by linarith)] at hS
  rw [powerGame_deviation (by omega), max_eq_left, mul_zero]
  rw [sub_nonpos, le_div_iff₀ hn0]
  linarith [x.2]

/-- If every firm prices at `n * a / (n - 1)` or more, no firm gains by changing its price. -/
theorem noBuyers_isNash (hn : 2 ≤ n) (S : {p : ℝ // 0 < p})
    (hS : n * a / ((n : ℝ) - 1) ≤ S.val) : (powerGame n a k).IsNash (samePrice n S) := by
  rw [StrategicGame.isNash_iff]
  intro i x
  have h := noBuyers_payoff (k := k) hn S S hS i
  rw [show Function.update (samePrice n S) i S = samePrice n S from
    Function.update_eq_self i (samePrice n S)] at h
  rw [noBuyers_payoff hn S x hS, h]

/-- **Theorem 45:** some subgame-perfect equilibrium keeps the price `P` in every period iff the
inequality of Theorem 41 holds with cost in place of the Nash price. -/
theorem power_isSustainable_iff (hn : 2 ≤ n) (hk : 0 < k) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (P : {p : ℝ // 0 < p}) (hkP : k < P.val) (hPa : P.val < a) :
    IsSustainable (powerGame n a k) δ (samePrice n P) ↔
      P.val ^ 2 * (n * a - ((n : ℝ) - 1) * P.val + k) ^ 2 ≤
        4 * (((n : ℝ) - 1) * departureCap a k δ P.val k + P.val ^ 2) *
          (departureCap a k δ P.val k + k * (n * a - ((n : ℝ) - 1) * P.val)) := by
  have hn' : 0 < n := by omega
  refine ⟨departureCap_of_isSustainable hn' hk hδ0 hδ1 P hkP hPa, fun h => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have ha : 0 < a := P.2.trans hPa
  have hδ : 0 < 1 - δ := sub_pos.2 hδ1
  have hcap : departureCap a k δ P.val k = marketGain a k P.val / (1 - δ) := by
    rw [departureCap, show marketGain a k k = 0 by rw [marketGain, sub_self, zero_mul], mul_zero,
      sub_zero]
  have hD : 0 < departureCap a k δ P.val k := by
    rw [hcap]
    exact div_pos (mul_pos (sub_pos.2 hkP) (sub_pos.2 hPa)) hδ
  let S : {p : ℝ // 0 < p} := ⟨n * a / ((n : ℝ) - 1), by positivity⟩
  refine ⟨grimTrigger (samePrice n P) (samePrice n S),
    grimTrigger_isSubgamePerfect _ hδ0 hδ1 (noBuyers_isNash hn S le_rfl) fun i x => ?_,
    play_grimTrigger _ _⟩
  have hzero := noBuyers_payoff (k := k) hn S S le_rfl i
  rw [show Function.update (samePrice n S) i S = samePrice n S from
    Function.update_eq_self i (samePrice n S)] at hzero
  have hle := (deviation_le_iff hn' hk P hPa (hkP.trans hPa) hD i).2 h x
  rw [hcap, div_right_comm, le_div_iff₀ hδ, mul_comm] at hle
  rw [hzero, mul_zero, add_zero, samePrice_payoff hn', max_eq_right (sub_pos.2 hPa).le]
  exact hle

end Leancollusion

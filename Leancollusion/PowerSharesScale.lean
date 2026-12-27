/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PowerSharesNash
import Mathlib.Tactic

/-!
# Theorem 40: when the markup screen makes sense in the simulations

The markup screen reads `0` at the Nash price and `1` at the best common price, `(a + k) / 2`. That
scale only makes sense if the Nash price is the lower one. In the market of the regulator
simulations this holds iff `a + k < γ * (a - k)`, for any number of firms. Otherwise competing firms
charge at least the best common price, so a cartel would not raise prices.

With the default power `γ = 2` the condition is `3 * k < a`. For `γ ≤ 1` it never holds. That case
can occur: `use_enhanced_market_shares` multiplies the power by `0.4`, so the default becomes `0.8`.
The code also gives firms different qualities there, which the model leaves out.

This differs from the Cournot model, where the Nash price is always the lower one (Theorem 2). For
two firms and `γ = 2` the two Nash prices agree iff `a = 10 * k`, as in the default settings.

## Theorems

* `intensity_nash_lt_best_iff`: when the Nash price is below the best common price.
* `best_le_nash_of_intensity_le_one`: with a power of at most one, it never is.
* `nash_lt_best_iff`: the condition for the default power.
* `two_firms_nash_eq_cournot_iff`: when two firms charge the Cournot price.
* `three_firms_nash_eq`: the Nash price of three firms.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {n : ℕ} {a k γ : ℝ}

/-- **Theorem 40:** the Nash price is below the best common price iff customers react enough to
prices. The number of firms does not matter. -/
theorem intensity_nash_lt_best_iff (hn : 2 ≤ n) (hk : 0 < k) (hγ : 0 ≤ γ) (P : {p : ℝ // 0 < p})
    (hkP : k < P.val) (hPa : P.val < a) (hP : (intensityGame n γ a k).IsNash (samePrice n P)) :
    P.val < (a + k) / 2 ↔ a + k < γ * (a - k) := by
  have hn0 : 0 < n := by omega
  have hpos : 0 < ((n : ℝ) - 1) * (a - k) / 4 :=
    div_pos (mul_pos (sub_pos.2 (by exact_mod_cast hn)) (by linarith)) (by norm_num)
  rw [← priceGap_neg_iff hn0 hk hkP hPa ((intensity_isNash_iff hn0 hk hγ P hkP hPa).1 hP)
      (by linarith) (by linarith),
    show priceGap n γ a k ((a + k) / 2) = ((n : ℝ) - 1) * (a - k) / 4 * (a + k - γ * (a - k)) by
      unfold priceGap
      ring, ← sub_neg (a := a + k)]
  exact ⟨fun h => neg_of_mul_neg_right h hpos.le, mul_neg_of_pos_of_neg hpos⟩

/-- If the power is at most one, competing firms never charge less than the best common price. -/
theorem best_le_nash_of_intensity_le_one (hn : 2 ≤ n) (hk : 0 < k) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (P : {p : ℝ // 0 < p}) (hkP : k < P.val) (hPa : P.val < a)
    (hP : (intensityGame n γ a k).IsNash (samePrice n P)) : (a + k) / 2 ≤ P.val := by
  rw [← not_lt, intensity_nash_lt_best_iff hn hk hγ P hkP hPa hP, not_lt]
  linarith [mul_le_mul_of_nonneg_right hγ1 (by linarith : 0 ≤ a - k)]

/-- With the default power, the Nash price is below the best common price iff `a` is more than three
times cost. -/
theorem nash_lt_best_iff (hn : 2 ≤ n) (hk : 0 < k) (P : {p : ℝ // 0 < p}) (hkP : k < P.val)
    (hPa : P.val < a) (hP : (powerGame n a k).IsNash (samePrice n P)) :
    P.val < (a + k) / 2 ↔ 3 * k < a := by
  rw [← intensityGame_two] at hP
  rw [intensity_nash_lt_best_iff hn hk two_pos.le P hkP hPa hP]
  constructor <;> intro h <;> linarith

/-- Two firms charge the Cournot price iff `a` is ten times cost, as in the default settings. -/
theorem two_firms_nash_eq_cournot_iff (hk : 0 < k) (P : {p : ℝ // 0 < p}) (hkP : k < P.val)
    (hPa : P.val < a) (hP : (powerGame 2 a k).IsNash (samePrice 2 P)) :
    P.val = (a + 2 * k) / 3 ↔ a = 10 * k := by
  have hroot := (samePrice_isNash_iff two_pos hk P hkP hPa).1 hP
  have hval : priceGap 2 2 a k ((a + 2 * k) / 3) = (a - k) * (10 * k - a) / 9 := by
    unfold priceGap
    push_cast
    ring
  constructor
  · intro h
    rw [h, hval] at hroot
    have := (mul_eq_zero.1 ((div_eq_zero_iff.1 hroot).resolve_right (by norm_num))).resolve_left
      (by linarith)
    linarith
  · intro h
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · have := (priceGap_pos_iff two_pos hk hkP hPa hroot (by linarith) (by linarith)).2 hlt
      rw [hval, h] at this
      linarith
    · have := (priceGap_neg_iff two_pos hk hkP hPa hroot (by linarith) (by linarith)).2 hlt
      rw [hval, h] at this
      linarith

/-- Three firms charge `4 * k * a / (a + 3 * k)`. -/
theorem three_firms_nash_eq (hk : 0 < k) (P : {p : ℝ // 0 < p}) (hkP : k < P.val)
    (hPa : P.val < a) (hP : (powerGame 3 a k).IsNash (samePrice 3 P)) :
    P.val = 4 * k * a / (a + 3 * k) := by
  have hroot := (samePrice_isNash_iff three_pos hk P hkP hPa).1 hP
  rw [eq_div_iff (by linarith)]
  unfold priceGap at hroot
  push_cast at hroot
  linarith

end Leancollusion

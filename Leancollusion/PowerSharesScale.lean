/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PowerShares
import Mathlib.Tactic

/-!
# Theorem 40: when the markup screen makes sense in the simulations

The markup screen reads `0` at the Nash price and `1` at the best common price, `(a + k) / 2`. That
scale only makes sense if the Nash price is the lower one. In the default market of the regulator
simulations (Theorem 39) this holds iff `3 * k < a`, for any number of firms. If costs are higher,
competing firms charge more than the best common price, so a cartel would lower prices.

This differs from the Cournot model, where the Nash price is always the lower one (Theorem 2). For
two firms the two Nash prices agree iff `a = 10 * k`, which the default settings happen to satisfy.

## Theorems

* `root_lt_best_iff`: when a root of `priceGap` is below the best common price.
* `nash_lt_best_iff`: when the Nash price is below the best common price.
* `two_firms_nash_eq_cournot_iff`: when two firms charge the Cournot price.
* `three_firms_nash_eq`: the Nash price of three firms.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {n : ℕ} {a k : ℝ}

/-- A root of `priceGap` is below the best common price iff customers react enough to prices. -/
theorem root_lt_best_iff (hn : 2 ≤ n) (hk : 0 < k) {γ P : ℝ} (hkP : k < P) (hPa : P < a)
    (hP : priceGap n γ a k P = 0) : P < (a + k) / 2 ↔ a + k < γ * (a - k) := by
  have hpos : 0 < ((n : ℝ) - 1) * (a - k) / 4 :=
    div_pos (mul_pos (sub_pos.2 (by exact_mod_cast hn)) (by linarith)) (by norm_num)
  rw [← priceGap_neg_iff (by omega) hk hkP hPa hP (by linarith) (by linarith),
    show priceGap n γ a k ((a + k) / 2) = ((n : ℝ) - 1) * (a - k) / 4 * (a + k - γ * (a - k)) by
      unfold priceGap
      ring, ← sub_neg (a := a + k)]
  exact ⟨fun h => neg_of_mul_neg_right h hpos.le, mul_neg_of_pos_of_neg hpos⟩

/-- **Theorem 40:** the Nash price is below the best common price iff `a` is more than three times
cost. The number of firms does not matter. -/
theorem nash_lt_best_iff (hn : 2 ≤ n) (hk : 0 < k) (P : {p : ℝ // 0 < p}) (hkP : k < P.val)
    (hPa : P.val < a) (hP : (powerGame n a k).IsNash (samePrice n P)) :
    P.val < (a + k) / 2 ↔ 3 * k < a := by
  rw [root_lt_best_iff hn hk hkP hPa ((samePrice_isNash_iff (by omega) P hkP hPa).1 hP)]
  constructor <;> intro h <;> linarith

/-- Two firms charge the Cournot price iff `a` is ten times cost, as in the default settings. -/
theorem two_firms_nash_eq_cournot_iff (hk : 0 < k) (P : {p : ℝ // 0 < p}) (hkP : k < P.val)
    (hPa : P.val < a) (hP : (powerGame 2 a k).IsNash (samePrice 2 P)) :
    P.val = (a + 2 * k) / 3 ↔ a = 10 * k := by
  have hroot := (samePrice_isNash_iff two_pos P hkP hPa).1 hP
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
    have hC : (powerGame 2 a k).IsNash (samePrice 2 ⟨(a + 2 * k) / 3, by linarith⟩) :=
      (samePrice_isNash_iff two_pos _ (by linarith) (by linarith)).2 (by rw [hval, h]; ring)
    exact congrArg Subtype.val ((existsUnique_samePrice_isNash two_pos hk (by linarith)).unique
      ⟨hkP, hPa, hP⟩ ⟨by linarith, by linarith, hC⟩)

/-- Three firms charge `4 * k * a / (a + 3 * k)`. -/
theorem three_firms_nash_eq (hk : 0 < k) (P : {p : ℝ // 0 < p}) (hkP : k < P.val)
    (hPa : P.val < a) (hP : (powerGame 3 a k).IsNash (samePrice 3 P)) :
    P.val = 4 * k * a / (a + 3 * k) := by
  have hroot := (samePrice_isNash_iff three_pos P hkP hPa).1 hP
  rw [eq_div_iff (by linarith)]
  unfold priceGap at hroot
  push_cast at hroot
  linarith

end Leancollusion

/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.PowerSharesCollusion
public import Leancollusion.StickAndCarrot

/-!
# Theorem 46: short price wars in the simulations' market

After any departure from the price `P`, every firm charges `R` for one period and then goes back to
`P`. Departing from the price war restarts it. This works if two inequalities hold, one for each
phase, like the one of Theorem 41.

Unlike the threat of Theorem 45, a price war needs no price above `a`, which is where the
simulations cap prices by default. They also limit how far a price moves in one period, which is
left out here.

## Definitions

* `warValue`: what the firms are worth together when a price war starts.

## Theorems

* `power_priceWar_isSustainable`: when one period of low prices sustains the price `P`.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {n : ℕ} {a k δ : ℝ}

/-- What the firms are worth together from one period at the price `R` and then `P` forever. -/
def warValue (a k δ P R : ℝ) : ℝ := (1 - δ) * marketGain a k R + δ * marketGain a k P

/-- **Theorem 46:** one period at the price `R` after any departure sustains the price `P`, if one
inequality holds for departures from `P` and one for departures from `R`. -/
theorem power_priceWar_isSustainable (hn : 0 < n) (hk : 0 < k) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (P R : {p : ℝ // 0 < p}) (hPa : P.val < a) (hRa : R.val < a) (hka : k < a) {D V : ℝ}
    (hV : V = warValue a k δ P.val R.val) (hD : D = (marketGain a k P.val - δ * V) / (1 - δ))
    (hV0 : 0 < V) (hD0 : 0 < D)
    (hP : P.val ^ 2 * (n * a - ((n : ℝ) - 1) * P.val + k) ^ 2 ≤
      4 * (((n : ℝ) - 1) * D + P.val ^ 2) * (D + k * (n * a - ((n : ℝ) - 1) * P.val)))
    (hR : R.val ^ 2 * (n * a - ((n : ℝ) - 1) * R.val + k) ^ 2 ≤
      4 * (((n : ℝ) - 1) * V + R.val ^ 2) * (V + k * (n * a - ((n : ℝ) - 1) * R.val))) :
    IsSustainable (powerGame n a k) δ (samePrice n P) := by
  have hδ : 0 < 1 - δ := sub_pos.2 hδ1
  have hpay : ∀ (Q : {p : ℝ // 0 < p}), Q.val < a → ∀ i,
      (powerGame n a k).payoff i (samePrice n Q) = marketGain a k Q.val / n := by
    intro Q hQ i
    rw [samePrice_payoff hn, max_eq_right (sub_pos.2 hQ).le, marketGain]
  have hstick : ∀ i, stickValue (powerGame n a k) δ (samePrice n P) (samePrice n R) i = V / n := by
    intro i
    rw [stickValue, hpay P hPa, hpay R hRa, hV, warValue]
    ring
  have hDmul : (1 - δ) * (D / n) + δ * (V / n) = marketGain a k P.val / n := by
    have : (1 - δ) * D = marketGain a k P.val - δ * V := by
      rw [hD]
      exact mul_div_cancel₀ _ hδ.ne'
    rw [← mul_div_assoc, this]
    ring
  refine ⟨stickAndCarrot (samePrice n P) (samePrice n R),
    stickAndCarrot_isSubgamePerfect _ hδ0 hδ1 (fun i x => ?_) (fun i x => ?_),
    play_stickAndCarrot _ _⟩
  · have hle := (deviation_le_iff hn hk P hPa hka hD0 i).2 hP x
    rw [hstick, hpay P hPa, ← hDmul]
    linarith [mul_le_mul_of_nonneg_left hle hδ.le]
  · have hle := (deviation_le_iff hn hk R hRa hka hV0 i).2 hR x
    rw [hstick]
    linarith [mul_le_mul_of_nonneg_left hle hδ.le]

end Leancollusion

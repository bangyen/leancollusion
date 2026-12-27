/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.MeasurementError
import Mathlib.Tactic

/-!
# Theorem 35: how much error a screen can bear

An authority flags a market when its markup screen reads more than a threshold. It only knows the
demand intercept up to an error of `η` and the marginal cost up to one of `ε`. A useful threshold
flags the monopoly price and never flags the Nash price, whatever the true values are.

Such a threshold exists iff `(n + 3) * η + (3 * n + 1) * ε < (n - 1) * (a' - k')`, where `a'` and
`k'` are the estimates. With costs alone in doubt, an error of `(n - 1) / (3 * n + 1)` of the margin
`a' - k'` is too much. That is one seventh for two firms, and less than one third for any number.

This only asks the screen to tell full collusion from competition. Firms that collude in part are
harder to find. The slope of demand does not matter, and the price is observed exactly.

## Definitions

* `SeparatesWithin`: a threshold that tells the two prices apart for all possible true values.

## Theorems

* `estimatedScreen_nash_price`: the reading at the Nash price, from the two errors.
* `estimatedScreen_monopoly_price`: the reading at the monopoly price, from the two errors.
* `exists_threshold_iff`: when a useful threshold exists.
-/

@[expose] public section

namespace Leancollusion

variable {n : ℕ} {a' k' η ε : ℝ}

/-- For all true values within `η` and `ε` of the estimates, the screen reads at most `τ` at the
Nash price and more than `τ` at the monopoly price. -/
def SeparatesWithin (n : ℕ) (a' k' η ε τ : ℝ) : Prop :=
  ∀ a k, |a - a'| ≤ η → |k - k'| ≤ ε →
    estimatedScreen n a' k' ((a + n * k) / ((n : ℝ) + 1)) ≤ τ ∧
      τ < estimatedScreen n a' k' ((a + k) / 2)

/-- The reading at the true Nash price. -/
theorem estimatedScreen_nash_price (hn : 2 ≤ n) (hk : k' < a') (a k : ℝ) :
    estimatedScreen n a' k' ((a + n * k) / ((n : ℝ) + 1)) =
      2 * ((a - a') + n * (k - k')) / (((n : ℝ) - 1) * (a' - k')) := by
  rw [estimatedScreen_formula hn hk, mul_div_cancel₀ _ (by positivity)]
  ring

/-- The reading at the true monopoly price. -/
theorem estimatedScreen_monopoly_price (hn : 2 ≤ n) (hk : k' < a') (a k : ℝ) :
    estimatedScreen n a' k' ((a + k) / 2) =
      (((n : ℝ) - 1) * (a' - k') + ((n : ℝ) + 1) * ((a - a') + (k - k'))) /
        (((n : ℝ) - 1) * (a' - k')) := by
  rw [estimatedScreen_formula hn hk]
  ring

/-- **Theorem 35:** some threshold tells the monopoly price from the Nash price, for all true values
within `η` and `ε` of the estimates, iff the errors are small enough. -/
theorem exists_threshold_iff (hn : 2 ≤ n) (hk : k' < a') (hη : 0 ≤ η) (hε : 0 ≤ ε) :
    (∃ τ, SeparatesWithin n a' k' η ε τ) ↔
      ((n : ℝ) + 3) * η + (3 * n + 1) * ε < ((n : ℝ) - 1) * (a' - k') := by
  have hD : 0 < ((n : ℝ) - 1) * (a' - k') :=
    mul_pos (sub_pos.2 (by exact_mod_cast hn)) (sub_pos.2 hk)
  constructor
  · rintro ⟨τ, h⟩
    -- Compare the largest reading of competitive firms with the smallest of a monopoly.
    have h1 := (h (a' + η) (k' + ε) (by rw [add_sub_cancel_left, abs_of_nonneg hη])
      (by rw [add_sub_cancel_left, abs_of_nonneg hε])).1
    have h2 := (h (a' - η) (k' - ε) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hη])
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hε])).2
    rw [estimatedScreen_nash_price hn hk] at h1
    rw [estimatedScreen_monopoly_price hn hk] at h2
    have := (div_lt_div_iff_of_pos_right hD).1 (h1.trans_lt h2)
    linarith
  · intro h
    refine ⟨2 * (η + n * ε) / (((n : ℝ) - 1) * (a' - k')), fun a k ha hk' => ?_⟩
    rw [abs_le] at ha hk'
    rw [estimatedScreen_nash_price hn hk, estimatedScreen_monopoly_price hn hk,
      div_le_div_iff_of_pos_right hD, div_lt_div_iff_of_pos_right hD]
    have h1 := mul_le_mul_of_nonneg_left hk'.2 n.cast_nonneg
    have h2 := mul_le_mul_of_nonneg_left (add_le_add ha.1 hk'.1)
      (show (0 : ℝ) ≤ n + 1 by positivity)
    constructor <;> linarith

end Leancollusion

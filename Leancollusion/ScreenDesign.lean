/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PriceNoise
public import Leancollusion.ThresholdErrors
import Mathlib.Tactic

/-!
# Theorem 38: one threshold for wrong estimates and noisy prices

This joins Theorems 35 and 37. The screen uses estimates of demand and costs that may be off by `η`
and `ε`, and averages `T` noisy prices. If the errors are small enough for Theorem 35, one threshold
works for all possible true values, and both kinds of mistake become rare as `T` grows.

What the errors leave of the margin is
`errorMargin = (n - 1) * (a' - k') - (n + 3) * η - (3 * n + 1) * ε`. The number of periods needed
grows with the inverse of its square. So better estimates also save time.

As in those theorems, this is about telling the monopoly price from the Nash price, and the true
price is the same in every period.

## Definitions

* `errorMargin`: what the errors in the estimates leave of the margin.
* `robustThreshold`: the threshold halfway between the closest possible readings.

## Theorems

* `estimatedScreen_sub`: how the reading changes with the price.
* `robust_false_alarm_le`: how often firms at the Nash price are flagged.
* `robust_missed_cartel_le`: how often firms at the monopoly price are not flagged.
-/

@[expose] public section

namespace Leancollusion

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : ℕ → Ω → ℝ} {n T : ℕ} {a a' k k' η ε v ρ : ℝ}

/-- What errors of `η` in demand and `ε` in costs leave of the margin. By Theorem 35 some threshold
works iff it is positive. -/
noncomputable def errorMargin (n : ℕ) (a' k' η ε : ℝ) : ℝ :=
  ((n : ℝ) - 1) * (a' - k') - (((n : ℝ) + 3) * η + (3 * n + 1) * ε)

/-- The threshold halfway between the highest reading at a possible Nash price and the lowest one at
a possible monopoly price. -/
noncomputable def robustThreshold (n : ℕ) (a' k' η ε : ℝ) : ℝ :=
  (((n : ℝ) - 1) * (a' - k') + 2 * (η + n * ε) - ((n : ℝ) + 1) * (η + ε)) / 2 /
    (((n : ℝ) - 1) * (a' - k'))

/-- The reading is linear in the price. -/
theorem estimatedScreen_sub (hn : 2 ≤ n) (hk : k' < a') (p r : ℝ) :
    estimatedScreen n a' k' p - estimatedScreen n a' k' r =
      2 * ((n : ℝ) + 1) * (p - r) / (((n : ℝ) - 1) * (a' - k')) := by
  rw [estimatedScreen_formula hn hk, estimatedScreen_formula hn hk]
  ring

/-- **Theorem 38:** however the estimates are off within `η` and `ε`, `robustThreshold` rarely flags
firms at the Nash price. -/
theorem robust_false_alarm_le (hn : 2 ≤ n) (hk : k' < a') (hM : 0 < errorMargin n a' k' η ε)
    (ha : |a - a'| ≤ η) (hk' : |k - k'| ≤ ε)
    (hP : IsNoisyPrice μ P ((a + n * k) / ((n : ℝ) + 1)) v ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : 0 < T) :
    μ {ω | robustThreshold n a' k' η ε < estimatedScreen n a' k' (averagePrice P T ω)} ≤
      ENNReal.ofReal (longRunVariance v ρ /
        (T * (errorMargin n a' k' η ε / (4 * ((n : ℝ) + 1))) ^ 2)) := by
  have hD : 0 < ((n : ℝ) - 1) * (a' - k') :=
    mul_pos (sub_pos.2 (by exact_mod_cast hn)) (sub_pos.2 hk)
  refine (measure_mono fun ω hω => ?_).trans
    (averagePrice_error_le hP hρ0 hρ1 hT (div_pos hM (by positivity)))
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine le_trans ?_ (le_abs_self _)
  have hsub := estimatedScreen_sub hn hk (averagePrice P T ω) ((a + n * k) / ((n : ℝ) + 1))
  rw [estimatedScreen_nash_price hn hk, sub_eq_iff_eq_add, ← add_div] at hsub
  rw [hsub, robustThreshold, div_lt_div_iff_of_pos_right hD] at hω
  rw [div_le_iff₀ (by positivity), errorMargin]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hk').2 (n.cast_nonneg (α := ℝ)), (abs_le.1 ha).2]

/-- Nor does it often miss firms at the monopoly price. -/
theorem robust_missed_cartel_le (hn : 2 ≤ n) (hk : k' < a') (hM : 0 < errorMargin n a' k' η ε)
    (ha : |a - a'| ≤ η) (hk' : |k - k'| ≤ ε) (hP : IsNoisyPrice μ P ((a + k) / 2) v ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hT : 0 < T) :
    μ {ω | estimatedScreen n a' k' (averagePrice P T ω) ≤ robustThreshold n a' k' η ε} ≤
      ENNReal.ofReal (longRunVariance v ρ /
        (T * (errorMargin n a' k' η ε / (4 * ((n : ℝ) + 1))) ^ 2)) := by
  have hD : 0 < ((n : ℝ) - 1) * (a' - k') :=
    mul_pos (sub_pos.2 (by exact_mod_cast hn)) (sub_pos.2 hk)
  refine (measure_mono fun ω hω => ?_).trans
    (averagePrice_error_le hP hρ0 hρ1 hT (div_pos hM (by positivity)))
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine le_trans ?_ (neg_le_abs _)
  have hsub := estimatedScreen_sub hn hk (averagePrice P T ω) ((a + k) / 2)
  rw [estimatedScreen_monopoly_price hn hk, sub_eq_iff_eq_add, ← add_div] at hsub
  rw [hsub, robustThreshold, div_le_div_iff_of_pos_right hD] at hω
  rw [div_le_iff₀ (by positivity), errorMargin]
  linarith [mul_le_mul_of_nonneg_left (add_le_add (abs_le.1 ha).1 (abs_le.1 hk').1)
    (show (0 : ℝ) ≤ n + 1 by positivity)]

end Leancollusion

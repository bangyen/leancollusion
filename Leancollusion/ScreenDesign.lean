/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.PriceNoise
public import Leancollusion.ThresholdErrors

/-!
# Theorem 38: one threshold for wrong estimates and noisy prices

This joins Theorems 35 and 37. The screen uses estimates of demand and costs that may be off by `η`
and `ε`, and averages `T` noisy prices. It should find every cartel whose true reading is at least
`s`. If the errors are small enough for Theorem 35, one threshold works for all possible true
values, and both kinds of mistake become rare as `T` grows.

The number of periods needed grows with the inverse square of `errorMargin`, which is what the
errors leave of the margin. So better estimates also save time, and milder collusion takes longer to
find. As in Theorem 37, the true price is the same in every period.

## Definitions

* `errorMargin`: what the errors in the estimates leave of the margin.
* `robustThreshold`: the threshold halfway between the closest possible readings.

## Theorems

* `estimatedScreen_sub`: how the reading changes with the price.
* `robust_false_alarm_le`: how often firms at the Nash price are flagged.
* `robust_missed_cartel_le`: how often a cartel is not flagged.
-/

@[expose] public section

namespace Leancollusion

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : ℕ → Ω → ℝ} {n T : ℕ} {a a' k k' η ε s r v ρ : ℝ}

/-- What errors of `η` in demand and `ε` in costs leave of the margin, for finding true readings of
at least `s`. By Theorem 35 some threshold works iff it is positive. -/
noncomputable def errorMargin (n : ℕ) (a' k' η ε s : ℝ) : ℝ :=
  s * (((n : ℝ) - 1) * (a' - k')) -
    ((((n : ℝ) - 1) * s + 4) * η + (4 * n - ((n : ℝ) - 1) * s) * ε)

/-- The threshold halfway between the highest possible reading at the Nash price and the lowest one
at a true reading of `s`. -/
noncomputable def robustThreshold (n : ℕ) (a' k' η ε s : ℝ) : ℝ :=
  (2 * (η + n * ε) + errorMargin n a' k' η ε s / 2) / (((n : ℝ) - 1) * (a' - k'))

/-- The reading is linear in the price. -/
theorem estimatedScreen_sub (hn : 2 ≤ n) (hk : k' < a') (p r : ℝ) :
    estimatedScreen n a' k' p - estimatedScreen n a' k' r =
      2 * ((n : ℝ) + 1) * (p - r) / (((n : ℝ) - 1) * (a' - k')) := by
  rw [estimatedScreen_formula hn hk, estimatedScreen_formula hn hk]
  ring

/-- **Theorem 38:** however the estimates are off within `η` and `ε`, `robustThreshold` rarely flags
firms at the Nash price. -/
theorem robust_false_alarm_le (hn : 2 ≤ n) (hk : k' < a') (hM : 0 < errorMargin n a' k' η ε s)
    (ha : |a - a'| ≤ η) (hk' : |k - k'| ≤ ε)
    (hP : IsNoisyPrice μ P (priceAtReading n a k 0) v ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : 0 < T) :
    μ {ω | robustThreshold n a' k' η ε s < estimatedScreen n a' k' (averagePrice P T ω)} ≤
      ENNReal.ofReal (longRunVariance v ρ /
        (T * (errorMargin n a' k' η ε s / (4 * ((n : ℝ) + 1))) ^ 2)) := by
  have hD : 0 < ((n : ℝ) - 1) * (a' - k') :=
    mul_pos (sub_pos.2 (by exact_mod_cast hn)) (sub_pos.2 hk)
  refine (measure_mono fun ω hω => ?_).trans
    (averagePrice_error_le hP hρ0 hρ1 hT (div_pos hM (by positivity)))
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine le_trans ?_ (le_abs_self _)
  have hsub := estimatedScreen_sub hn hk (averagePrice P T ω) (priceAtReading n a k 0)
  rw [estimatedScreen_priceAtReading hn hk, sub_eq_iff_eq_add, ← add_div] at hsub
  rw [hsub, robustThreshold, div_lt_div_iff_of_pos_right hD] at hω
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hk').2 (n.cast_nonneg (α := ℝ)), (abs_le.1 ha).2]

/-- Nor does it often miss firms whose true reading is at least `s`. -/
theorem robust_missed_cartel_le (hn : 2 ≤ n) (hk : k' < a') (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hM : 0 < errorMargin n a' k' η ε s) (ha : |a - a'| ≤ η) (hk' : |k - k'| ≤ ε) (hr : s ≤ r)
    (hP : IsNoisyPrice μ P (priceAtReading n a k r) v ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : 0 < T) :
    μ {ω | estimatedScreen n a' k' (averagePrice P T ω) ≤ robustThreshold n a' k' η ε s} ≤
      ENNReal.ofReal (longRunVariance v ρ /
        (T * (errorMargin n a' k' η ε s / (4 * ((n : ℝ) + 1))) ^ 2)) := by
  have hD : 0 < ((n : ℝ) - 1) * (a' - k') :=
    mul_pos (sub_pos.2 (by exact_mod_cast hn)) (sub_pos.2 hk)
  refine (measure_mono fun ω hω => ?_).trans
    (averagePrice_error_le hP hρ0 hρ1 hT (div_pos hM (by positivity)))
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine le_trans ?_ (neg_le_abs _)
  have hsub := estimatedScreen_sub hn hk (averagePrice P T ω) (priceAtReading n a k r)
  rw [estimatedScreen_priceAtReading hn hk, sub_eq_iff_eq_add, ← add_div] at hsub
  rw [hsub, robustThreshold, div_le_div_iff_of_pos_right hD] at hω
  rw [div_le_iff₀ (by positivity)]
  have hlow := lowest_reading_le hn ((abs_nonneg _).trans ha) ((abs_nonneg _).trans hk') hs0 hs1
    (sub_pos.1 hM) ha hk' hr
  unfold errorMargin at hω ⊢
  linarith

end Leancollusion

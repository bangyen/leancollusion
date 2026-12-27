/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion
import Mathlib.Tactic

/-!
# What a screen can and cannot do

Theorems 33, 35 to 38 and 40 for two firms. The Nash price is 40 and the monopoly price is 55.
-/

@[expose] public section

namespace LeancollusionExamples

open Leancollusion MathEconLib.Competition.Cournot

/-- Theorem 33: at a price of 47.5 the screen reads one half, and the two firms together earn 168.75
more than at the Nash equilibrium. That is three quarters of the 225 from full collusion. -/
example (q : Fin 2 → {q : ℝ // 0 ≤ q}) (hq : ∑ i, (q i).val = 52.5) :
    ∑ i, (game 2 100 1 10).payoff i q - (2 : ℕ) * nashProfit 2 100 1 10 = 168.75 := by
  rw [industry_gain (s := 1 / 2) (by norm_num) (by norm_num) le_rfl q (by
    rw [hq]
    norm_num [markupScreen, nashTotalQuantity, symmetricQuantity, monopolyQuantity])]
  norm_num [collusiveProfit, nashProfit]

/-- Theorem 36: at that price buyers lose 54 percent of what they would lose at a price of 55. -/
example : buyerLoss 2 100 1 10 52.5 =
    15 / 28 * buyerLoss 2 100 1 10 (monopolyQuantity 100 1 10) := by
  rw [buyerLoss_eq (s := 1 / 2) (by norm_num) (by norm_num) le_rfl
    (by norm_num [markupScreen, nashTotalQuantity, symmetricQuantity, monopolyQuantity])]
  norm_num

/-- Theorem 35: if demand is known and costs are known to within 12, some threshold finds full
collusion. -/
example : ∃ τ, SeparatesWithin 2 100 10 0 12 1 τ :=
  (exists_threshold_iff le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl).2
    (by norm_num)

/-- Theorem 35: if costs are only known to within 13, none does. -/
example : ¬ ∃ τ, SeparatesWithin 2 100 10 0 13 1 τ := by
  rw [exists_threshold_iff le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl]
  norm_num

/-- Theorem 35: if costs are known to within 5, a cartel can keep its true reading at `8 / 19`. By
Theorem 33 that is worth about two thirds of full collusion. -/
example : smallestReading 2 100 10 0 5 = 8 / 19 ∧ (66 : ℝ) / 100 < 8 / 19 * (2 - 8 / 19) := by
  norm_num [smallestReading]

/-- Theorem 37: if the noise is independent and has a standard deviation of 5, nine periods keep the
chance of either error below 5 percent. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {P Q : ℕ → Ω → ℝ} (hP : IsNoisyPrice μ P 40 25 0)
    (hQ : IsNoisyPrice μ Q 55 25 0) :
    μ {ω | 1 / 2 < markupScreen (averagePrice P 9 ω) 40 55} ≤ ENNReal.ofReal (5 / 100) ∧
      μ {ω | markupScreen (averagePrice Q 9 ω) 40 55 ≤ 1 / 2} ≤ ENNReal.ofReal (5 / 100) :=
  enough_periods hP hQ le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [longRunVariance])

/-- Theorem 37: if half of it carries over to the next period, 27 periods are enough. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {P Q : ℕ → Ω → ℝ} (hP : IsNoisyPrice μ P 40 25 (1 / 2))
    (hQ : IsNoisyPrice μ Q 55 25 (1 / 2)) :
    μ {ω | 1 / 2 < markupScreen (averagePrice P 27 ω) 40 55} ≤ ENNReal.ofReal (5 / 100) ∧
      μ {ω | markupScreen (averagePrice Q 27 ω) 40 55 ≤ 1 / 2} ≤ ENNReal.ofReal (5 / 100) :=
  enough_periods hP hQ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [longRunVariance])

/-- Theorem 38: if costs are only known to within 5, a threshold of `19 / 36` finds full collusion,
but now it takes 24 periods of independent noise to keep false alarms below 5 percent. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {P : ℕ → Ω → ℝ} {k : ℝ} (hk : |k - 10| ≤ 5)
    (hP : IsNoisyPrice μ P (priceAtReading 2 100 k 0) 25 0) :
    μ {ω | 19 / 36 < estimatedScreen 2 100 10 (averagePrice P 24 ω)} ≤
      ENNReal.ofReal (5 / 100) := by
  have h := robust_false_alarm_le (a' := 100) (η := 0) (s := 1) (T := 24) le_rfl (by norm_num)
    (by norm_num [errorMargin]) (by norm_num) hk hP le_rfl (by norm_num) (by norm_num)
  rw [show robustThreshold 2 100 10 0 5 1 = 19 / 36 by
    norm_num [robustThreshold, errorMargin]] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by norm_num [longRunVariance, errorMargin]))

/-- Theorem 38: to find every cartel with a true reading of one half or more, the same guarantee
takes 1280 periods. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {P : ℕ → Ω → ℝ} {k r : ℝ} (hk : |k - 10| ≤ 5)
    (hr : 1 / 2 ≤ r) (hP : IsNoisyPrice μ P (priceAtReading 2 100 k r) 25 0) :
    μ {ω | estimatedScreen 2 100 10 (averagePrice P 1280 ω) ≤
      robustThreshold 2 100 10 0 5 (1 / 2)} ≤ ENNReal.ofReal (5 / 100) := by
  have h := robust_missed_cartel_le (a' := 100) (η := 0) (T := 1280) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [errorMargin]) (by norm_num) hk hr hP le_rfl
    (by norm_num) (by norm_num)
  exact h.trans (ENNReal.ofReal_le_ofReal (by norm_num [longRunVariance, errorMargin]))

/-- Theorem 40: in the simulations' market with a cost of 40, two competing firms charge more than
the best common price of 70. -/
example (P : {p : ℝ // 0 < p}) (h40 : 40 < P.val) (h100 : P.val < 100)
    (hP : (powerGame 2 100 40).IsNash (samePrice 2 P)) : 70 < P.val := by
  have h := priceGap_pos_iff two_pos (by norm_num) h40 h100
    ((samePrice_isNash_iff two_pos P h40 h100).1 hP) (x := 70) (by norm_num) (by norm_num)
  exact h.1 (by norm_num [priceGap])

end LeancollusionExamples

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

Theorems 33 and 35 to 37 for two firms. The Nash price is 40 and the monopoly price is 55.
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

/-- Theorem 35: if demand is known and costs are known to within 12, some threshold works. -/
example : ∃ τ, SeparatesWithin 2 100 10 0 12 τ :=
  (exists_threshold_iff le_rfl (by norm_num) le_rfl (by norm_num)).2 (by norm_num)

/-- Theorem 35: if costs are only known to within 13, none does. -/
example : ¬ ∃ τ, SeparatesWithin 2 100 10 0 13 τ := by
  rw [exists_threshold_iff le_rfl (by norm_num) le_rfl (by norm_num)]
  norm_num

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

end LeancollusionExamples

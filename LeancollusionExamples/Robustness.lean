/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Leancollusion
import Mathlib.Tactic

/-!
# Other markets and imperfect information

Theorems 16, 21, 22 and 24 to 26.
-/

namespace LeancollusionExamples

open Filter Leancollusion MathEconLib.Competition.Cournot

/-- Theorem 16: three firms that compete in prices can sustain the monopoly price of 55 at
`δ = 7 / 10`. -/
example : ∃ σ : ∀ i : Fin 3, RepeatedStrategy (fun _ => ℝ) i,
    IsSubgamePerfect (bertrandGame 3 100 1 10) (7 / 10) σ ∧
      ∀ t, play σ [] t = commonPrice 3 55 := by
  rw [bertrand_sustainable_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

/-- Theorem 16: at `δ = 3 / 5` they cannot even sustain a price of 11. -/
example : ¬ ∃ σ : ∀ i : Fin 3, RepeatedStrategy (fun _ => ℝ) i,
    IsSubgamePerfect (bertrandGame 3 100 1 10) (3 / 5) σ ∧
      ∀ t, play σ [] t = commonPrice 3 11 := by
  rw [bertrand_sustainable_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

/-- Theorem 21: firms with costs of 10 and 16 can agree on 20 each at `δ = 9 / 10`, if threats need
not be credible. -/
example : ∃ σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
    IsRepeatedNash (unequalGame 2 100 1 ![10, 16]) (9 / 10) σ ∧
      ∀ t, play σ [] t = fun _ => ⟨20, by norm_num⟩ := by
  rw [sustainable_iff (by norm_num) le_rfl (by norm_num) (by norm_num)]
  intro i
  fin_cases i <;> norm_num [bestDeviationProfit, unequalGame, profit, Fin.sum_univ_two]

/-- Theorem 22: grim trigger works for two firms at `δ = 3 / 5` if cheating is noticed at once, and
not if it is noticed one period late. -/
example : IsRepeatedNash (game 2 100 1 10) (3 / 5) (delayedTrigger 0
      (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num))
      (symmetricProfile 2 100 1 10 (by norm_num) (by norm_num))) ∧
    ¬ IsRepeatedNash (game 2 100 1 10) (3 / 5) (delayedTrigger 1
      (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num))
      (symmetricProfile 2 100 1 10 (by norm_num) (by norm_num))) := by
  rw [slow_detection_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num),
    slow_detection_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)]
  norm_num [criticalDiscount]

/-- Theorem 24: with false alarms and missed departures of one in ten, two firms need
`δ = 18 / 29`, about 0.62, in place of `9 / 17`. -/
example : noisyDiscount 2 (1 / 10) (9 / 10) = 18 / 29 := by norm_num [noisyDiscount]

/-- Theorem 24: so at `δ = 7 / 10` no plan of departures pays the first firm. -/
example (x : ℕ → {q : ℝ // 0 ≤ q}) :
    averagePayoff (7 / 10) (noisyPayoff (1 / 10) (9 / 10) (nashProfit 2 100 1 10)
      (fun y => (game 2 100 1 10).payoff 0 (Function.update
        (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num)) 0 y))
          (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) 0) x) ≤
    averagePayoff (7 / 10) (noisyPayoff (1 / 10) (9 / 10) (nashProfit 2 100 1 10)
      (fun y => (game 2 100 1 10).payoff 0 (Function.update
        (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num)) 0 y))
          (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) 0)
            fun _ => collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) 0) :=
  (noisy_collusion_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0).2 (by norm_num [noisyDiscount]) x

/-- Theorem 25: at `δ = 1 / 10` two firms cannot always earn the monopoly profit, even if one coin
toss at the start decides what they do. -/
example : ¬ ∃ σ : Bool → ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
    IsRandomNash (game 2 100 1 10) (1 / 10) (fun _ => 1 / 2) σ ∧
      ∀ s : Bool, 0 < (1 / 2 : ℝ) → ∀ t,
      ∑ i, (game 2 100 1 10).payoff i (play (σ s) [] t) =
        (2 : ℕ) * collusiveProfit 2 100 1 10 := by
  rw [random_collusion_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (fun _ => by norm_num) (by norm_num)]
  norm_num [leastDiscount]

/-- Theorem 26: with the same noise, price wars of five periods are enough at `δ = 9 / 10`. -/
example (x : List Bool → {q : ℝ // 0 ≤ q}) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N in atTop,
    horizonValue (9 / 10) (1 / 10) (9 / 10) (nashProfit 2 100 1 10) 5
      (fun y => (game 2 100 1 10).payoff 0 (Function.update
        (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num)) 0 y))
          (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) 0) x N [] ≤
      temporaryValue (9 / 10) (1 / 10) (collusiveProfit 2 100 1 10) (nashProfit 2 100 1 10) 5 + ε :=
  (price_war_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 0).2 (by norm_num) x ε hε

end LeancollusionExamples

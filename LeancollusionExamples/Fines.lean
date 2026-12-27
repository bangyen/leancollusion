/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion
import Mathlib.Tactic

/-!
# An authority that looks for cartels

Theorems 31, 33 and 34 for two firms. In Theorems 31 and 34 they have `δ = 9 / 10` and are
found with probability `1 / 5` in each period. Each earns 900 per period at the
Nash equilibrium and 1012.5 by colluding.
-/

@[expose] public section

namespace LeancollusionExamples

open Leancollusion MathEconLib.Competition.Cournot

/-- Theorem 31: without fines, they still collude. -/
example (i : Fin 2) (x : ℕ → {q : ℝ // 0 ≤ q}) :
    averagePayoff (9 / 10) (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 0 i x) ≤
      averagePayoff (9 / 10) (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 0 i
        fun _ => collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) i) :=
  (enforced_collusion_no_fine (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) i).2 (by norm_num [criticalDiscount]) x

/-- Theorem 31: a fine of 500 for each firm deters them. -/
example (i : Fin 2) :
    ¬ ∀ x, averagePayoff (9 / 10)
        (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 500 i x) ≤
      averagePayoff (9 / 10) (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 500 i
        fun _ => collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) i) := by
  rw [enforced_collusion_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num [criticalDiscount, deviationProfit, nashProfit]

/-- Theorem 31: a fine of 562.5 deters them however patient they are. -/
example (i : Fin 2) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ ∀ x, averagePayoff δ
        (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 562.5 i x) ≤
      averagePayoff δ (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 562.5 i
        fun _ => collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) i) :=
  fine_deters (by norm_num) (by norm_num) le_rfl hδ0 hδ1 (by norm_num) (by norm_num) i
    (by norm_num [collusiveProfit, nashProfit])

/-- Theorem 34: a fine of 250 is not enough without leniency. -/
example (i : Fin 2) (x : ℕ → {q : ℝ // 0 ≤ q}) :
    averagePayoff (9 / 10)
        (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 250 i x) ≤
      averagePayoff (9 / 10) (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 250 i
        fun _ => collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) i) :=
  (enforced_collusion_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) i).2
      (by norm_num [criticalDiscount, deviationProfit, nashProfit]) x

/-- Theorem 34: it is enough if a firm that departs is spared the fine. -/
example (i : Fin 2) :
    ¬ ∀ x, averagePayoff (9 / 10)
        (lenientPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 250 i x) ≤
      averagePayoff (9 / 10) (lenientPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 250 i
        fun _ => collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) i) := by
  rw [lenient_collusion_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)]
  norm_num [criticalDiscount, deviationProfit, nashProfit]

/-- Theorem 33: at a price of 47.5 the screen reads one half, and the two firms together earn 168.75
more than at the Nash equilibrium. That is three quarters of the 225 from full collusion. -/
example (q : Fin 2 → {q : ℝ // 0 ≤ q}) (hq : ∑ i, (q i).val = 52.5) :
    ∑ i, (game 2 100 1 10).payoff i q - (2 : ℕ) * nashProfit 2 100 1 10 = 168.75 := by
  rw [industry_gain (s := 1 / 2) (by norm_num) (by norm_num) le_rfl q (by
    rw [hq]
    norm_num [markupScreen, nashTotalQuantity, symmetricQuantity, monopolyQuantity])]
  norm_num [collusiveProfit, nashProfit]

end LeancollusionExamples

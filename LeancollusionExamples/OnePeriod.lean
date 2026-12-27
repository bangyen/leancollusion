/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion
import Mathlib.Tactic

/-!
# Markets without a long future

Theorems 1, 2, 14, 15, 18 and 23 for two firms.

## Definitions

* `coin`: a fair coin between producing 20 and 40.
-/

@[expose] public section

namespace LeancollusionExamples

open Leancollusion MathEconLib.Competition.Cournot

/-- Theorem 1: two firms that produce 20 and 40 are not in equilibrium, although they produce the
Nash total of 60. -/
example : ¬ (game 2 100 1 10).IsNash ![⟨20, by norm_num⟩, ⟨40, by norm_num⟩] := by
  rw [game_isNash_iff (by norm_num) (by norm_num)]
  intro h
  have := congrArg Subtype.val (congrFun h 0)
  norm_num [symmetricProfile, symmetricQuantity] at this

/-- Theorem 1: in any equilibrium each of them produces 30. -/
example (q : Fin 2 → {q : ℝ // 0 ≤ q}) (hq : (game 2 100 1 10).IsNash q) (i : Fin 2) :
    (q i).val = 30 := by
  rw [(game_isNash_iff (by norm_num) (by norm_num) q).1 hq]
  norm_num [symmetricProfile, symmetricQuantity]

/-- Theorem 2: a price of 55 is the monopoly price, and the screen reads 1. The Nash price is 40. -/
example : markupScreen 55 40 55 = 1 ∧
    (100 : ℝ) - 1 * nashTotalQuantity 2 100 1 10 = 40 ∧
      (100 : ℝ) - 1 * monopolyQuantity 100 1 10 = 55 := by
  norm_num [markupScreen, nashTotalQuantity, symmetricQuantity, monopolyQuantity]

/-- Theorem 2: the screen reads 1 at the monopoly price. -/
example : markupScreen ((100 : ℝ) - 1 * monopolyQuantity 100 1 10)
    (100 - 1 * nashTotalQuantity 2 100 1 10) (100 - 1 * monopolyQuantity 100 1 10) = 1 :=
  screen_monopoly_one (by norm_num) (by norm_num) le_rfl

/-- Theorem 2: monopoly output is below Nash output. -/
example : monopolyQuantity 100 1 10 < nashTotalQuantity 2 100 1 10 :=
  monopoly_gap (by norm_num) (by norm_num) le_rfl

/-- Theorem 14: if costs are 10 but are thought to be 9, two competitive firms read `4 / 91`. -/
example : estimatedScreen 2 100 9 ((100 + (2 : ℕ) * 10) / (((2 : ℕ) : ℝ) + 1)) = 4 / 91 := by
  rw [estimatedScreen_nash le_rfl (by norm_num) (by norm_num)]
  norm_num [screenShift]

/-- Theorem 15: with costs of 10 and 16, the firms produce 32 and 26 in any equilibrium. -/
example (q : Fin 2 → {q : ℝ // 0 ≤ q}) (hq : (unequalGame 2 100 1 ![10, 16]).IsNash q) :
    (q 0).val = 32 ∧ (q 1).val = 26 := by
  have h0 : ∀ i, 0 ≤ unequalQuantity 2 100 1 ![10, 16] i := by
    intro i
    fin_cases i <;> norm_num [unequalQuantity, Fin.sum_univ_two]
  rw [(unequal_isNash_iff (by norm_num) h0 q).1 hq]
  norm_num [unequalQuantity, Fin.sum_univ_two]

/-- Theorem 15: a firm with costs of 70 cannot compete with one with costs of 10. In the only
equilibrium it produces nothing, and the other firm produces the monopoly output of 45. -/
example (q : Fin 2 → {q : ℝ // 0 ≤ q}) (hq : (unequalGame 2 100 1 ![10, 70]).IsNash q) :
    q = ![⟨45, by norm_num⟩, ⟨0, le_rfl⟩] := by
  refine unequal_isNash_unique (by norm_num) hq ((unequal_isNash_iff_firstOrder
    (by norm_num) _).2 fun i => ?_)
  fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- Theorem 15: a screen that uses the average cost of 13 reads 0 there. -/
example (q : Fin 2 → {q : ℝ // 0 ≤ q}) (hq : (unequalGame 2 100 1 ![10, 16]).IsNash q) :
    estimatedScreen 2 100 (averageCost 2 ![10, 16]) (100 - 1 * ∑ i, (q i).val) = 0 := by
  refine unequal_screen_nash (by norm_num) (by norm_num) (fun i => ?_) hq
  fin_cases i <;> norm_num [unequalQuantity, Fin.sum_univ_two]

/-- Theorem 18: if they know that they meet ten times, two firms produce 30 each from the start,
however patient they are. -/
example (δ : ℝ) (hδ : 0 ≤ δ) (σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i)
    (hσ : IsFiniteSubgamePerfect (game 2 100 1 10) δ 10 σ) (i : Fin 2) : (σ i []).val = 30 := by
  have h := (game_isFiniteSubgamePerfect_iff (by norm_num) (by norm_num) hδ).1 hσ [] (by norm_num)
  have := congrArg Subtype.val (congrFun h i)
  norm_num [symmetricProfile, symmetricQuantity] at this
  exact this

/-- A fair coin between producing 20 and 40. -/
noncomputable def coin : Lottery 2 where
  quantity := ![⟨20, by norm_num⟩, ⟨40, by norm_num⟩]
  prob := fun _ => 1 / 2
  prob_nonneg := fun _ => by norm_num
  prob_sum := by norm_num

/-- Theorem 23: two firms that each toss this coin are not in equilibrium, although each produces
the Nash quantity on average. -/
example : ¬ (lotteryGame 2 2 100 1 10).IsNash fun _ => coin := by
  rw [lottery_isNash_iff (by norm_num) (by norm_num)]
  intro h
  have := congrArg Subtype.val (h 0 0 (by norm_num [coin]))
  norm_num [coin, symmetricProfile, symmetricQuantity] at this

end LeancollusionExamples

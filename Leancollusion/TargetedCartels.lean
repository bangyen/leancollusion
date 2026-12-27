/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.SymmetricPunishment
public import Leancollusion.TwoPeriodPunishment
import Mathlib.Tactic

/-!
# Theorems 9 and 10: two to five firms do better by punishing the cheater

Theorem 8 finds how patient two to five firms must be if they always act alike. They need less
patience if the punishment depends on who cheated. In units of `(a - k) / b`, these punishments work
from `targetedDiscount` up:

| Firms | From   | Cheater       | Each other firm |
|-------|--------|---------------|-----------------|
| 2     | `9/56` | `1/12`        | `7/12`          |
| 3     | `4/15` | `0`, `0`      | `3/7`, `3/7`    |
| 4     | `3/8`  | `1/8`, `0`    | `5/16`, `1/4`   |
| 5     | `4/9`  | `2/15`, `0`   | `1/4`, `1/6`    |

With five firms this reaches the limit of Theorem 6, so that limit is exact for five firms or more.
For two to four firms these are not shown to be the best punishments.

## Definitions

* `targetedDiscount`: where the punishments in the table start to work.

## Theorems

* `targeted_sustainable`: the punishments in the table work.
* `two_firms_longer_punishment`: a two-period punishment that works from below `9 / 56`.
* `targetedDiscount_lt_stickDiscount`: they need less patience than any symmetric strategies.
* `targeted_beats_symmetric`: so they work where no symmetric strategies do.
* `collusion_sustainable_iff_of_five_le`: the exact threshold with at least five firms.

## References

* Dilip Abreu (1988), *On the Theory of Infinitely Repeated Games with Discounting*, Econometrica
  56(2), 383-396.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- For two to five firms, a discount factor from which punishing the cheater sustains collusion. -/
noncomputable def targetedDiscount : ℕ → ℝ
  | 2 => 9 / 56
  | 3 => 4 / 15
  | 4 => 3 / 8
  | _ => 4 / 9

/-- **Theorem 9:** two to five firms can share the monopoly output in a subgame-perfect equilibrium
from `targetedDiscount` up, by punishing the cheater. -/
theorem targeted_sustainable (hb : 0 < b) (hk : k ≤ a) (hn : 2 ≤ n) (hn5 : n ≤ 5)
    (hδ : targetedDiscount n ≤ δ) (hδ1 : δ < 1) :
    ∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk := by
  have hδ' : 0 < 1 - δ := sub_pos.mpr hδ1
  interval_cases n <;> simp only [targetedDiscount] at hδ
  all_goals have hδ0 : 0 ≤ δ := by linarith
  all_goals have h1 := mul_nonneg hδ'.le (sub_nonneg.mpr hδ)
  all_goals have h2 := mul_nonneg h1 hδ0
  all_goals have h3 := mul_nonneg hδ'.le hδ0
  · refine twoPeriod_sustainable (l₀ := 1 / 12) (h₀ := 7 / 12) (l₁ := 1 / 4) (h₁ := 1 / 4) hb hk
      (by norm_num) hδ0 hδ1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl
      ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> nlinarith
  · refine twoPeriod_sustainable (l₀ := 0) (h₀ := 3 / 7) (l₁ := 0) (h₁ := 3 / 7) hb hk
      (by norm_num) hδ0 hδ1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl
      ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> nlinarith
  · refine twoPeriod_sustainable (l₀ := 1 / 8) (h₀ := 5 / 16) (l₁ := 0) (h₁ := 1 / 4) hb hk
      (by norm_num) hδ0 hδ1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl
      ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> nlinarith
  · refine twoPeriod_sustainable (l₀ := 2 / 15) (h₀ := 1 / 4) (l₁ := 0) (h₁ := 1 / 6) hb hk
      (by norm_num) hδ0 hδ1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl
      ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> nlinarith

/-- A longer punishment does better for two firms: with two periods they can start from `3 / 19`,
below the `9 / 56` of Theorem 9. -/
theorem two_firms_longer_punishment (hb : 0 < b) (hk : k ≤ a) (hδ : 3 / 19 ≤ δ) (hδ1 : δ < 1) :
    ∃ σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game 2 a b k) δ σ ∧
        ∀ t, play σ [] t = collusiveProfile 2 a b k hb hk := by
  have hδ' : 0 < 1 - δ := sub_pos.mpr hδ1
  have hδ0 : 0 ≤ δ := by linarith
  have h1 := mul_nonneg hδ'.le (sub_nonneg.mpr hδ)
  have h2 := mul_nonneg h1 hδ0
  have h3 := mul_nonneg hδ'.le hδ0
  refine twoPeriod_sustainable (l₀ := 1 / 9) (h₀ := 16 / 27) (l₁ := 5 / 27) (h₁ := 41 / 108) hb hk
      (by norm_num) hδ0 hδ1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl
      ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> nlinarith

/-- Punishing the cheater needs strictly less patience than any strategies that treat all firms
alike. -/
theorem targetedDiscount_lt_stickDiscount (hn : 2 ≤ n) (hn5 : n ≤ 5) :
    targetedDiscount n < stickDiscount n := by
  interval_cases n <;> norm_num [targetedDiscount, stickDiscount]

/-- Between the two thresholds, punishing the cheater sustains the monopoly output, and no
strategies under which all firms always act alike do. -/
theorem targeted_beats_symmetric (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hn5 : n ≤ 5)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hδ : targetedDiscount n ≤ δ) (hδs : δ < stickDiscount n) :
    (∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) ∧
    ¬ ∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧ IsStronglySymmetric σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le :=
  ⟨targeted_sustainable hb hk.le hn hn5 hδ hδ1, fun h => not_le.mpr hδs
    ((symmetric_sustainable_iff hb hk hn hn5 hδ0 hδ1).1 h)⟩

/-- **Theorem 10:** with at least five firms, some subgame-perfect equilibrium shares the monopoly
output in every period iff `((n - 1) / (n + 1)) ^ 2 ≤ δ`. -/
theorem collusion_sustainable_iff_of_five_le (hb : 0 < b) (hk : k < a) (hn : 5 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) ↔ leastDiscount n ≤ δ := by
  rcases hn.eq_or_lt with rfl | hn
  · refine ⟨fun ⟨σ, hσ, hplay⟩ => leastDiscount_le_of_isRepeatedNash hb hk (by omega) hδ0 hδ1
      hσ.isRepeatedNash hplay, fun h => ?_⟩
    refine targeted_sustainable hb hk.le (by norm_num) le_rfl (le_trans (le_of_eq ?_) h) hδ1
    norm_num [targetedDiscount, leastDiscount]
  · exact collusion_sustainable_iff hb hk hn hδ0 hδ1

end Leancollusion

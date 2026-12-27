/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.SymmetricPunishment
import Leancollusion.ThreePeriodPunishment
import Mathlib.Tactic

/-!
# Theorems 9 and 10: two to five firms do better by punishing the cheater

Theorem 8 finds how patient two to five firms must be if they always act alike. They need less
patience if the punishment depends on who cheated. In units of `(a - k) / b`, these three-period
punishments work from `targetedDiscount` up. With five firms the last period is already collusion.

* 2 firms, from `11/70`: the cheater `71/625`, `3831/25000`, `19709/50000`, and the other
  `2971/5000`, `19679/50000`, `556/3125`.
* 3 firms, from `32/125`: the cheater `0`, `0`, `14/227`, and the others `102/227`, `88/227`,
  `62/227`.
* 4 firms, from `361/1000`: the cheater `13/153`, `0`, `1/102`, and the others `11/34`, `13/51`,
  `31/153`.
* 5 firms, from `4/9`: the cheater `2/15`, `0`, `1/10`, and the others `1/4`, `1/6`, `1/10`.

With five firms this reaches the limit of Theorem 6, so that limit is exact for five firms or more.
For two to four firms these are not the best punishments, but by Theorem 19 they are within one
percent of the best.

From Abreu (1988) this takes the form of the strategies, with a punishment for each firm. The
punishments themselves were found by numerical search and are proved to work here.

## Definitions

* `targetedDiscount`: where the punishments above start to work.

## Theorems

* `targeted_sustainable`: the punishments above work.
* `targetedDiscount_lt_stickDiscount`: they need less patience than any symmetric strategies.
* `targeted_beats_symmetric`: so they work where no symmetric strategies do.
* `collusion_sustainable_iff_of_five_le`: the exact threshold with at least five firms.

## References

* Dilip Abreu (1988), *On the Theory of Infinitely Repeated Games with Discounting*, Econometrica
  56(2), 383–396. [DOI: 10.2307/1911077](https://doi.org/10.2307/1911077).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- For two to five firms, a discount factor from which punishing the cheater sustains collusion. -/
noncomputable def targetedDiscount : ℕ → ℝ
  | 2 => 11 / 70
  | 3 => 32 / 125
  | 4 => 361 / 1000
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
  all_goals have h4 := mul_nonneg h2 hδ0
  · refine threePeriod_sustainable (l₀ := 71 / 625) (h₀ := 2971 / 5000) (l₁ := 3831 / 25000)
      (h₁ := 19679 / 50000) (l₂ := 19709 / 50000) (h₂ := 556 / 3125) hb hk (by norm_num) hδ0 hδ1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;>
        nlinarith only [h1, h2, h3, h4, hδ', hδ0, hδ]
  · refine threePeriod_sustainable (l₀ := 0) (h₀ := 102 / 227) (l₁ := 0)
      (h₁ := 88 / 227) (l₂ := 14 / 227) (h₂ := 62 / 227) hb hk (by norm_num) hδ0 hδ1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;>
        nlinarith only [h1, h2, h3, h4, hδ', hδ0, hδ]
  · refine threePeriod_sustainable (l₀ := 13 / 153) (h₀ := 11 / 34) (l₁ := 0)
      (h₁ := 13 / 51) (l₂ := 1 / 102) (h₂ := 31 / 153) hb hk (by norm_num) hδ0 hδ1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;>
        nlinarith only [h1, h2, h3, h4, hδ', hδ0, hδ]
  · refine threePeriod_sustainable (l₀ := 2 / 15) (h₀ := 1 / 4) (l₁ := 0)
      (h₁ := 1 / 6) (l₂ := 1 / 10) (h₂ := 1 / 10) hb hk (by norm_num) hδ0 hδ1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num <;>
        nlinarith only [h1, h2, h3, h4, hδ', hδ0, hδ]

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

/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion
import Mathlib.Tactic

/-!
# Collusion in repeated markets

Theorems 3 to 13, 17, 19, 20 and 27, for two to eleven firms.

## Theorems

* `sqrt_four_ninths`: the square root that the examples for Theorems 11 and 12 use.
-/

@[expose] public section

namespace LeancollusionExamples

open Leancollusion MathEconLib.Competition.Cournot

/-- Theorem 3: for two firms the threshold is the textbook `9 / 17`, so `δ = 3 / 5` is enough. -/
example : criticalDiscount 2 = 9 / 17 ∧
    GrimTriggerConstraint 2 100 1 10 (by norm_num) (by norm_num) (3 / 5) := by
  rw [grimTrigger_sustainability (by norm_num) (by norm_num) le_rfl (by norm_num)]
  norm_num [criticalDiscount]

/-- Theorem 4: so grim trigger is a subgame-perfect equilibrium at `δ = 3 / 5`. -/
example : IsSubgamePerfect (game 2 100 1 10) (3 / 5) (grimTrigger
    (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num))
    (symmetricProfile 2 100 1 10 (by norm_num) (by norm_num))) := by
  rw [collusion_isSubgamePerfect_iff (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num)]
  norm_num [criticalDiscount]

/-- Theorem 4: at `δ = 1 / 2` it is not. -/
example : ¬ IsSubgamePerfect (game 2 100 1 10) (1 / 2) (grimTrigger
    (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num))
    (symmetricProfile 2 100 1 10 (by norm_num) (by norm_num))) := by
  rw [collusion_isSubgamePerfect_iff (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num)]
  norm_num [criticalDiscount]

/-- Theorem 5: at `δ = 1 / 2` two firms can still agree on 23 each. Nash is 30 and the monopoly
share is 22.5. -/
example : IsSubgamePerfect (game 2 100 1 10) (1 / 2) (grimTrigger
    (uniformProfile 2 ⟨23, by norm_num⟩)
    (symmetricProfile 2 100 1 10 (by norm_num) (by norm_num))) := by
  rw [uniform_isSubgamePerfect_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    _ (by norm_num [symmetricQuantity])]
  norm_num [leastQuantity]

/-- Theorem 5: with that agreement the screen reads at most `16 / 17`. -/
example : markupScreen ((100 : ℝ) - 1 * ((2 : ℕ) * 23)) (100 - 1 * nashTotalQuantity 2 100 1 10)
    (100 - 1 * monopolyQuantity 100 1 10) ≤ 16 / 17 := by
  have h := (uniform_isSubgamePerfect_iff_screen (n := 2) (a := 100) (b := 1) (k := 10)
    (δ := 1 / 2) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) ⟨23, by norm_num⟩
    (by norm_num [symmetricQuantity])).1 (by
      rw [uniform_isSubgamePerfect_iff (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by norm_num) _ (by norm_num [symmetricQuantity])]
      norm_num [leastQuantity])
  norm_num [maxScreen] at h ⊢
  exact h

/-- Theorem 5: even at `δ = 1 / 100` some agreement gives both firms more than the Nash profit. -/
example : ∃ q : {q : ℝ // 0 ≤ q}, IsSubgamePerfect (game 2 100 1 10) (1 / 100) (grimTrigger
      (uniformProfile 2 q) (symmetricProfile 2 100 1 10 (by norm_num) (by norm_num))) ∧
    ∀ i, nashProfit 2 100 1 10 < (game 2 100 1 10).payoff i (uniformProfile 2 q) :=
  exists_profitable_collusion (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- Theorem 6: ten firms can share the monopoly output at `δ = 7 / 10`. -/
example : ∃ σ : ∀ i : Fin 10, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
    IsSubgamePerfect (game 10 100 1 10) (7 / 10) σ ∧
      ∀ t, play σ [] t = collusiveProfile 10 100 1 10 (by norm_num) (by norm_num) := by
  rw [collusion_sustainable_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [leastDiscount]

/-- Theorem 6: at `δ = 13 / 20` they cannot, whatever they threaten. -/
example : ¬ (∃ σ : ∀ i : Fin 10, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
    IsSubgamePerfect (game 10 100 1 10) (13 / 20) σ ∧
      ∀ t, play σ [] t = collusiveProfile 10 100 1 10 (by norm_num) (by norm_num)) := by
  rw [collusion_sustainable_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [leastDiscount]

/-- Theorem 7: at `δ = 3 / 10` some common one-period punishment is enough for two firms. -/
example : ∃ x : {q : ℝ // 0 ≤ q}, IsSubgamePerfect (game 2 100 1 10) (3 / 10) (stickAndCarrot
    (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num)) (uniformProfile 2 x)) := by
  rw [stick_sustainable_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [stickDiscount]

/-- Theorems 8 and 9: at `δ = 1 / 4` two firms can share the monopoly output, but not with
strategies under which they always act alike. -/
example : (∃ σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
    IsSubgamePerfect (game 2 100 1 10) (1 / 4) σ ∧
      ∀ t, play σ [] t = collusiveProfile 2 100 1 10 (by norm_num) (by norm_num)) ∧
    ¬ ∃ σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game 2 100 1 10) (1 / 4) σ ∧ IsStronglySymmetric σ ∧
        ∀ t, play σ [] t = collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) :=
  targeted_beats_symmetric (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [targetedDiscount]) (by norm_num [stickDiscount])

/-- Theorem 8: at `δ = 3 / 10` they can, even if they always act alike. -/
example : ∃ σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
    IsSubgamePerfect (game 2 100 1 10) (3 / 10) σ ∧ IsStronglySymmetric σ ∧
      ∀ t, play σ [] t = collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) := by
  rw [symmetric_sustainable_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [stickDiscount]

/-- Theorem 10: five firms can at `δ = 9 / 20`. -/
example : ∃ σ : ∀ i : Fin 5, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
    IsSubgamePerfect (game 5 100 1 10) (9 / 20) σ ∧
      ∀ t, play σ [] t = collusiveProfile 5 100 1 10 (by norm_num) (by norm_num) := by
  rw [collusion_sustainable_iff_of_five_le (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num)]
  norm_num [leastDiscount]

/-- The square root that the next examples use. -/
theorem sqrt_four_ninths : √(4 / 9 : ℝ) = 2 / 3 := by
  rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Theorem 11: at `δ = 4 / 9` ten firms cannot agree on 5 each, with any threats. The least is 6,
and Nash is about 8.2. -/
example : ¬ ∃ σ : ∀ i : Fin 10, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
    IsRepeatedNash (game 10 100 1 10) (4 / 9) σ ∧
      ∀ t, play σ [] t = uniformProfile 10 ⟨5, by norm_num⟩ := by
  rintro ⟨σ, hσ, hplay⟩
  have h := leastQuantityAny_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hσ _ hplay
  norm_num [leastQuantityAny, sqrt_four_ninths] at h

/-- Theorem 11: they can agree on 6 each. -/
example : ∃ σ : ∀ i : Fin 10, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
    IsSubgamePerfect (game 10 100 1 10) (4 / 9) σ ∧
      ∀ t, play σ [] t = uniformProfile 10 ⟨6, by norm_num⟩ :=
  leastQuantityAny_isSubgamePerfect (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ (by norm_num [leastQuantityAny, sqrt_four_ninths])

/-- Theorem 12: in no subgame-perfect equilibrium do they ever produce less than 60 in total,
however they split it. The monopoly output is 45. -/
example (σ : ∀ i : Fin 10, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i)
    (hσ : IsSubgamePerfect (game 10 100 1 10) (4 / 9) σ)
    (h : History fun _ : Fin 10 => {q : ℝ // 0 ≤ q}) : 60 ≤ totalOutput σ h := by
  have hle := leastQuantityAny_le_totalOutput (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [leastDiscount]) hσ h
  norm_num [leastQuantityAny, sqrt_four_ninths] at hle
  linarith

/-- Theorem 12: so the screen never reads more than `16 / 27`, far from the monopoly reading of 1.
-/
example (σ : ∀ i : Fin 10, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i)
    (hσ : IsSubgamePerfect (game 10 100 1 10) (4 / 9) σ)
    (h : History fun _ : Fin 10 => {q : ℝ // 0 ≤ q}) :
    markupScreen (100 - 1 * totalOutput σ h) (100 - 1 * nashTotalQuantity 10 100 1 10)
      (100 - 1 * monopolyQuantity 100 1 10) ≤ 16 / 27 := by
  have hcap : screenCap 10 (4 / 9) = 16 / 27 := by
    rw [screenCap, sqrt_four_ninths]
    norm_num
  exact (screen_le_screenCap_every (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [leastDiscount]) hσ h).trans hcap.le

/-- Theorem 13: with 100 firms the screen could read at most `24 / 99` at the same `δ`. -/
example : screenCap 100 (4 / 9) ≤ 24 / 99 := by
  have h := screenCap_le (n := 100) (δ := 4 / 9) (by norm_num) (by norm_num)
  rw [sqrt_four_ninths] at h
  norm_num at h ⊢
  exact h

/-- Theorem 13: eleven firms find it harder to collude than ten. -/
example : leastDiscount 10 < leastDiscount 11 :=
  leastDiscount_lt_of_lt (by norm_num) (by norm_num)

/-- Theorems 17 and 19: at `δ = 3 / 20` two firms can share the monopoly output with empty threats,
but not with credible ones. -/
example : (∃ σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
    IsRepeatedNash (game 2 100 1 10) (3 / 20) σ ∧
      ∀ t, play σ [] t = collusiveProfile 2 100 1 10 (by norm_num) (by norm_num)) ∧
    ¬ (∃ σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game 2 100 1 10) (3 / 20) σ ∧
        ∀ t, play σ [] t = collusiveProfile 2 100 1 10 (by norm_num) (by norm_num)) := by
  constructor
  · rw [collusion_isRepeatedNash_iff (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num)]
    norm_num [leastDiscount]
  · rintro ⟨σ, hσ, hplay⟩
    have := two_firms_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ hplay
    norm_num at this

/-- Theorem 19: three firms cannot share the monopoly output at `δ = 253 / 1000`, nor four at
`δ = 9 / 25`, with credible threats. -/
example : (¬ ∃ σ : ∀ i : Fin 3, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game 3 100 1 10) (253 / 1000) σ ∧
        ∀ t, play σ [] t = collusiveProfile 3 100 1 10 (by norm_num) (by norm_num)) ∧
    ¬ ∃ σ : ∀ i : Fin 4, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game 4 100 1 10) (9 / 25) σ ∧
        ∀ t, play σ [] t = collusiveProfile 4 100 1 10 (by norm_num) (by norm_num) := by
  constructor <;> rintro ⟨σ, hσ, hplay⟩
  · have := three_firms_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ hplay
    norm_num at this
  · have := four_firms_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ hplay
    norm_num at this

/-- Theorem 20: at the limit, four firms cannot. -/
example : ¬ ∃ σ : ∀ i : Fin 4, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
    IsSubgamePerfect (game 4 100 1 10) (leastDiscount 4) σ ∧
      ∀ t, play σ [] t = collusiveProfile 4 100 1 10 (by norm_num) (by norm_num) := by
  rw [limit_attained_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Theorem 27: at `δ = 1 / 4` two firms have punishment paths that start arbitrarily close to a
worst value that deters cheating. -/
example : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 5 / 64 ∧
    ∀ ε, 0 < ε → ∃ P : PunishmentPath 2 (1 / 4) v, v ≤ P.A 0 ∧ P.A 0 < v + ε ∧
      ∀ t, P.A t + P.B t ≤ 1 / 4 := by
  obtain ⟨σ, hσ, hplay⟩ := targeted_sustainable (n := 2) (a := 100) (b := 1) (k := 10)
    (δ := 1 / 4) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num [targetedDiscount])
    (by norm_num)
  obtain ⟨v, hv0, hv, hpath⟩ := exists_punishmentPath (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) hσ hplay
  norm_num at hv
  refine ⟨v, hv0, by linarith, fun ε hε => ?_⟩
  obtain ⟨P, h1, h2, h3⟩ := hpath ε hε
  norm_num at h3
  exact ⟨P, h1, h2, h3⟩

end LeancollusionExamples

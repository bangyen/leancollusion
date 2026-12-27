/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.SymmetricPunishment
public import Leancollusion.TargetedPunishment
import Mathlib.Tactic

/-!
# Theorem 9: two firms do better by punishing the cheater

Theorem 8 says that two firms who always act alike can share the monopoly output only if
`9 / 32 ≤ δ`. Here the punishment depends on who cheated. For one period the cheater produces
`(a - k) / (12 * b)` and the other firm `7 * (a - k) / (12 * b)`, and then both return to collusion.
This is subgame perfect whenever `9 / 56 ≤ δ`.

At `9 / 56` three constraints bind at once: not cheating on collusion, the cheater accepting the
punishment, and the other firm carrying it out.

This is not shown to be the best targeted punishment. Longer ones may do better, but not below the
limit of `1 / 9` from Theorem 6.

## Definitions

* `cheaterQuantity`, `punisherQuantity`: what each firm produces in the punishment.
* `targetedProfile`: the punishment of a given firm.
* `targetedPath`: collusion, and one period of punishment followed by collusion.
* `targetedValue`: each firm's value along those paths.

## Theorems

* `duopoly_payoff`: a firm's profit given its own quantity and its rival's.
* `duopoly_payoff_le`: a bound on that profit, whatever the firm produces.
* `targetedProfile_eq`: the punishment, seen from the other firm.
* `targeted_isSubgamePerfect`: the targeted punishment works from `9 / 56` up.
* `targeted_beats_symmetric`: below `9 / 32`, it works where no symmetric strategies do.

## References

* Dilip Abreu (1988), *On the Theory of Infinitely Repeated Games with Discounting*, Econometrica
  56(2), 383-396.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {a b k δ : ℝ}

/-- What the cheater produces while being punished. -/
noncomputable def cheaterQuantity (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) : {q : ℝ // 0 ≤ q} :=
  ⟨(a - k) / (12 * b), div_nonneg (by linarith) (by linarith)⟩

/-- What the other firm produces while punishing the cheater. -/
noncomputable def punisherQuantity (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) : {q : ℝ // 0 ≤ q} :=
  ⟨7 * (a - k) / (12 * b), div_nonneg (by linarith) (by linarith)⟩

/-- The punishment of firm `i`. -/
noncomputable def targetedProfile (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) (i : Fin 2) :
    Fin 2 → {q : ℝ // 0 ≤ q} :=
  Function.update (uniformProfile 2 (punisherQuantity a b k hb hk)) i (cheaterQuantity a b k hb hk)

/-- Collude, and after a departure punish the cheater for one period before colluding again. -/
noncomputable def targetedPath (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) :
    Option (Fin 2) → ℕ → Fin 2 → {q : ℝ // 0 ≤ q}
  | none, _ => collusiveProfile 2 a b k hb hk
  | some i, 0 => targetedProfile a b k hb hk i
  | some _, _ + 1 => collusiveProfile 2 a b k hb hk

/-- Each firm's value from a given period of a path on. -/
noncomputable def targetedValue (a b k δ : ℝ) : Option (Fin 2) → ℕ → Fin 2 → ℝ
  | none, _, _ => (a - k) ^ 2 / b / 8
  | some i, 0, j => (1 - δ) * ((a - k) ^ 2 / b * if j = i then 1 / 36 else 7 / 36) +
      δ * ((a - k) ^ 2 / b / 8)
  | some _, _ + 1, _ => (a - k) ^ 2 / b / 8

/-- A firm's profit when it produces `x` and its rival produces `r`. -/
theorem duopoly_payoff (r x : {q : ℝ // 0 ≤ q}) (j : Fin 2) :
    (game 2 a b k).payoff j (Function.update (uniformProfile 2 r) j x) =
      x.val * (a - b * (r.val + x.val) - k) := by
  rw [game_payoff_update, profit_update]
  simp only [uniformProfile, Fin.sum_univ_two, add_sub_cancel_right]

/-- Whatever a firm produces, its profit is at most that of its best reply. -/
theorem duopoly_payoff_le (hb : 0 < b) (r x : {q : ℝ // 0 ≤ q}) (j : Fin 2) :
    (game 2 a b k).payoff j (Function.update (uniformProfile 2 r) j x) ≤
      (a - k - b * r.val) ^ 2 / (4 * b) := by
  rw [duopoly_payoff, le_div_iff₀ (by linarith)]
  linarith [sq_nonneg (a - k - b * r.val - 2 * b * x.val)]

/-- From the other firm's side, it departs from a profile where both produce the cheater's
quantity. -/
theorem targetedProfile_eq (hb : 0 < b) (hk : k ≤ a) {i j : Fin 2} (hij : j ≠ i) :
    targetedProfile a b k hb hk i =
      Function.update (uniformProfile 2 (cheaterQuantity a b k hb hk)) j
        (punisherQuantity a b k hb hk) := by
  funext l
  by_cases hl : l = i
  · subst hl
    rw [targetedProfile, Function.update_self, Function.update_of_ne hij.symm]
    rfl
  · have hlj : l = j := by omega
    subst hlj
    rw [targetedProfile, Function.update_self, Function.update_of_ne hl]
    rfl

/-- **Theorem 9:** two firms can share the monopoly output in a subgame-perfect equilibrium whenever
`9 / 56 ≤ δ`, by punishing only the cheater. -/
theorem targeted_isSubgamePerfect (hb : 0 < b) (hk : k ≤ a) (hδ : 9 / 56 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect (game 2 a b k) δ (simpleStrategy (targetedPath a b k hb hk)) := by
  have hδ0 : 0 ≤ δ := by linarith
  have hδ' : 0 ≤ 1 - δ := by linarith
  set u := (a - k) ^ 2 / b with hu
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg _) hb.le
  have hcoll : ∀ j, (game 2 a b k).payoff j (collusiveProfile 2 a b k hb hk) = u / 8 := by
    intro j
    rw [collusiveProfit_eq, collusiveProfit, hu]
    push_cast
    field_simp
    ring
  have hcheater : ∀ i, (game 2 a b k).payoff i (targetedProfile a b k hb hk i) = u * (1 / 36) := by
    intro i
    rw [targetedProfile, duopoly_payoff, hu]
    simp only [cheaterQuantity, punisherQuantity]
    field_simp
    ring
  have hpunisher : ∀ {i j : Fin 2}, j ≠ i →
      (game 2 a b k).payoff j (targetedProfile a b k hb hk i) = u * (7 / 36) := by
    intro i j hij
    rw [targetedProfile_eq hb hk hij, duopoly_payoff, hu]
    simp only [cheaterQuantity, punisherQuantity]
    field_simp
    ring
  -- The one inequality behind all three constraints.
  have hkey : 0 ≤ (1 - δ) * (u * (δ - 9 / 56)) :=
    mul_nonneg hδ' (mul_nonneg hu0 (sub_nonneg.mpr hδ))
  refine simpleStrategy_isSubgamePerfect _ hδ0 hδ1 (W := targetedValue a b k δ) ?_ ?_ ?_
  · rintro (_ | i) (_ | t) j <;> simp only [targetedValue, targetedPath, hcoll, ← hu]
    · ring
    · ring
    · by_cases hij : j = i
      · subst hij
        rw [hcheater, ite_eq_left rfl]
      · rw [hpunisher hij, ite_eq_right hij]
    · ring
  · refine fun j => ⟨u, ?_⟩
    have h1 := mul_nonneg hδ' hu0
    have h2 := mul_nonneg hδ0 hu0
    rintro (_ | i) (_ | t) <;> simp only [targetedValue, ← hu, abs_le]
    · constructor <;> linarith
    · constructor <;> linarith
    · split_ifs <;> constructor <;> linarith
    · constructor <;> linarith
  · -- Cheating on collusion does not pay.
    have hcollude : ∀ j x, (1 - δ) * (game 2 a b k).payoff j
        (Function.update (collusiveProfile 2 a b k hb hk) j x) +
          δ * targetedValue a b k δ (some j) 0 j ≤ u / 8 := by
      intro j x
      have hle := sub_nonneg.mp (deviation_gap hb hk j x ▸ mul_nonneg hb.le (sq_nonneg _))
      have hD : deviationProfit 2 a b k = u * (9 / 64) := by
        rw [deviationProfit, hu]
        push_cast
        field_simp
        ring
      rw [hD] at hle
      simp only [targetedValue, ← hu, ite_true]
      linarith [mul_le_mul_of_nonneg_left hle hδ']
    rintro (_ | i) (_ | t) j x
    · exact hcollude j x
    · exact hcollude j x
    · by_cases hij : j = i
      · -- The cheater accepts the punishment.
        subst hij
        have hle := duopoly_payoff_le (a := a) (k := k) hb (punisherQuantity a b k hb hk) x j
        have hbest : (a - k - b * (punisherQuantity a b k hb hk).val) ^ 2 / (4 * b) =
            u * (25 / 576) := by
          rw [hu]
          simp only [punisherQuantity]
          field_simp
          ring
        rw [hbest] at hle
        simp only [targetedPath, targetedProfile, Function.update_idem, targetedValue, ← hu,
          ite_true]
        linarith [mul_le_mul_of_nonneg_left hle hδ']
      · -- The other firm carries it out.
        have hle := duopoly_payoff_le (a := a) (k := k) hb (cheaterQuantity a b k hb hk) x j
        have hbest : (a - k - b * (cheaterQuantity a b k hb hk).val) ^ 2 / (4 * b) =
            u * (121 / 576) := by
          rw [hu]
          simp only [cheaterQuantity]
          field_simp
          ring
        rw [hbest] at hle
        simp only [targetedPath, targetedProfile_eq hb hk hij, Function.update_idem, targetedValue,
          ← hu, ite_true, ite_eq_right hij]
        linarith [mul_le_mul_of_nonneg_left hle hδ']
    · exact hcollude j x

/-- Between `9 / 56` and `9 / 32`, punishing the cheater sustains the monopoly output, and no
strategies under which both firms always act alike do. -/
theorem targeted_beats_symmetric (hb : 0 < b) (hk : k < a) (hδ : 9 / 56 ≤ δ) (hδ' : δ < 9 / 32) :
    (∃ σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game 2 a b k) δ σ ∧
        ∀ t, play σ [] t = collusiveProfile 2 a b k hb hk.le) ∧
    ¬ ∃ σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game 2 a b k) δ σ ∧ IsStronglySymmetric σ ∧
        ∀ t, play σ [] t = collusiveProfile 2 a b k hb hk.le := by
  refine ⟨⟨_, targeted_isSubgamePerfect hb hk.le hδ (by linarith), play_simpleStrategy _⟩, ?_⟩
  rw [symmetric_sustainable_iff hb hk le_rfl (by norm_num) (by linarith) (by linarith), not_le]
  norm_num [stickDiscount]
  linarith

end Leancollusion

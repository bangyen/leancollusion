/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.Payoffs
public import Leancollusion.RepeatedCollusion
public import Leancollusion.TargetedPunishment

/-!
# Punishment paths that treat the punishers alike

A punishment of one firm, given by numbers: what the cheater and each other firm produce in every
period, and what they are worth from then on. Quantities are in units of `(a - k) / b` and profits
in units of `(a - k) ^ 2 / b`.

`Leancollusion.PathReduction` shows that every equilibrium gives such paths, up to any `ε`.

## Definitions

* `PunishmentPath`: outputs and values along the punishment, when any departure is worth `v` later.
* `pathProfile`: collusion, and the punishment of each firm.
* `pathValue`: each firm's value along them.

## Theorems

* `path_isSubgamePerfect`: a punishment path that starts at `v` sustains the monopoly output.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ v : ℝ}

/-- A punishment of one firm. In period `t` it produces `l t` and each other firm `h t`, and their
values are `A t` and `B t`. Nobody gains by one departure to any `y` that is followed by `v`. -/
structure PunishmentPath (n : ℕ) (δ v : ℝ) where
  /-- The cheater's output. -/
  l : ℕ → ℝ
  /-- The output of each other firm. -/
  h : ℕ → ℝ
  /-- The cheater's value. -/
  A : ℕ → ℝ
  /-- The value of each other firm. -/
  B : ℕ → ℝ
  l_nonneg : ∀ t, 0 ≤ l t
  h_nonneg : ∀ t, 0 ≤ h t
  A_eq : ∀ t, A t = (1 - δ) * (l t * (1 - l t - (n - 1) * h t)) + δ * A (t + 1)
  B_eq : ∀ t, B t = (1 - δ) * (h t * (1 - l t - (n - 1) * h t)) + δ * B (t + 1)
  A_dev : ∀ t y, 0 ≤ y → (1 - δ) * (y * (1 - (n - 1) * h t - y)) + δ * v ≤ A t
  B_dev : ∀ t y, 0 ≤ y → (1 - δ) * (y * (1 - ((n - 2) * h t + l t) - y)) + δ * v ≤ B t
  /-- Without this, `A` and `B` could solve the two recursions by growing without limit, and then
  they would not be values. -/
  bounded : ∃ M, ∀ t, |A t| ≤ M ∧ |B t| ≤ M

/-- Collude, and after firm `i` departs follow the punishment path against it. -/
noncomputable def pathProfile (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) (P : PunishmentPath n δ v) :
    Option (Fin n) → ℕ → Fin n → {q : ℝ // 0 ≤ q}
  | none, _ => collusiveProfile n a b k hb hk
  | some i, t => Function.update (uniformProfile n (scaled a b k hb hk (P.h t) (P.h_nonneg t))) i
      (scaled a b k hb hk (P.l t) (P.l_nonneg t))

/-- Each firm's value from a given period of a path on, with profits in units of `u`. -/
noncomputable def pathValue (u : ℝ) (P : PunishmentPath n δ v) : Option (Fin n) → ℕ → Fin n → ℝ
  | none, _, _ => u * (1 / (4 * n))
  | some i, t, j => u * if j = i then P.A t else P.B t

/-- If a punishment path starts at `v`, and one departure from collusion that is
followed by `v` does not pay, then the monopoly output is sustained. -/
theorem path_isSubgamePerfect (hb : 0 < b) (hk : k ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (P : PunishmentPath n δ v) (hstart : P.A 0 = v)
    (hc : (1 - δ) * ((n + 1) ^ 2 / (16 * n ^ 2)) + δ * v ≤ 1 / (4 * n)) :
    IsSubgamePerfect (game n a b k) δ (simpleStrategy (pathProfile a b k hb hk P)) := by
  have hδ' : 0 ≤ 1 - δ := by linarith
  set u := (a - k) ^ 2 / b with hu
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg _) hb.le
  have hcoll : ∀ j, (game n a b k).payoff j (collusiveProfile n a b k hb hk) =
      u * (1 / (4 * n)) := by
    intro j
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
    rw [collusiveProfit_eq, collusiveProfit, hu]
    field_simp
  refine simpleStrategy_isSubgamePerfect _ hδ0 hδ1 (W := pathValue u P) ?_ ?_ ?_
  · rintro (_ | i) t j
    · simp only [pathValue, pathProfile, hcoll]
      ring
    · simp only [pathValue, pathProfile]
      by_cases hij : j = i
      · subst hij
        rw [cheater_payoff, ite_eq_left rfl, ite_eq_left rfl, P.A_eq t, hu]
        simp only [scaled]
        field_simp
        ring
      · rw [other_eq_update _ _ hij, other_payoff _ _ _ hij, ite_eq_right hij, ite_eq_right hij,
          P.B_eq t, hu]
        simp only [scaled]
        field_simp
        ring
  · obtain ⟨M, hM'⟩ := P.bounded
    refine fun j => ⟨|u * (1 / (4 * n))| + u * M, ?_⟩
    have hM : 0 ≤ u * M := mul_nonneg hu0 ((abs_nonneg _).trans (hM' 0).1)
    rintro (_ | i) t
    · exact le_add_of_nonneg_right hM
    · refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
      simp only [pathValue]
      rw [abs_mul, abs_of_nonneg hu0]
      refine mul_le_mul_of_nonneg_left ?_ hu0
      split_ifs
      · exact (hM' t).1
      · exact (hM' t).2
  · rintro (_ | i) t j x
    · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
      have hD : deviationProfit n a b k = u * ((n + 1) ^ 2 / (16 * n ^ 2)) := by
        rw [deviationProfit, hu]
        field_simp
      have hle := hD ▸ deviation_le hb hk j x
      simp only [pathValue, pathProfile, ite_true, hstart]
      linarith [mul_le_mul_of_nonneg_left hle hδ', mul_le_mul_of_nonneg_left hc hu0]
    · -- A departure to the best reply bounds every other one.
      have hscale : ∀ {s w : ℝ}, (∀ y, 0 ≤ y → (1 - δ) * (y * (1 - s - y)) + δ * v ≤ w) →
          (1 - δ) * (x.val * (a - b * (s * ((a - k) / b) + x.val) - k)) + δ * (u * v) ≤ u * w := by
        intro s w hw
        rcases hk.eq_or_lt with rfl | hk'
        · have hx := mul_nonneg hδ' (mul_nonneg hb.le (sq_nonneg x.val))
          simp only [hu, sub_self, zero_div, mul_zero, zero_pow two_ne_zero, zero_mul]
          linarith
        · have hm : 0 < a - k := sub_pos.mpr hk'
          have h := mul_le_mul_of_nonneg_left
            (hw (x.val * b / (a - k)) (div_nonneg (mul_nonneg x.property hb.le) hm.le)) hu0
          have hm' := hm.ne'
          refine le_trans (le_of_eq ?_) h
          rw [hu]
          field_simp
          ring
      simp only [pathValue, pathProfile, ite_true, hstart]
      by_cases hij : j = i
      · subst hij
        rw [Function.update_idem, cheater_payoff, ite_eq_left rfl]
        refine le_trans (le_of_eq ?_) (hscale (P.A_dev t))
        simp only [scaled]
        ring
      · rw [other_payoff _ _ _ hij, ite_eq_right hij]
        refine le_trans (le_of_eq ?_) (hscale (P.B_dev t))
        simp only [scaled]
        ring

end Leancollusion

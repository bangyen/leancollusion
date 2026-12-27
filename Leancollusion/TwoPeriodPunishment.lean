/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.Payoffs
public import Leancollusion.RepeatedCollusion
public import Leancollusion.TargetedPunishment
import Mathlib.Tactic

/-!
# Two-period punishments that single out the cheater

After a firm cheats on collusion, it produces `l₀` and then `l₁`, while every other firm produces
`h₀` and then `h₁`. After that everyone returns to collusion. Quantities are in units of
`(a - k) / b` and profits in units of `(a - k) ^ 2 / b`, so whether this works comes down to five
inequalities in numbers.

## Definitions

* `twoPeriodPath`: collusion, and the punishment of each firm.
* `twoPeriodValue`: each firm's value along those paths.

## Theorems

* `twoPeriod_isSubgamePerfect`: the five inequalities make the punishment subgame perfect.

## References

* Dilip Abreu (1988), *On the Theory of Infinitely Repeated Games with Discounting*, Econometrica
  56(2), 383-396.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- Collude, and after firm `i` departs, make it produce `l₀` and then `l₁` while the others produce
`h₀` and then `h₁`. -/
noncomputable def twoPeriodPath (n : ℕ) (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a)
    (l₀ h₀ l₁ h₁ : {q : ℝ // 0 ≤ q}) : Option (Fin n) → ℕ → Fin n → {q : ℝ // 0 ≤ q}
  | none, _ => collusiveProfile n a b k hb hk
  | some i, 0 => Function.update (uniformProfile n (scaled a b k hb hk h₀ h₀.property)) i
      (scaled a b k hb hk l₀ l₀.property)
  | some i, 1 => Function.update (uniformProfile n (scaled a b k hb hk h₁ h₁.property)) i
      (scaled a b k hb hk l₁ l₁.property)
  | some _, _ + 2 => collusiveProfile n a b k hb hk

/-- Values along those paths. When a punishment starts, `vl` is the cheater's value and `vh` that of
the others. One period later they are `wl` and `wh`. -/
noncomputable def twoPeriodValue (n : ℕ) (u vl vh wl wh : ℝ) : Option (Fin n) → ℕ → Fin n → ℝ
  | none, _, _ => u * (1 / (4 * n))
  | some i, 0, j => u * if j = i then vl else vh
  | some i, 1, j => u * if j = i then wl else wh
  | some _, _ + 2, _ => u * (1 / (4 * n))

/-- The punishment is subgame perfect if cheating does not pay on collusion, and does not pay the
cheater or any other firm in either period of the punishment. -/
theorem twoPeriod_isSubgamePerfect (hb : 0 < b) (hk : k ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (l₀ h₀ l₁ h₁ : {q : ℝ // 0 ≤ q}) {vl vh wl wh : ℝ}
    (hwl : wl = (1 - δ) * (l₁ * (1 - l₁ - (n - 1) * h₁)) + δ * (1 / (4 * n)))
    (hwh : wh = (1 - δ) * (h₁ * (1 - l₁ - (n - 1) * h₁)) + δ * (1 / (4 * n)))
    (hvl : vl = (1 - δ) * (l₀ * (1 - l₀ - (n - 1) * h₀)) + δ * wl)
    (hvh : vh = (1 - δ) * (h₀ * (1 - l₀ - (n - 1) * h₀)) + δ * wh)
    (hc : (1 - δ) * ((n + 1) ^ 2 / (16 * n ^ 2)) + δ * vl ≤ 1 / (4 * n))
    (hl₀ : (1 - δ) * ((1 - (n - 1) * h₀) ^ 2 / 4) + δ * vl ≤ vl)
    (hh₀ : (1 - δ) * ((1 - ((n - 2) * h₀ + l₀)) ^ 2 / 4) + δ * vl ≤ vh)
    (hl₁ : (1 - δ) * ((1 - (n - 1) * h₁) ^ 2 / 4) + δ * vl ≤ wl)
    (hh₁ : (1 - δ) * ((1 - ((n - 2) * h₁ + l₁)) ^ 2 / 4) + δ * vl ≤ wh) :
    IsSubgamePerfect (game n a b k) δ
      (simpleStrategy (twoPeriodPath n a b k hb hk l₀ h₀ l₁ h₁)) := by
  have hδ' : 0 ≤ 1 - δ := by linarith
  set u := (a - k) ^ 2 / b with hu
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg _) hb.le
  have hcoll : ∀ j, (game n a b k).payoff j (collusiveProfile n a b k hb hk) =
      u * (1 / (4 * n)) := by
    intro j
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
    rw [collusiveProfit_eq, collusiveProfit, hu]
    field_simp
  -- Profits along the punishment, and bounds on what a departure from it earns.
  have hcheat : ∀ (l h : {q : ℝ // 0 ≤ q}) (i : Fin n), (game n a b k).payoff i
      (Function.update (uniformProfile n (scaled a b k hb hk h h.property)) i
        (scaled a b k hb hk l l.property)) = u * (l * (1 - l - (n - 1) * h)) := by
    intro l h i
    rw [cheater_payoff, hu]
    simp only [scaled]
    field_simp
    ring
  have hother : ∀ (l h : {q : ℝ // 0 ≤ q}) {i j : Fin n}, j ≠ i → (game n a b k).payoff j
      (Function.update (uniformProfile n (scaled a b k hb hk h h.property)) i
        (scaled a b k hb hk l l.property)) = u * (h * (1 - l - (n - 1) * h)) := by
    intro l h i j hij
    rw [other_eq_update _ _ hij, other_payoff _ _ _ hij, hu]
    simp only [scaled]
    field_simp
    ring
  have hcheatDev : ∀ (l h x : {q : ℝ // 0 ≤ q}) (i : Fin n), (game n a b k).payoff i
      (Function.update (Function.update (uniformProfile n (scaled a b k hb hk h h.property)) i
        (scaled a b k hb hk l l.property)) i x) ≤ u * ((1 - (n - 1) * h) ^ 2 / 4) := by
    intro l h x i
    rw [Function.update_idem, cheater_payoff]
    refine le_trans (le_of_eq ?_) (reply_le hb _ x.val)
    simp only [scaled]
    ring
  have hotherDev : ∀ (l h x : {q : ℝ // 0 ≤ q}) {i j : Fin n}, j ≠ i → (game n a b k).payoff j
      (Function.update (Function.update (uniformProfile n (scaled a b k hb hk h h.property)) i
        (scaled a b k hb hk l l.property)) j x) ≤
          u * ((1 - ((n - 2) * h + l)) ^ 2 / 4) := by
    intro l h x i j hij
    rw [other_payoff _ _ _ hij]
    refine le_trans (le_of_eq ?_) (reply_le hb _ x.val)
    simp only [scaled]
    ring
  -- Each constraint is one of the five inequalities, multiplied by `u`.
  have hscale : ∀ {x d v : ℝ}, x ≤ u * d → (1 - δ) * d + δ * vl ≤ v →
      (1 - δ) * x + δ * (u * vl) ≤ u * v := by
    intro x d v hx hd
    linarith [mul_le_mul_of_nonneg_left hx hδ', mul_le_mul_of_nonneg_left hd hu0]
  refine simpleStrategy_isSubgamePerfect _ hδ0 hδ1 (W := twoPeriodValue n u vl vh wl wh) ?_ ?_ ?_
  · rintro (_ | i) (_ | _ | t) j <;> simp only [twoPeriodValue, twoPeriodPath, hcoll]
    · ring
    · ring
    · ring
    · by_cases hij : j = i
      · subst hij
        rw [hcheat, ite_eq_left rfl, ite_eq_left rfl, hvl]
        ring
      · rw [hother _ _ hij, ite_eq_right hij, ite_eq_right hij, hvh]
        ring
    · by_cases hij : j = i
      · subst hij
        rw [hcheat, ite_eq_left rfl, hwl]
        ring
      · rw [hother _ _ hij, ite_eq_right hij, hwh]
        ring
    · ring
  · refine fun j => ⟨|u * (1 / (4 * n))| + |u * vl| + |u * vh| + |u * wl| + |u * wh|, ?_⟩
    have h1 := abs_nonneg (u * (1 / (4 * n)))
    have h2 := abs_nonneg (u * vl)
    have h3 := abs_nonneg (u * vh)
    have h4 := abs_nonneg (u * wl)
    have h5 := abs_nonneg (u * wh)
    rintro (_ | i) (_ | _ | t) <;> simp only [twoPeriodValue] <;> try split_ifs
    all_goals linarith
  · have hcollude : ∀ j x, (1 - δ) * (game n a b k).payoff j
        (Function.update (collusiveProfile n a b k hb hk) j x) +
          δ * twoPeriodValue n u vl vh wl wh (some j) 0 j ≤ u * (1 / (4 * n)) := by
      intro j x
      have hn : (n : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
      have hD : deviationProfit n a b k = u * ((n + 1) ^ 2 / (16 * n ^ 2)) := by
        rw [deviationProfit, hu]
        field_simp
      simp only [twoPeriodValue, ite_true]
      exact hscale (hD ▸ deviation_le hb hk j x) hc
    rintro (_ | i) (_ | _ | t) j x
    · exact hcollude j x
    · exact hcollude j x
    · exact hcollude j x
    · by_cases hij : j = i
      · subst hij
        simp only [twoPeriodPath, twoPeriodValue, ite_true]
        exact hscale (hcheatDev _ _ x _) hl₀
      · simp only [twoPeriodPath, twoPeriodValue, ite_true, ite_eq_right hij]
        exact hscale (hotherDev _ _ x hij) hh₀
    · by_cases hij : j = i
      · subst hij
        simp only [twoPeriodPath, twoPeriodValue, ite_true]
        exact hscale (hcheatDev _ _ x _) hl₁
      · simp only [twoPeriodPath, twoPeriodValue, ite_true, ite_eq_right hij]
        exact hscale (hotherDev _ _ x hij) hh₁
    · exact hcollude j x

end Leancollusion

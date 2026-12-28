/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.NoisyDetection

/-!
# Noisy detection with punishments that end

As in Theorem 24, firms only see an alarm. Here an alarm starts `T` periods of the stage-game Nash
equilibrium, after which they return to the agreement, as in Green and Porter (1984). Their signal
is a market price and not an alarm. The assumptions about the alarm are those of
`Leancollusion.NoisyDetection`, and here too only one firm's best plan is studied.

A cheater's plan may depend on every alarm so far, so play branches. Its expected value over `N`
periods is defined by recursion on `N`. `Leancollusion.PriceWars` has the results.

## Definitions

* `punishLeft`: how many periods of punishment are left after a list of alarms.
* `horizonValue`: the expected value of a plan over the next `N` periods.
* `temporaryValue`: the value of keeping to the agreement.
* `phaseValue`: the same when some periods of punishment are left.

## Theorems

* `temporary_denominator_pos`: the denominator of `temporaryValue` is positive.
* `temporaryValue_eq`: the recursion that `temporaryValue` solves.
* `phaseValue_succ`: the recursion that `phaseValue` solves.
* `phaseValue_zero`: with no punishment left it is `temporaryValue`.
* `horizonValue_le`: a condition under which no plan does better.
* `abs_horizonValue_sub_le`: how fast the value of an agreement kept from now on converges.

## References

* Edward J. Green and Robert H. Porter (1984), *Noncooperative Collusion under Imperfect Price
  Information*, Econometrica 52(1), 87–100.
  [DOI: 10.2307/1911462](https://doi.org/10.2307/1911462).
-/

@[expose] public section

namespace Leancollusion

variable {X : Type*} {δ α β pc pn d : ℝ} {f : X → ℝ} {c : X} {T : ℕ}

/-- Periods of punishment left after the alarms `s`, latest first. Alarms during a punishment are
ignored. -/
def punishLeft (T : ℕ) : List Bool → ℕ
  | [] => 0
  | s :: h => if punishLeft T h = 0 then (if s then T else 0) else punishLeft T h - 1

open Classical in
/-- Expected value over the next `N` periods of the plan `x`, after the alarms `h`. During a
punishment the player gets `pn`, the most it can. -/
noncomputable def horizonValue (δ α β pn : ℝ) (T : ℕ) (f : X → ℝ) (c : X) (x : List Bool → X) :
    ℕ → List Bool → ℝ
  | 0, _ => 0
  | N + 1, h =>
    if punishLeft T h = 0 then
      (1 - δ) * f (x h) + δ * ((1 - if x h = c then α else β) *
        horizonValue δ α β pn T f c x N (false :: h) +
          (if x h = c then α else β) * horizonValue δ α β pn T f c x N (true :: h))
    else (1 - δ) * pn + δ * horizonValue δ α β pn T f c x N (false :: h)

/-- The value of keeping to an agreement that pays `pc`, when each false alarm costs `T` periods of
`pn`. -/
noncomputable def temporaryValue (δ α pc pn : ℝ) (T : ℕ) : ℝ :=
  pn + (1 - δ) * (pc - pn) / (1 - δ * (1 - α * (1 - δ ^ T)))

/-- The value when `r` periods of punishment are left. -/
noncomputable def phaseValue (δ α pc pn : ℝ) (T r : ℕ) : ℝ :=
  pn + δ ^ r * (temporaryValue δ α pc pn T - pn)

/-- The denominator of `temporaryValue` is positive. -/
theorem temporary_denominator_pos (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (T : ℕ) :
    0 < 1 - δ * (1 - α * (1 - δ ^ T)) := by
  have h := mul_nonneg hδ0 (mul_nonneg hα0 (sub_nonneg.mpr (pow_le_one₀ hδ0 hδ1.le (n := T))))
  linarith

/-- `temporaryValue` is today's payoff followed by itself or by a punishment. -/
theorem temporaryValue_eq (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (T : ℕ) :
    temporaryValue δ α pc pn T = (1 - δ) * pc + δ * ((1 - α) * temporaryValue δ α pc pn T +
      α * phaseValue δ α pc pn T T) := by
  have hne := (temporary_denominator_pos hδ0 hδ1 hα0 T).ne'
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - δ) * (pc - pn) / (1 - δ * (1 - α * (1 - δ ^ T))) := ⟨_, rfl⟩
  have hgd : g * (1 - δ * (1 - α * (1 - δ ^ T))) = (1 - δ) * (pc - pn) := by
    rw [hg]
    exact div_mul_cancel₀ _ hne
  rw [phaseValue, temporaryValue, ← hg]
  linear_combination hgd

/-- With one more period of punishment left, the value is `pn` today and then the value with one
fewer. -/
theorem phaseValue_succ (r : ℕ) :
    phaseValue δ α pc pn T (r + 1) = (1 - δ) * pn + δ * phaseValue δ α pc pn T r := by
  unfold phaseValue
  ring

/-- With no punishment left, the value is that of the agreement. -/
theorem phaseValue_zero : phaseValue δ α pc pn T 0 = temporaryValue δ α pc pn T := by
  unfold phaseValue
  ring

/-- If one departure does not pay, no plan does better than keeping to the agreement, up to a term
that vanishes with the horizon. -/
theorem horizonValue_le (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hc : f c = pc) (hd : ∀ y, f y ≤ d) (hcn : pn ≤ pc)
    (hdev : (1 - δ) * d + δ * ((1 - β) * temporaryValue δ α pc pn T +
      β * phaseValue δ α pc pn T T) ≤ temporaryValue δ α pc pn T)
    (x : List Bool → X) (N : ℕ) (h : List Bool) :
    horizonValue δ α β pn T f c x N h + δ ^ N * pn ≤ phaseValue δ α pc pn T (punishLeft T h) := by
  classical
  have hδ' : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hV : 0 ≤ temporaryValue δ α pc pn T - pn := by
    rw [temporaryValue, add_sub_cancel_left]
    exact div_nonneg (mul_nonneg hδ' (sub_nonneg.mpr hcn))
      (temporary_denominator_pos hδ0 hδ1 hα0 T).le
  induction N generalizing h with
  | zero =>
    rw [horizonValue, pow_zero, one_mul, zero_add, phaseValue]
    linarith [mul_nonneg (pow_nonneg hδ0 (punishLeft T h)) hV]
  | succ N ih =>
    have hf := ih (false :: h)
    have ht := ih (true :: h)
    rw [horizonValue, pow_succ]
    by_cases hr : punishLeft T h = 0
    · have hf' : punishLeft T (false :: h) = 0 := by
        rw [punishLeft, ite_eq_left hr]
        rfl
      have ht' : punishLeft T (true :: h) = T := by
        rw [punishLeft, ite_eq_left hr]
        rfl
      rw [hf', phaseValue_zero] at hf
      rw [ht'] at ht
      rw [ite_eq_left hr, hr, phaseValue_zero]
      by_cases hx : x h = c
      · rw [ite_eq_left hx, hx, hc]
        have h1 := mul_le_mul_of_nonneg_left hf (mul_nonneg hδ0 (sub_nonneg.mpr hα1))
        have h2 := mul_le_mul_of_nonneg_left ht (mul_nonneg hδ0 hα0)
        linarith [temporaryValue_eq (pc := pc) (pn := pn) hδ0 hδ1 hα0 T]
      · rw [ite_eq_right hx]
        have h1 := mul_le_mul_of_nonneg_left hf (mul_nonneg hδ0 (sub_nonneg.mpr hβ1))
        have h2 := mul_le_mul_of_nonneg_left ht (mul_nonneg hδ0 hβ0)
        linarith [mul_le_mul_of_nonneg_left (hd (x h)) hδ']
    · obtain ⟨r, hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr
      have hf' : punishLeft T (false :: h) = r := by
        rw [punishLeft, ite_eq_right hr, hr']
        rfl
      rw [hf'] at hf
      rw [ite_eq_right hr, hr', phaseValue_succ]
      linarith [mul_le_mul_of_nonneg_left hf hδ0]

/-- If a plan keeps to the agreement after `h`, whatever alarms follow, its value over `N` periods
is within `δ ^ N * M` of its limit. -/
theorem abs_horizonValue_sub_le (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hc : f c = pc) {x : List Bool → X} (N : ℕ) (h : List Bool)
    (hx : ∀ s : List Bool, x (s ++ h) = c) :
    |horizonValue δ α β pn T f c x N h - phaseValue δ α pc pn T (punishLeft T h)| ≤
      δ ^ N * (|pn| + |temporaryValue δ α pc pn T - pn|) := by
  classical
  induction N generalizing h with
  | zero =>
    rw [horizonValue, zero_sub, abs_neg, pow_zero, one_mul, phaseValue]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hδ0 _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hδ0 hδ1.le)
  | succ N ih =>
    have hnext : ∀ (b : Bool) (s : List Bool), x (s ++ b :: h) = c := by
      intro b s
      have := hx (s ++ [b])
      rwa [List.append_assoc] at this
    have hf := abs_le.mp (ih (false :: h) (hnext false))
    have ht := abs_le.mp (ih (true :: h) (hnext true))
    rw [horizonValue, pow_succ]
    by_cases hr : punishLeft T h = 0
    · have hf' : punishLeft T (false :: h) = 0 := by
        rw [punishLeft, ite_eq_left hr]
        rfl
      have ht' : punishLeft T (true :: h) = T := by
        rw [punishLeft, ite_eq_left hr]
        rfl
      rw [hf', phaseValue_zero] at hf
      rw [ht'] at ht
      have hxh : x h = c := hx []
      rw [ite_eq_left hr, hr, phaseValue_zero, ite_eq_left hxh, hxh, hc]
      have hV := temporaryValue_eq (pc := pc) (pn := pn) hδ0 hδ1 hα0 T
      have w1 := mul_nonneg hδ0 (sub_nonneg.mpr hα1)
      have w2 := mul_nonneg hδ0 hα0
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [mul_le_mul_of_nonneg_left hf.1 w1, mul_le_mul_of_nonneg_left ht.1 w2]
      · linarith [mul_le_mul_of_nonneg_left hf.2 w1, mul_le_mul_of_nonneg_left ht.2 w2]
    · obtain ⟨r, hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr
      have hf' : punishLeft T (false :: h) = r := by
        rw [punishLeft, ite_eq_right hr, hr']
        rfl
      rw [hf'] at hf
      rw [ite_eq_right hr, hr', phaseValue_succ]
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [mul_le_mul_of_nonneg_left hf.1 hδ0]
      · linarith [mul_le_mul_of_nonneg_left hf.2 hδ0]

end Leancollusion

/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.SubgamePerfect
import Mathlib.Tactic

/-!
# Theorem 24: noisy detection

Firms do not see what their rivals did. They see a public alarm, drawn afresh each period, which
sounds with probability `α` when everyone kept to the agreement and with probability `β` when
someone departed, however little. After the first alarm they play the Nash equilibrium of the stage
game forever. We assume that firms act only on the alarm. In a real Cournot market a firm's own
profit would also reveal its rivals' total output.

A cheater then only has to plan for the case that no alarm has sounded yet, since after one it can
do no better than the Nash profit. So its plan is a sequence of actions, and its expected profit is
a weighted sum. With perfect detection, `α = 0` and `β = 1`, the threshold is the one of Theorem 4.
With enough noise no `δ < 1` is patient enough.

The repeated game with alarms is not formalized. The results say when one firm's best plan is to
keep to the agreement, given that its rivals do and that it gets the Nash profit during a
punishment. They are not stated as an equilibrium of a game. Punishments here last forever. For
shorter ones see `Leancollusion.PriceWars`.

The idea of punishing on a noisy signal is that of Green and Porter (1984). Their signal is a market
price that depends on a random shock, and their punishments end.

## Definitions

* `survival`: the probability that no alarm has sounded.
* `noisyPayoff`: a player's expected payoff in each period of a plan.
* `IsBestPlan`: no plan does better than always choosing the same action.
* `noisyValue`: the value of keeping to the agreement.
* `noisyDiscount`: the threshold for the Cournot game.

## Theorems

* `survival_mem`: `survival` is a probability.
* `noisyValue_eq`: the recursion that `noisyValue` solves.
* `averagePayoff_conform`: keeping to the agreement after any first period.
* `noisy_plan_le`: a condition under which no plan does better.
* `noisyPayoff_isBestPlan_iff`: that condition is also necessary.
* `collusion_isBestPlan_iff`: the threshold for the Cournot game.
* `one_le_noisyDiscount_iff`: how much noise rules out collusion at any `δ < 1`.
* `noisyDiscount_perfect`: without noise it is the grim-trigger threshold.

## References

* Edward J. Green and Robert H. Porter (1984), *Noncooperative Collusion under Imperfect Price
  Information*, Econometrica 52(1), 87–100.
  [DOI: 10.2307/1911462](https://doi.org/10.2307/1911462).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {X : Type*} {δ α β pc pn d : ℝ} {f : X → ℝ} {c : X}

open Classical in
/-- The probability that no alarm has sounded before period `t`, when a player follows the plan `x`
and `c` is the action agreed on. -/
noncomputable def survival (α β : ℝ) (c : X) (x : ℕ → X) : ℕ → ℝ
  | 0 => 1
  | t + 1 => survival α β c x t * (1 - if x t = c then α else β)

/-- Expected payoff in period `t`: `f` of the action before an alarm, and `pn` after one. -/
noncomputable def noisyPayoff (α β pn : ℝ) (f : X → ℝ) (c : X) (x : ℕ → X) (t : ℕ) : ℝ :=
  survival α β c x t * f (x t) + (1 - survival α β c x t) * pn

/-- The value of keeping to an agreement that pays `pc` until a false alarm, and `pn` after it. -/
noncomputable def noisyValue (δ α pc pn : ℝ) : ℝ :=
  ((1 - δ) * pc + δ * α * pn) / (1 - δ * (1 - α))

/-- When the plan `x` gives the payoffs `u x`, no plan does better than always choosing `c`. -/
def IsBestPlan (δ : ℝ) (u : (ℕ → X) → ℕ → ℝ) (c : X) : Prop :=
  ∀ x, averagePayoff δ (u x) ≤ averagePayoff δ (u fun _ => c)

/-- `survival` lies between 0 and 1. -/
theorem survival_mem (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x : ℕ → X) (t : ℕ) :
    0 ≤ survival α β c x t ∧ survival α β c x t ≤ 1 := by
  classical
  induction t with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ t ih =>
    have h : 0 ≤ 1 - (if x t = c then α else β) ∧ 1 - (if x t = c then α else β) ≤ 1 := by
      split_ifs <;> constructor <;> linarith
    exact ⟨mul_nonneg ih.1 h.1, (mul_le_mul ih.2 h.2 h.1 zero_le_one).trans (one_mul 1).le⟩

/-- `noisyValue` is today's payoff followed by itself or, after a false alarm, by `pn`. -/
theorem noisyValue_eq (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) :
    noisyValue δ α pc pn =
      (1 - δ) * pc + δ * ((1 - α) * noisyValue δ α pc pn + α * pn) := by
  have hne : 1 - δ * (1 - α) ≠ 0 := by nlinarith [mul_nonneg hδ0 hα0]
  unfold noisyValue
  field_simp
  ring

/-- The value of an arbitrary first period followed by keeping to the agreement. -/
theorem averagePayoff_conform (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hc : f c = pc) {x : ℕ → X} (hx : ∀ t, x (t + 1) = c) :
    averagePayoff δ (noisyPayoff α β pn f c x) =
      ((1 - δ) * f (x 0) + δ * (survival α β c x 1 * noisyValue δ α pc pn +
        (1 - survival α β c x 1) * pn) : ℝ) := by
  classical
  have hrest : averagePayoff δ (fun t => noisyPayoff α β pn f c x (t + 1)) =
      (survival α β c x 1 * noisyValue δ α pc pn + (1 - survival α β c x 1) * pn : ℝ) := by
    refine averagePayoff_eq_of_recursion (M := |noisyValue δ α pc pn| + |pn|)
      (w := fun t => survival α β c x (t + 1) * noisyValue δ α pc pn +
        (1 - survival α β c x (t + 1)) * pn) hδ0 hδ1 (fun t => ?_) (fun t => ?_)
    · have hstep : survival α β c x (t + 1 + 1) = survival α β c x (t + 1) * (1 - α) := by
        rw [survival, ite_eq_left (hx t)]
      have hV := noisyValue_eq (pc := pc) (pn := pn) hδ0 hδ1 hα0
      rw [hstep, noisyPayoff, hx, hc]
      linear_combination survival α β c x (t + 1) * hV
    · obtain ⟨h0, h1⟩ := survival_mem (c := c) hα0 hα1 hβ0 hβ1 x (t + 1)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg h0]
        exact mul_le_of_le_one_left (abs_nonneg _) h1
      · rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  rw [averagePayoff_succ hδ0 hrest]
  congr 2
  rw [noisyPayoff, survival]
  ring

/-- If no action earns more than `d`, and one period of `d` with a likelier alarm does not pay, then
no plan does better than keeping to the agreement. -/
theorem noisy_plan_le (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hc : f c = pc) (hd : ∀ y, f y ≤ d)
    (hdev : (1 - δ) * d + δ * ((1 - β) * noisyValue δ α pc pn + β * pn) ≤ noisyValue δ α pc pn)
    (x : ℕ → X) :
    averagePayoff δ (noisyPayoff α β pn f c x) ≤ (noisyValue δ α pc pn : ℝ) := by
  classical
  have hstart : survival α β c x 0 * noisyValue δ α pc pn + (1 - survival α β c x 0) * pn =
      noisyValue δ α pc pn := by
    rw [survival]
    ring
  rw [← hstart]
  refine averagePayoff_le (m := min (noisyValue δ α pc pn) pn)
    (w := fun t => survival α β c x t * noisyValue δ α pc pn + (1 - survival α β c x t) * pn)
    hδ0 hδ1 (fun t => ?_) (fun t => ?_)
  · have h0 := (survival_mem (c := c) hα0 hα1 hβ0 hβ1 x t).1
    rw [noisyPayoff, survival]
    by_cases hx : x t = c
    · have hV := noisyValue_eq (pc := pc) (pn := pn) hδ0 hδ1 hα0
      rw [ite_eq_left hx, hx, hc]
      linear_combination -(survival α β c x t) * hV
    · rw [ite_eq_right hx]
      have h1 := mul_le_mul_of_nonneg_left
        ((add_le_add_left (mul_le_mul_of_nonneg_left (hd (x t)) (sub_nonneg.mpr hδ1.le)) _).trans
          hdev) h0
      linarith
  · obtain ⟨h0, h1⟩ := survival_mem (c := c) hα0 hα1 hβ0 hβ1 x t
    have h2 := mul_le_mul_of_nonneg_left (min_le_left (noisyValue δ α pc pn) pn) h0
    have h3 := mul_le_mul_of_nonneg_left (min_le_right (noisyValue δ α pc pn) pn)
      (sub_nonneg.mpr h1)
    linarith

/-- Keeping to the agreement is optimal iff the gain `d - pc` from the best departure is at most
what the likelier alarm costs. -/
theorem noisyPayoff_isBestPlan_iff (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hc : f c = pc) (hd : ∀ y, f y ≤ d) {y : X} (hy : f y = d)
    (hcd : pc < d) : IsBestPlan δ (noisyPayoff α β pn f c) c ↔
        d - pc ≤ δ * ((1 - α) * (d - pc) + (β - α) * (pc - pn)) := by
  classical
  have hpos : 0 < 1 - δ * (1 - α) := by nlinarith [mul_nonneg hδ0 hα0]
  have hV := noisyValue_eq (pc := pc) (pn := pn) hδ0 hδ1 hα0
  have hconform : averagePayoff δ (noisyPayoff α β pn f c fun _ => c) =
      (noisyValue δ α pc pn : ℝ) := by
    rw [averagePayoff_conform hδ0 hδ1 hα0 hα1 hβ0 hβ1 hc fun _ => rfl, hc]
    congr 1
    rw [survival, survival, ite_eq_left rfl]
    linear_combination -hV
  have hkey : (1 - δ) * d + δ * ((1 - β) * noisyValue δ α pc pn + β * pn) ≤
      noisyValue δ α pc pn ↔ d - pc ≤ δ * ((1 - α) * (d - pc) + (β - α) * (pc - pn)) := by
    have hid : (noisyValue δ α pc pn -
        ((1 - δ) * d + δ * ((1 - β) * noisyValue δ α pc pn + β * pn))) * (1 - δ * (1 - α)) =
          (1 - δ) * (δ * ((1 - α) * (d - pc) + (β - α) * (pc - pn)) - (d - pc)) := by
      have hne := hpos.ne'
      unfold noisyValue
      field_simp
      ring
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hpos, hid,
      mul_nonneg_iff_of_pos_left (sub_pos.mpr hδ1), sub_nonneg]
  rw [IsBestPlan, hconform, ← hkey]
  refine ⟨fun h => ?_, fun h x => noisy_plan_le hδ0 hδ1 hα0 hα1 hβ0 hβ1 hc hd h x⟩
  -- Depart once and then keep to the agreement.
  have hyc : y ≠ c := fun heq => by
    rw [heq, hc] at hy
    exact hcd.ne hy
  have hle := h fun t => if t = 0 then y else c
  rw [averagePayoff_conform hδ0 hδ1 hα0 hα1 hβ0 hβ1 hc fun t => ite_eq_right t.succ_ne_zero] at hle
  have hle := EReal.coe_le_coe_iff.mp hle
  rw [survival, survival, ite_eq_left rfl, ite_eq_right hyc, hy] at hle
  linarith

/-- The critical discount factor for the Cournot game with noisy detection. -/
noncomputable def noisyDiscount (n : ℕ) (α β : ℝ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 / ((1 - α) * ((n : ℝ) + 1) ^ 2 + 4 * n * (β - α))

private theorem noisyDenominator_pos {n : ℕ} (hα1 : α < 1) (hαβ : α ≤ β) :
    0 < (1 - α) * ((n : ℝ) + 1) ^ 2 + 4 * n * (β - α) :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hα1) (by positivity))
    (mul_nonneg (by positivity) (sub_nonneg.mpr hαβ))

/-- **Theorem 24:** with false alarms of probability `α` and detection of probability `β`, no firm
gains by any plan of departures from the monopoly output iff `noisyDiscount n α β ≤ δ`. -/
theorem collusion_isBestPlan_iff {n : ℕ} {a b k : ℝ} (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α < 1) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (i : Fin n) :
    IsBestPlan δ (noisyPayoff α β (nashProfit n a b k) (fun y => (game n a b k).payoff i
        (Function.update (collusiveProfile n a b k hb hk.le) i y))
          (collusiveProfile n a b k hb hk.le i)) (collusiveProfile n a b k hb hk.le i) ↔
      noisyDiscount n α β ≤ δ := by
  have hord := payoff_ordering hb hk hn
  rw [noisyPayoff_isBestPlan_iff (d := deviationProfit n a b k) (pc := collusiveProfit n a b k)
    hδ0 hδ1 hα0 hα1.le (hα0.trans hαβ) hβ1 (by rw [Function.update_eq_self, collusiveProfit_eq])
    (deviation_le hb hk.le i) (deviationProfit_eq hb hk.le i) hord.2]
  have hgain : 0 < deviationProfit n a b k - collusiveProfit n a b k := sub_pos.mpr hord.2
  have hloss := nash_loss_eq (a := a) (k := k) hb (by omega : 0 < n)
  rw [noisyDiscount, div_le_iff₀ (noisyDenominator_pos hα1 hαβ),
    ← mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
  have hid : δ * ((1 - α) * (deviationProfit n a b k - collusiveProfit n a b k) +
      (β - α) * (collusiveProfit n a b k - nashProfit n a b k)) * ((n : ℝ) + 1) ^ 2 =
        (deviationProfit n a b k - collusiveProfit n a b k) *
          (δ * ((1 - α) * ((n : ℝ) + 1) ^ 2 + 4 * n * (β - α))) := by
    linear_combination δ * (β - α) * hloss
  rw [hid, mul_le_mul_iff_of_pos_left hgain]

/-- With enough noise, no discount factor below 1 is high enough. -/
theorem one_le_noisyDiscount_iff {n : ℕ} (hα1 : α < 1) (hαβ : α ≤ β) :
    1 ≤ noisyDiscount n α β ↔ 4 * n * (β - α) ≤ α * ((n : ℝ) + 1) ^ 2 := by
  rw [noisyDiscount, one_le_div (noisyDenominator_pos hα1 hαβ)]
  constructor <;> intro h <;> linarith

/-- With perfect detection the threshold is the one of Theorem 4. -/
theorem noisyDiscount_perfect (n : ℕ) : noisyDiscount n 0 1 = criticalDiscount n := by
  unfold noisyDiscount criticalDiscount
  congr 1
  ring

end Leancollusion

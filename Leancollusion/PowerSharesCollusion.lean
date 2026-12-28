/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Leancollusion.OneShot
import Mathlib.Tactic
public import Leancollusion.GrimTrigger
public import Leancollusion.PowerShares

/-!
# Theorems 41 and 42: when collusion lasts in the simulations' market

The market is the default one of the regulator simulations, as in Theorem 39, now repeated forever.
Firms keep a common price `P` until anyone departs, and then charge the Nash price `N` for good.
This is a subgame-perfect equilibrium iff the firms' patience passes one inequality without roots.

The reason is that the best departure solves a quadratic. The most that a firm can be allowed to
earn by departing is `departureCap`, times `1 / n`, and the inequality says that a quadratic in the
new price has no root where a departure would earn more.

Other punishments may work for less patient firms, but none can hold a firm below zero, since it can
always price at cost. So for any strategies the same inequality must hold with `k` in place of `N`.
This is Theorem 42. `Leancollusion.PowerSharesShutdown` shows that it is also enough, by a threat
that needs prices above `a`. The learning firms in the simulations need not follow any such plan.

## Definitions

* `marketGain`: what the firms earn together at a common price.
* `departureCap`: the most that a departure may earn, times the number of firms.

## Theorems

* `deviation_le_iff`: no departure earns more than a given amount iff one inequality holds.
* `power_grimTrigger_isSubgamePerfect_iff`: when grim trigger is an equilibrium.
* `departureCap_of_isSustainable`: what any strategies that sustain a price require.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {n : ℕ} {a k δ : ℝ}

/-- What the firms earn together at the common price `p`, while there is demand. -/
def marketGain (a k p : ℝ) : ℝ := (p - k) * (a - p)

/-- The most that a departure from the price `P` may earn, times the number of firms, if it is
punished by the price `N` forever. -/
noncomputable def departureCap (a k δ P N : ℝ) : ℝ :=
  (marketGain a k P - δ * marketGain a k N) / (1 - δ)

/-- No departure from a common price earns more than `D / n` iff `D` passes one inequality. -/
theorem deviation_le_iff (hn : 0 < n) (hk : 0 < k) (P : {p : ℝ // 0 < p}) (hPa : P.val < a)
    (hka : k < a) {D : ℝ} (hD : 0 < D) (i : Fin n) :
    (∀ x, (powerGame n a k).payoff i (Function.update (samePrice n P) i x) ≤ D / n) ↔
      P.val ^ 2 * (n * a - ((n : ℝ) - 1) * P.val + k) ^ 2 ≤
        4 * (((n : ℝ) - 1) * D + P.val ^ 2) * (D + k * (n * a - ((n : ℝ) - 1) * P.val)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hP := P.2
  set A := n * a - ((n : ℝ) - 1) * P.val with hA
  have hAk : k < A := by linarith [mul_le_mul_of_nonneg_left hPa.le hn1]
  set c := ((n : ℝ) - 1) * D + P.val ^ 2 with hc
  have hc0 : 0 < c := by positivity
  -- While there is demand, a departure earns too much iff a quadratic is negative.
  have hdev : ∀ x : {p : ℝ // 0 < p}, x.val ≤ A →
      ((powerGame n a k).payoff i (Function.update (samePrice n P) i x) ≤ D / n ↔
        0 ≤ c * x.val ^ 2 - P.val ^ 2 * (A + k) * x.val + P.val ^ 2 * (D + k * A)) := by
    intro x hx
    have hpos : 0 < P.val ^ 2 + ((n : ℝ) - 1) * x.val ^ 2 := by positivity
    have hdem : a - (x.val + ((n : ℝ) - 1) * P.val) / n = (A - x.val) / n := by
      rw [hA]
      field_simp
      ring
    rw [powerGame_deviation hn, hdem, max_eq_right (div_nonneg (sub_nonneg.2 hx) hn0.le),
      ← mul_div_assoc, div_le_div_iff_of_pos_right hn0, ← mul_div_assoc, div_mul_eq_mul_div,
      div_le_iff₀ hpos, ← sub_nonneg]
    refine iff_of_eq (congrArg _ ?_)
    rw [hc]
    ring
  have hsq : ∀ x : ℝ, 4 * c * (c * x ^ 2 - P.val ^ 2 * (A + k) * x + P.val ^ 2 * (D + k * A)) =
      (2 * c * x - P.val ^ 2 * (A + k)) ^ 2 +
        P.val ^ 2 * (4 * c * (D + k * A) - P.val ^ 2 * (A + k) ^ 2) := by
    intro x
    ring
  constructor
  · intro h
    -- Use the price at which the quadratic is lowest.
    have hx0 : 0 < P.val ^ 2 * (A + k) / (2 * c) :=
      div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
    have hlow : 2 * c * (P.val ^ 2 * (A + k) / (2 * c)) = P.val ^ 2 * (A + k) :=
      mul_div_cancel₀ _ (by positivity)
    set x := P.val ^ 2 * (A + k) / (2 * c)
    have hq : 0 ≤ c * x ^ 2 - P.val ^ 2 * (A + k) * x + P.val ^ 2 * (D + k * A) := by
      rcases le_total x A with hxA | hxA
      · exact (hdev ⟨x, hx0⟩ hxA).1 (h _)
      · have h1 : 0 ≤ (x - k) * (x - A) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ P.val ^ 2 * ((x - k) * (x - A)) := by positivity
        have h3 : 0 ≤ ((n : ℝ) - 1) * D * x ^ 2 + P.val ^ 2 * D := by positivity
        rw [hc]
        linarith
    have := hsq x
    rw [hlow, sub_self] at this
    have h4 : 0 ≤ P.val ^ 2 * (4 * c * (D + k * A) - P.val ^ 2 * (A + k) ^ 2) := by
      have := mul_nonneg (show 0 ≤ 4 * c by positivity) hq
      linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h4 (by positivity))
  · intro h x
    rcases le_total x.val A with hxA | hxA
    · refine (hdev x hxA).2 (nonneg_of_mul_nonneg_right ?_ (show 0 < 4 * c by positivity))
      rw [hsq]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.2 h))
    · rw [powerGame_deviation hn, max_eq_left, mul_zero]
      · positivity
      · rw [sub_nonpos, le_div_iff₀ hn0]
        linarith

/-- **Theorem 41:** charging `P` until anyone departs, and the Nash price `N` from then on, is a
subgame-perfect equilibrium iff `departureCap` passes one inequality. -/
theorem power_grimTrigger_isSubgamePerfect_iff (hn : 0 < n) (hk : 0 < k) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (P N : {p : ℝ // 0 < p}) (hkP : k < P.val) (hPa : P.val < a)
    (hNa : N.val < a) (hN : (powerGame n a k).IsNash (samePrice n N))
    (hgain : marketGain a k N.val ≤ marketGain a k P.val) :
    IsSubgamePerfect (powerGame n a k) δ (grimTrigger (samePrice n P) (samePrice n N)) ↔
      P.val ^ 2 * (n * a - ((n : ℝ) - 1) * P.val + k) ^ 2 ≤
        4 * (((n : ℝ) - 1) * departureCap a k δ P.val N.val + P.val ^ 2) *
          (departureCap a k δ P.val N.val + k * (n * a - ((n : ℝ) - 1) * P.val)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < 1 - δ := sub_pos.2 hδ1
  have hpay : ∀ (Q : {p : ℝ // 0 < p}), Q.val < a → ∀ i,
      (powerGame n a k).payoff i (samePrice n Q) = marketGain a k Q.val / n := by
    intro Q hQ i
    rw [samePrice_payoff hn, max_eq_right (sub_pos.2 hQ).le, marketGain]
  have hP0 : 0 < marketGain a k P.val := mul_pos (sub_pos.2 hkP) (sub_pos.2 hPa)
  have hD : 0 < departureCap a k δ P.val N.val :=
    div_pos (by linarith [mul_le_mul_of_nonneg_left hgain hδ0, mul_pos hδ hP0]) hδ
  have hcap : ∀ y : ℝ, (1 - δ) * y + δ * (marketGain a k N.val / n) ≤ marketGain a k P.val / n ↔
      y ≤ departureCap a k δ P.val N.val / n := by
    intro y
    rw [departureCap, div_right_comm, le_div_iff₀ hδ, sub_div, mul_div_assoc]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    refine (deviation_le_iff hn hk P hPa (hkP.trans hPa) hD ⟨0, hn⟩).1 fun x => ?_
    rw [← hcap, ← hpay N hNa ⟨0, hn⟩, ← hpay P hPa ⟨0, hn⟩]
    by_cases hx : Function.update (samePrice n P) ⟨0, hn⟩ x = samePrice n P
    · rw [hx, hpay N hNa, hpay P hPa]
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgain hn0.le) hδ0
      linarith
    · exact constraint_of_isSubgamePerfect _ hδ0 hδ1 h _ x hx
  · intro h
    refine grimTrigger_isSubgamePerfect _ hδ0 hδ1 hN fun i x => ?_
    rw [hpay N hNa, hpay P hPa, hcap]
    exact (deviation_le_iff hn hk P hPa (hkP.trans hPa) hD i).2 h x

/-- **Theorem 42:** if any strategies sustain the price `P` in a subgame-perfect equilibrium, the
inequality of Theorem 41 holds with cost in place of the Nash price. -/
theorem departureCap_of_isSustainable (hn : 0 < n) (hk : 0 < k) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (P : {p : ℝ // 0 < p}) (hkP : k < P.val) (hPa : P.val < a)
    (h : IsSustainable (powerGame n a k) δ (samePrice n P)) :
    P.val ^ 2 * (n * a - ((n : ℝ) - 1) * P.val + k) ^ 2 ≤
      4 * (((n : ℝ) - 1) * departureCap a k δ P.val k + P.val ^ 2) *
        (departureCap a k δ P.val k + k * (n * a - ((n : ℝ) - 1) * P.val)) := by
  obtain ⟨σ, hσ, hplay⟩ := h
  have hδ : 0 < 1 - δ := sub_pos.2 hδ1
  let i : Fin n := ⟨0, hn⟩
  have hcap : departureCap a k δ P.val k = marketGain a k P.val / (1 - δ) := by
    rw [departureCap, show marketGain a k k = 0 by rw [marketGain, sub_self, zero_mul], mul_zero,
      sub_zero]
  have hD : 0 < departureCap a k δ P.val k := by
    rw [hcap]
    exact div_pos (mul_pos (sub_pos.2 hkP) (sub_pos.2 hPa)) hδ
  -- Pricing at cost forever guarantees zero.
  have hsec : ∀ h, ((0 : ℝ) : EReal) ≤ value (powerGame n a k) δ σ h i :=
    le_value_of_secure hδ0 hδ1 hσ (x := ⟨k, hk⟩) fun p hp => by
      change 0 ≤ ((p i).val - k) * _ * _
      rw [hp, sub_self, zero_mul, zero_mul]
  refine (deviation_le_iff hn hk P hPa (hkP.trans hPa) hD i).1 fun x => ?_
  have hle := oneShot_le_value _ hδ0 hσ hsec [] x
  have hstart : (fun j => σ j []) = samePrice n P := hplay 0
  rw [hstart, value_eq_of_play_eq hδ0 hδ1 hplay, samePrice_payoff hn,
    max_eq_right (sub_pos.2 hPa).le, mul_zero, add_zero] at hle
  rw [hcap, div_right_comm, le_div_iff₀ hδ, mul_comm]
  exact EReal.coe_le_coe_iff.mp hle

end Leancollusion

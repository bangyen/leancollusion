/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PunishmentPayoffs
public import Leancollusion.ScreenCap
import Mathlib.Tactic

/-!
# When firms attain the cap on the screen

Theorem 11 caps the markup screen for any pure strategies. When
`((n + 1) / (2 * (n - 1))) ^ 2 ≤ δ`, which needs at least four firms, the cap is attained: one
period of flooding the market sustains it. For less patient firms it is still a cap, but it may not
be attained.

## Theorems

* `exists_flood`: a punishment quantity that loses a given amount.
* `leastQuantityAny_isSubgamePerfect`: patient enough firms attain the cap.

## References

* Dilip Abreu (1986), *Extremal Equilibria of Oligopolistic Supergames*, Journal of Economic Theory
  39(1), 191-225.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- Some common quantity loses each firm exactly `L`. If `L` is large, a firm's best reply to it is
to shut down. -/
theorem exists_flood (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) {L : ℝ}
    (hL : (a - k) ^ 2 / (b * ((n : ℝ) - 1) ^ 2) ≤ L) :
    ∃ x : ℝ, 0 ≤ x ∧ a - k ≤ ((n : ℝ) - 1) * b * x ∧ x * (a - b * (n * x) - k) = -L := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm : 0 < a - k := sub_pos.mpr hk
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  set r := √((a - k) ^ 2 + 4 * n * b * L) with hr
  have hr2 : r ^ 2 = (a - k) ^ 2 + 4 * n * b * L := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrn : (a - k) * (((n : ℝ) + 1) / ((n : ℝ) - 1)) ≤ r := by
    refine Real.le_sqrt_of_sq_le ?_
    have h := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 4 * n * b)
    have hid : ((a - k) * (((n : ℝ) + 1) / ((n : ℝ) - 1))) ^ 2 =
        (a - k) ^ 2 + 4 * n * b * ((a - k) ^ 2 / (b * ((n : ℝ) - 1) ^ 2)) := by
      field_simp
      ring
    linarith
  refine ⟨((a - k) + r) / (2 * n * b), by positivity, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hrn hn1.le
    have hid : ((n : ℝ) - 1) * ((a - k) * (((n : ℝ) + 1) / ((n : ℝ) - 1))) =
        (a - k) * ((n : ℝ) + 1) := by
      field_simp
    have hx : ((n : ℝ) - 1) * b * (((a - k) + r) / (2 * n * b)) =
        ((n : ℝ) - 1) * ((a - k) + r) / (2 * n) := by
      field_simp
    rw [hx, le_div_iff₀ (by positivity)]
    linarith
  · have hx : ((a - k) + r) / (2 * n * b) * (a - b * (n * (((a - k) + r) / (2 * n * b))) - k) =
        ((a - k) ^ 2 - r ^ 2) / (4 * n * b) := by
      field_simp
      ring
    rw [hx, hr2]
    field_simp
    ring

/-- Patient enough firms attain the cap, by flooding the market for one period after a departure. -/
theorem leastQuantityAny_isSubgamePerfect (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ1 : δ < 1)
    (hδ : (((n : ℝ) + 1) / (2 * ((n : ℝ) - 1))) ^ 2 ≤ δ) (q : {q : ℝ // 0 ≤ q})
    (hq : q.val = leastQuantityAny n a b k δ) :
    ∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧ ∀ t, play σ [] t = uniformProfile n q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm : 0 < a - k := sub_pos.mpr hk
  have hδ0 : 0 ≤ δ := (sq_nonneg _).trans hδ
  have hδ' : 0 < 1 - δ := sub_pos.mpr hδ1
  have hw := capDenominator_pos hn hδ1
  -- At the least quantity, cheating once and then shutting down exactly breaks even.
  have hprofit : q.val * (a - b * (n * q.val) - k) =
      (1 - δ) * (b * bestReply n a b k q.val ^ 2) := by
    rw [← sub_eq_zero, security_slack hb hn hδ0 hδ1, ← hq, sub_self, zero_mul, mul_zero]
  have hreply : b * bestReply n a b k q.val =
      (a - k) / (((n : ℝ) + 1) - ((n : ℝ) - 1) * √δ) := by
    have hw' := hw.ne'
    rw [bestReply, hq, leastQuantityAny]
    obtain ⟨w, hwr⟩ : ∃ w, w = ((n : ℝ) + 1) - ((n : ℝ) - 1) * √δ := ⟨_, rfl⟩
    rw [← hwr] at hw' ⊢
    field_simp
    rw [hwr]
    ring
  have hroot : ((n : ℝ) + 1) ≤ 2 * ((n : ℝ) - 1) * √δ := by
    have h := Real.le_sqrt_of_sq_le hδ
    rwa [div_le_iff₀' (by linarith)] at h
  have hL : (a - k) ^ 2 / (b * ((n : ℝ) - 1) ^ 2) ≤ δ * (b * bestReply n a b k q.val ^ 2) := by
    have hle : (a - k) / ((n : ℝ) - 1) ≤ √δ * (b * bestReply n a b k q.val) := by
      rw [hreply, ← mul_div_assoc, div_le_div_iff₀ hn1 hw]
      linarith [mul_le_mul_of_nonneg_left hroot hm.le]
    have hsq := pow_le_pow_left₀ (div_nonneg hm.le hn1.le) hle 2
    rw [mul_pow, Real.sq_sqrt hδ0] at hsq
    rw [← div_div, div_le_iff₀ (by positivity), div_right_comm, div_le_iff₀ hb] at *
    rw [div_pow, div_le_iff₀ (by positivity)] at hsq
    linarith
  obtain ⟨x, hx0, hxbig, hxloss⟩ := exists_flood hb hk hn hL
  have hstick : ∀ i, stickValue (game n a b k) δ (uniformProfile n q)
      (uniformProfile n ⟨x, hx0⟩) i = 0 := by
    intro i
    rw [stickValue, uniform_payoff, uniform_payoff, hprofit]
    change (1 - δ) * (x * (a - b * (n * x) - k)) + _ = 0
    rw [hxloss]
    ring
  refine ⟨stickAndCarrot (uniformProfile n q) (uniformProfile n ⟨x, hx0⟩),
    stickAndCarrot_isSubgamePerfect _ hδ0 hδ1 (fun i y => ?_) (fun i y => ?_),
    play_stickAndCarrot _ _⟩
  · rw [hstick, uniform_payoff, hprofit, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp
      (uniform_deviation_gap (a := a) (k := k) hb q y i ▸ mul_nonneg hb.le (sq_nonneg _))) hδ'.le
  · rw [hstick, mul_zero, add_zero, cheater_payoff]
    refine mul_nonpos_of_nonneg_of_nonpos hδ'.le (mul_nonpos_of_nonneg_of_nonpos y.property ?_)
    change a - b * (((n : ℝ) - 1) * x + y.val) - k ≤ 0
    linarith [mul_nonneg hb.le y.property]

end Leancollusion

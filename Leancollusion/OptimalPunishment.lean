/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PartialCollusion
public import Leancollusion.StickAndCarrot
import Leancollusion.OneShot
import Mathlib.Tactic

/-!
# Theorem 6: the best any punishment can do

Theorem 4 finds when grim trigger sustains the monopoly output. Here any pure strategies are
allowed.

A firm can always produce nothing and earn zero, so no threat is worse than zero forever. Hence no
subgame-perfect equilibrium shares the monopoly output in every period unless
`((n - 1) / (n + 1)) ^ 2 ≤ δ`. With at least six firms this is also enough: one period of flooding
the market, followed by a return to collusion, holds a deviator to exactly zero. This threshold is
strictly below the grim-trigger one.

With fewer than six firms the lower bound still holds, but the punishment used here needs
`4 * n / (n + 1) ^ 2 ≤ δ` as well. `Leancollusion.SmallCartels` finds a better one for them, and
`Leancollusion.TargetedCartels` one that reaches the bound with five. The
punishment here sells below cost, and may need a negative price, since prices are not truncated at
zero.

From Abreu (1986) this takes the question and the form of the punishment. The thresholds are worked
out here for the linear Cournot game.

## Definitions

* `leastDiscount`: a lower limit on the discount factors at which the monopoly output can be shared.

## Theorems

* `leastDiscount_le_iff`: the threshold as an inequality in profits.
* `leastDiscount_lt_one`: it is below 1.
* `leastDiscount_le_of_isRepeatedNash`: no equilibrium does better, even with empty threats.
* `exists_flood`: a punishment quantity that loses a given amount.
* `exists_isSubgamePerfect`: a punishment that reaches the threshold.
* `collusion_sustainable_iff`: the exact threshold with at least six firms.
* `leastDiscount_lt_criticalDiscount`: it is strictly below the grim-trigger threshold.

## References

* Dilip Abreu (1986), *Extremal Equilibria of Oligopolistic Supergames*, Journal of Economic Theory
  39(1), 191–225. [DOI: 10.1016/0022-0531(86)90025-6](https://doi.org/10.1016/0022-0531(86)90025-6).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- A lower limit on the discount factors at which the monopoly output can be shared. Nash
equilibria of the repeated game reach it for any `n ≥ 2`, and subgame-perfect ones iff `n ≥ 5`. -/
noncomputable def leastDiscount (n : ℕ) : ℝ := (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ 2

/-- The threshold says that one period of the best deviation, then zero forever, does not pay. -/
theorem leastDiscount_le_iff (hb : 0 < b) (hk : k < a) (hn : 0 < n) :
    leastDiscount n ≤ δ ↔ (1 - δ) * deviationProfit n a b k ≤ collusiveProfit n a b k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : 0 < (a - k) ^ 2 := pow_pos (by linarith) 2
  rw [← sub_nonneg, ← sub_nonneg (b := (1 - δ) * _)]
  have hfactor : collusiveProfit n a b k - (1 - δ) * deviationProfit n a b k =
      (a - k) ^ 2 * ((n : ℝ) + 1) ^ 2 / (16 * b * (n : ℝ) ^ 2) * (δ - leastDiscount n) := by
    unfold collusiveProfit deviationProfit leastDiscount
    field_simp
    ring
  rw [hfactor, mul_nonneg_iff_of_pos_left (by positivity)]

/-- The limit is below 1, so firms that are patient enough are above it. -/
theorem leastDiscount_lt_one (hn : 0 < n) : leastDiscount n < 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [leastDiscount, div_pow, div_lt_one (by positivity)]
  nlinarith

/-- **Theorem 6, lower bound:** below `leastDiscount`, no Nash equilibrium of the repeated game, and
so no subgame-perfect one, shares the monopoly output in every period. -/
theorem leastDiscount_le_of_isRepeatedNash (hb : 0 < b) (hk : k < a) (hn : 0 < n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsRepeatedNash (game n a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) :
    leastDiscount n ≤ δ := by
  rw [leastDiscount_le_iff hb hk hn]
  let i : Fin n := ⟨0, hn⟩
  -- Deviate as well as possible once, then shut down.
  have hle := secure_le_value hδ0 hδ1 hσ (fun q hq => (shutdown_payoff q i hq).ge)
    ⟨deviationQuantity n a b k, deviationQuantity_nonneg n hb hk.le⟩
  have hstart : (fun j => σ j []) = collusiveProfile n a b k hb hk.le := hplay 0
  rw [hstart, deviationProfit_eq, value_of_constant hδ0 hδ1 hplay, collusiveProfit_eq, mul_zero,
    add_zero] at hle
  exact EReal.coe_le_coe_iff.mp hle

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

/-- **Theorem 6, existence:** if firms are patient enough for the punishment to work, some
subgame-perfect equilibrium shares the monopoly output in every period. -/
theorem exists_isSubgamePerfect (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ1 : δ < 1)
    (hδ : leastDiscount n ≤ δ) (hflood : 4 * n / ((n : ℝ) + 1) ^ 2 ≤ δ) :
    ∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le := by
  have hδ0 : 0 ≤ δ := (sq_nonneg _).trans hδ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ' : 0 < 1 - δ := sub_pos.mpr hδ1
  -- Flooding loses today exactly what collusion earns from tomorrow on.
  have hL : (a - k) ^ 2 / (b * ((n : ℝ) - 1) ^ 2) ≤ δ * collusiveProfit n a b k / (1 - δ) := by
    rw [div_le_iff₀ (by positivity)] at hflood
    rw [collusiveProfit, ← mul_div_assoc, div_div, div_le_div_iff₀
      (mul_pos hb (pow_pos (by linarith) 2)) (by positivity)]
    have h := mul_nonneg (mul_nonneg (sq_nonneg (a - k)) hb.le) (sub_nonneg.mpr hflood)
    linarith
  obtain ⟨x, hx0, hxbig, hxloss⟩ := exists_flood hb hk hn hL
  have hxzero : (1 - δ) * (x * (a - b * (n * x) - k)) + δ * collusiveProfit n a b k = 0 := by
    rw [hxloss]
    field_simp
    ring
  set s := uniformProfile n ⟨x, hx0⟩ with hs
  have hstick : ∀ i, stickValue (game n a b k) δ (collusiveProfile n a b k hb hk.le) s i = 0 := by
    intro i
    rw [stickValue, collusiveProfit_eq, hs, uniform_payoff]
    exact hxzero
  refine ⟨stickAndCarrot (collusiveProfile n a b k hb hk.le) s,
    stickAndCarrot_isSubgamePerfect _ hδ0 hδ1 (fun i y => ?_) (fun i y => ?_),
    play_stickAndCarrot _ _⟩
  · rw [hstick, collusiveProfit_eq]
    linarith [mul_le_mul_of_nonneg_left (deviation_le hb hk.le i y) (sub_nonneg.mpr hδ1.le),
      (leastDiscount_le_iff hb hk (by omega)).1 hδ]
  · rw [hstick, mul_zero, add_zero]
    refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hδ1.le) ?_
    rw [game_payoff_update, profit_update]
    refine mul_nonpos_of_nonneg_of_nonpos y.property ?_
    simp only [hs, uniformProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith [mul_nonneg hb.le y.property]

/-- **Theorem 6:** with at least six firms, some subgame-perfect equilibrium shares the monopoly
output in every period iff `((n - 1) / (n + 1)) ^ 2 ≤ δ`. -/
theorem collusion_sustainable_iff (hb : 0 < b) (hk : k < a) (hn : 6 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) ↔ leastDiscount n ≤ δ := by
  refine ⟨fun ⟨σ, hσ, hplay⟩ =>
    leastDiscount_le_of_isRepeatedNash hb hk (by omega) hδ0 hδ1
      hσ.isRepeatedNash hplay, fun h => ?_⟩
  refine exists_isSubgamePerfect hb hk (by omega) hδ1 h (le_trans ?_ h)
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [leastDiscount, div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

/-- The limit is strictly below the grim-trigger threshold. -/
theorem leastDiscount_lt_criticalDiscount (hn : 0 < n) : leastDiscount n < criticalDiscount n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [leastDiscount, criticalDiscount, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hn0 2]

end Leancollusion

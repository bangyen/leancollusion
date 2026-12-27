/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PartialCollusion
public import Leancollusion.StickAndCarrot
import Mathlib.Tactic

/-!
# Theorem 6: the best any punishment can do

Theorem 4 finds when grim trigger sustains the monopoly output. Here the strategies are arbitrary.

A firm can always produce nothing and earn zero, so no threat is worse than zero forever. Hence no
subgame-perfect equilibrium shares the monopoly output in every period unless
`((n - 1) / (n + 1)) ^ 2 ≤ δ`. With at least six firms this is also enough: one period of flooding
the market, followed by a return to collusion, holds a deviator to exactly zero. This threshold is
strictly below the grim-trigger one.

With fewer than six firms the lower bound still holds, but the punishment used here needs
`4 * n / (n + 1) ^ 2 ≤ δ` as well. `Leancollusion.SmallCartels` finds a better one for them, and
`Leancollusion.FiveFirms` one that reaches the bound with five. The
punishment here sells below cost, and may need a negative price, since prices are not truncated at
zero.

## Definitions

* `leastDiscount`: the lowest discount factor at which the monopoly output can be shared.

## Theorems

* `leastDiscount_le_iff`: the threshold as an inequality in profits.
* `leastDiscount_le_of_isSubgamePerfect`: no subgame-perfect equilibrium does better.
* `exists_floodQuantity`: a quantity that wipes out all future gains from collusion.
* `exists_isSubgamePerfect`: a punishment that reaches the threshold.
* `collusion_sustainable_iff`: the exact threshold with at least six firms.
* `leastDiscount_lt_criticalDiscount`: it is strictly below the grim-trigger threshold.

## References

* Dilip Abreu (1986), *Extremal Equilibria of Oligopolistic Supergames*, Journal of Economic Theory
  39(1), 191-225.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- The lowest discount factor at which any punishment can sustain the monopoly output. -/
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

/-- **Theorem 6, lower bound:** below `leastDiscount`, no subgame-perfect equilibrium of any kind
shares the monopoly output in every period. -/
theorem leastDiscount_le_of_isSubgamePerfect (hb : 0 < b) (hk : k < a) (hn : 0 < n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) :
    leastDiscount n ≤ δ := by
  rw [leastDiscount_le_iff hb hk hn]
  let i : Fin n := ⟨0, hn⟩
  let x : {q : ℝ // 0 ≤ q} := ⟨deviationQuantity n a b k, deviationQuantity_nonneg n hb hk.le⟩
  -- Deviate as well as possible once, then shut down.
  let τ : RepeatedStrategy (fun _ : Fin n => {q : ℝ // 0 ≤ q}) i :=
    fun h => if h = [] then x else ⟨0, le_rfl⟩
  have hfirst : play (Function.update σ i τ) [] 0 =
      Function.update (collusiveProfile n a b k hb hk.le) i x := by
    rw [← hplay 0]
    funext j
    by_cases hj : j = i
    · subst hj
      change Function.update σ i τ i [] = _
      rw [Function.update_self, Function.update_self]
      exact ite_eq_left rfl
    · change Function.update σ i τ j [] = _
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
      rfl
  have hlater : ∀ t, (game n a b k).payoff i (play (Function.update σ i τ) [] (t + 1)) = 0 := by
    intro t
    have hzero : play (Function.update σ i τ) [] (t + 1) i = ⟨0, le_rfl⟩ := by
      change Function.update σ i τ i _ = _
      rw [Function.update_self]
      exact ite_eq_right (List.cons_ne_nil _ _)
    change (play (Function.update σ i τ) [] (t + 1) i).val * _ = 0
    rw [hzero, zero_mul]
  have hbest := deviation_gap hb hk.le i x
  rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hbest
  have hdev : value (game n a b k) δ (Function.update σ i τ) [] i =
      ((1 - δ) * deviationProfit n a b k + δ * 0 : ℝ) :=
    averagePayoff_eq hδ0 hδ1 (by rw [hfirst, ← hbest]) hlater
  have hpath : value (game n a b k) δ σ [] i =
      ((1 - δ) * collusiveProfit n a b k + δ * collusiveProfit n a b k : ℝ) :=
    averagePayoff_eq hδ0 hδ1 (by rw [hplay, collusiveProfit_eq])
      (fun t => by rw [hplay, collusiveProfit_eq])
  have hle := hσ [] i τ
  rw [hdev, hpath] at hle
  linarith [EReal.coe_le_coe_iff.mp hle]

/-- When firms are patient enough, some quantity loses today exactly what collusion earns from
tomorrow on, and is so large that a firm's best reply to it is to shut down. -/
theorem exists_floodQuantity (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ1 : δ < 1)
    (hδ : 4 * n / ((n : ℝ) + 1) ^ 2 ≤ δ) :
    ∃ x : ℝ, 0 ≤ x ∧ a - k ≤ ((n : ℝ) - 1) * b * x ∧
      (1 - δ) * (x * (a - b * (n * x) - k)) + δ * collusiveProfit n a b k = 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm : 0 < a - k := sub_pos.mpr hk
  have hδ' : 0 < 1 - δ := sub_pos.mpr hδ1
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  set r := √(1 + δ / (1 - δ)) with hr
  have hr2 : r ^ 2 = 1 + δ / (1 - δ) := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨(a - k) * (1 + r) / (2 * n * b), by positivity, ?_, ?_⟩
  · -- This is where the lower bound on `δ` is used.
    have hrn : ((n : ℝ) + 1) / ((n : ℝ) - 1) ≤ r := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsum : 1 + δ / (1 - δ) = 1 / (1 - δ) := by
        field_simp
        ring
      rw [hsum, div_pow, div_le_div_iff₀ (pow_pos hn1 2) hδ']
      rw [div_le_iff₀ (by positivity)] at hδ
      linarith
    rw [div_le_iff₀ hn1] at hrn
    have hx : ((n : ℝ) - 1) * b * ((a - k) * (1 + r) / (2 * n * b)) =
        (a - k) * ((((n : ℝ) - 1) * (1 + r)) / (2 * n)) := by
      field_simp
    rw [hx]
    refine le_mul_of_one_le_right hm.le ((one_le_div (by positivity)).mpr ?_)
    linarith
  · have hx : (a - k) * (1 + r) / (2 * n * b) *
          (a - b * (n * ((a - k) * (1 + r) / (2 * n * b))) - k) =
        (a - k) ^ 2 * (1 - r ^ 2) / (4 * b * n) := by
      field_simp
      ring
    rw [hx, hr2, collusiveProfit]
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
  obtain ⟨x, hx0, hxbig, hxzero⟩ := exists_floodQuantity hb hk hn hδ1 hflood
  set s := uniformProfile n ⟨x, hx0⟩ with hs
  have hstick : ∀ i, stickValue (game n a b k) δ (collusiveProfile n a b k hb hk.le) s i = 0 := by
    intro i
    rw [stickValue, collusiveProfit_eq, hs, uniform_payoff]
    exact hxzero
  refine ⟨stickAndCarrot (collusiveProfile n a b k hb hk.le) s,
    stickAndCarrot_isSubgamePerfect _ hδ0 hδ1 (fun i y => ?_) (fun i y => ?_),
    play_stickAndCarrot _ _⟩
  · rw [hstick, collusiveProfit_eq]
    have hle := sub_nonneg.mp (deviation_gap hb hk.le i y ▸ mul_nonneg hb.le (sq_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hδ1.le),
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
    leastDiscount_le_of_isSubgamePerfect hb hk (by omega) hδ0 hδ1 hσ hplay, fun h => ?_⟩
  refine exists_isSubgamePerfect hb hk (by omega) hδ1 h (le_trans ?_ h)
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [leastDiscount, div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

/-- The best punishment needs strictly less patience than grim trigger. -/
theorem leastDiscount_lt_criticalDiscount (hn : 0 < n) : leastDiscount n < criticalDiscount n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [leastDiscount, criticalDiscount, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hn0 2]

end Leancollusion

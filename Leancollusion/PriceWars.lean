/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.TemporaryPunishment

/-!
# Theorem 26: price wars that end

Firms only see an alarm, which sounds with probability `α` when everyone kept to the agreement and
`β` when someone departed. It starts `T` periods of the stage-game Nash equilibrium, after which
they collude again. So price wars happen although nobody cheats.

Cheating does not pay iff the gain from the best departure is at most what the likelier price war
costs. A longer price war never raises the value of colluding, since false alarms cost at least as
much. So among the lengths that deter cheating, the shortest is at least as good for the firms.

This looks at one cheater at a time. It may follow any plan, and the plan may depend on every alarm
so far. As in `Leancollusion.NoisyDetection`, no equilibrium of a game with alarms is formalized.

The idea is that of Green and Porter (1984). Their firms see a market price that depends on a random
shock. Here the signal is only an alarm with two given probabilities.

## Theorems

* `tendsto_horizonValue`: `temporaryValue` is the value of keeping to the agreement.
* `temporary_iff`: the exact condition for no plan to do better in the long run.
* `price_war_iff`: that condition for the Cournot game.
* `temporaryValue_antitone`: longer price wars never raise the value of the agreement.
* `tendsto_temporaryValue`: in the limit it is the value in Theorem 24.

## References

* Edward J. Green and Robert H. Porter (1984), *Noncooperative Collusion under Imperfect Price
  Information*, Econometrica 52(1), 87–100.
  [DOI: 10.2307/1911462](https://doi.org/10.2307/1911462).
-/

@[expose] public section

namespace Leancollusion

open Filter MathEconLib.Competition.Cournot

variable {X : Type*} {δ α β pc pn d : ℝ} {f : X → ℝ} {c : X} {T : ℕ}

/-- Over a long horizon, keeping to the agreement is worth `temporaryValue`. -/
theorem tendsto_horizonValue (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hc : f c = pc) : Tendsto (fun N => horizonValue δ α β pn T f c (fun _ => c) N []) atTop
      (nhds (temporaryValue δ α pc pn T)) := by
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const
    (|pn| + |temporaryValue δ α pc pn T - pn|)
  rw [zero_mul] at hpow
  have hsub := squeeze_zero_norm (fun N => (Real.norm_eq_abs _).le.trans
    (abs_horizonValue_sub_le (β := β) (pn := pn) (T := T) (x := fun _ => c) hδ0 hδ1 hα0 hα1 hc N []
      fun _ => rfl)) hpow
  have hlim := hsub.add_const (temporaryValue δ α pc pn T)
  rw [show punishLeft T [] = 0 from rfl, phaseValue_zero, zero_add] at hlim
  exact hlim.congr fun N => sub_add_cancel _ _

/-- **Theorem 26:** over a long horizon no plan does better than keeping to the agreement iff the
gain from the best departure is at most what the likelier punishment costs. -/
theorem temporary_iff (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hc : f c = pc) (hd : ∀ y, f y ≤ d) {y : X} (hy : f y = d) (hcd : pc < d)
    (hcn : pn ≤ pc) :
    (∀ (x : List Bool → X) (ε : ℝ), 0 < ε → ∀ᶠ N in atTop,
      horizonValue δ α β pn T f c x N [] ≤ temporaryValue δ α pc pn T + ε) ↔
        (d - pc) * (1 - δ * (1 - α * (1 - δ ^ T))) ≤
          δ * (β - α) * (1 - δ ^ T) * (pc - pn) := by
  classical
  have hden := temporary_denominator_pos hδ0 hδ1 hα0 T
  have hV := temporaryValue_eq (pc := pc) (pn := pn) hδ0 hδ1 hα0 T
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1
  have hkey : (1 - δ) * d + δ * ((1 - β) * temporaryValue δ α pc pn T +
      β * phaseValue δ α pc pn T T) ≤ temporaryValue δ α pc pn T ↔
        (d - pc) * (1 - δ * (1 - α * (1 - δ ^ T))) ≤
          δ * (β - α) * (1 - δ ^ T) * (pc - pn) := by
    obtain ⟨g, hg⟩ : ∃ g, g = temporaryValue δ α pc pn T - pn := ⟨_, rfl⟩
    have hgd : g * (1 - δ * (1 - α * (1 - δ ^ T))) = (1 - δ) * (pc - pn) := by
      rw [hg, temporaryValue, add_sub_cancel_left]
      exact div_mul_cancel₀ _ hden.ne'
    have hid : (temporaryValue δ α pc pn T - ((1 - δ) * d + δ * ((1 - β) *
        temporaryValue δ α pc pn T + β * phaseValue δ α pc pn T T))) *
          (1 - δ * (1 - α * (1 - δ ^ T))) =
            (1 - δ) * (δ * (β - α) * (1 - δ ^ T) * (pc - pn) -
              (d - pc) * (1 - δ * (1 - α * (1 - δ ^ T)))) := by
      rw [phaseValue, ← hg, show temporaryValue δ α pc pn T = pn + g by rw [hg]; ring]
      linear_combination (1 - δ * (1 - β * (1 - δ ^ T))) * hgd
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hden, hid,
      mul_nonneg_iff_of_pos_left (sub_pos.mpr hδ1), sub_nonneg]
  rw [← hkey]
  constructor
  · intro h
    -- Depart once and then keep to the agreement.
    have hyc : y ≠ c := fun heq => by
      rw [heq, hc] at hy
      exact hcd.ne hy
    set x : List Bool → X := fun s => if s = [] then y else c with hx
    set M := |pn| + |temporaryValue δ α pc pn T - pn|
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hsmall : ∀ᶠ N in atTop, δ ^ N * M < ε / 2 := by
      have hM := hpow.mul_const M
      rw [zero_mul] at hM
      exact hM.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN, hN'⟩ := (((tendsto_add_atTop_nat 1).eventually (h x (ε / 2) (by linarith))).and
      hsmall).exists
    have hkeep : ∀ (b : Bool) (s : List Bool), x (s ++ [b]) = c := fun b s =>
      ite_eq_right (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    have hf := (abs_le.mp (abs_horizonValue_sub_le (β := β) (pn := pn) (T := T) hδ0 hδ1 hα0 hα1 hc N
      [false] (hkeep false))).1
    have ht := (abs_le.mp (abs_horizonValue_sub_le (β := β) (pn := pn) (T := T) hδ0 hδ1 hα0 hα1 hc N
      [true] (hkeep true))).1
    rw [show punishLeft T [false] = 0 from rfl, phaseValue_zero] at hf
    rw [show punishLeft T [true] = T from rfl] at ht
    rw [horizonValue, ite_eq_left (show punishLeft T [] = 0 from rfl),
      show x [] = y from ite_eq_left rfl, ite_eq_right hyc, hy] at hN
    have h1 := mul_le_mul_of_nonneg_left hf (mul_nonneg hδ0 (sub_nonneg.mpr hβ1))
    have h2 := mul_le_mul_of_nonneg_left ht (mul_nonneg hδ0 hβ0)
    have h3 : δ * (δ ^ N * M) ≤ ε / 2 :=
      (mul_le_of_le_one_left (mul_nonneg (pow_nonneg hδ0 N)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))) hδ1.le).trans hN'.le
    linarith
  · intro h x ε hε
    have hlim := (hpow.mul_const pn).neg
    rw [zero_mul, neg_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN
    have hle := horizonValue_le hδ0 hδ1 hα0 hα1 hβ0 hβ1 hc hd hcn h x N []
    rw [show punishLeft T [] = 0 from rfl, phaseValue_zero] at hle
    linarith

/-- Theorem 26 for sharing the monopoly output in the Cournot game. -/
theorem price_war_iff {n : ℕ} {a b k : ℝ} (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (i : Fin n) :
    (∀ (x : List Bool → {q : ℝ // 0 ≤ q}) (ε : ℝ), 0 < ε → ∀ᶠ N in atTop,
      horizonValue δ α β (nashProfit n a b k) T (fun y => (game n a b k).payoff i
        (Function.update (collusiveProfile n a b k hb hk.le) i y))
          (collusiveProfile n a b k hb hk.le i) x N [] ≤
            temporaryValue δ α (collusiveProfit n a b k) (nashProfit n a b k) T + ε) ↔
      ((n : ℝ) + 1) ^ 2 * (1 - δ * (1 - α * (1 - δ ^ T))) ≤
        4 * n * (δ * (β - α) * (1 - δ ^ T)) := by
  have hord := payoff_ordering hb hk hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [temporary_iff (d := deviationProfit n a b k) hδ0 hδ1 hα0 hα1 hβ0 hβ1
    (by rw [Function.update_eq_self, collusiveProfit_eq]) (deviation_le hb hk.le i)
    (deviationProfit_eq hb hk.le i) hord.2 hord.1.le]
  have hsq : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  have hloss := nash_loss_eq (a := a) (k := k) hb (by omega : 0 < n)
  have hleft : (deviationProfit n a b k - collusiveProfit n a b k) *
      (1 - δ * (1 - α * (1 - δ ^ T))) * ((n : ℝ) + 1) ^ 2 =
        (deviationProfit n a b k - collusiveProfit n a b k) *
          (((n : ℝ) + 1) ^ 2 * (1 - δ * (1 - α * (1 - δ ^ T)))) := by ring
  have hright : δ * (β - α) * (1 - δ ^ T) * (collusiveProfit n a b k - nashProfit n a b k) *
      ((n : ℝ) + 1) ^ 2 = (deviationProfit n a b k - collusiveProfit n a b k) *
        (4 * n * (δ * (β - α) * (1 - δ ^ T))) := by
    linear_combination δ * (β - α) * (1 - δ ^ T) * hloss
  rw [← mul_le_mul_iff_of_pos_right hsq, hleft, hright,
    mul_le_mul_iff_of_pos_left (sub_pos.mpr hord.2)]

/-- A longer price war never raises the value of the agreement. -/
theorem temporaryValue_antitone (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hcn : pn ≤ pc) :
    Antitone (temporaryValue δ α pc pn) := by
  intro T T' hT
  have hpow : δ ^ T' ≤ δ ^ T := pow_le_pow_of_le_one hδ0 hδ1.le hT
  refine add_le_add_right (div_le_div_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr hδ1.le) (sub_nonneg.mpr hcn))
    (temporary_denominator_pos hδ0 hδ1 hα0 T) ?_) pn
  linarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hδ0 hα0)]

/-- As price wars get longer, the value of the agreement approaches the one of Theorem 24, where
they never end. -/
theorem tendsto_temporaryValue (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) :
    Tendsto (temporaryValue δ α pc pn) atTop (nhds (noisyValue δ α pc pn)) := by
  have hne : 1 - δ * (1 - α) ≠ 0 := by nlinarith [mul_nonneg hδ0 hα0]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1
  have hden := ((((hpow.const_sub 1).const_mul α).const_sub 1).const_mul δ).const_sub 1
  rw [sub_zero, mul_one] at hden
  have hlim := ((tendsto_const_nhds (x := (1 - δ) * (pc - pn))).div hden hne).const_add pn
  have hvalue : pn + (1 - δ) * (pc - pn) / (1 - δ * (1 - α)) = noisyValue δ α pc pn := by
    unfold noisyValue
    field_simp
    ring
  rw [hvalue] at hlim
  exact hlim

end Leancollusion

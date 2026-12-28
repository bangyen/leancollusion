/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.MirrorPunishment

/-!
# Theorem 7: the best one-period punishment for two to five firms

With at least six firms, one period of flooding the market reaches the limit of Theorem 6. With two
to five firms it does not. This file finds the best that a one-period punishment can do there, when
every firm produces the same quantity in the punishment: it sustains the monopoly output exactly
when `(n + 1) ^ 2 / (16 * n) ≤ δ`. The mirror punishment is the best one.

`Leancollusion.SymmetricPunishment` shows that longer punishments do no better, as long as they
treat all firms alike. Ones that treat firms differently do, by Theorem 9, but
not below the limit of Theorem 6.

The punishment has the stick-and-carrot form of Abreu (1986). The threshold is worked out here for
the linear Cournot game.

## Theorems

* `stickDiscount_le_of_isSubgamePerfect`: with two to five firms, no common quantity does better.
* `exists_stick_isSubgamePerfect_iff`: the exact threshold for two to five firms.
* `stickDiscount_lt_criticalDiscount`: it is strictly below the grim-trigger threshold.

## References

* Dilip Abreu (1986), *Extremal Equilibria of Oligopolistic Supergames*, Journal of Economic Theory
  39(1), 191–225. [DOI: 10.1016/0022-0531(86)90025-6](https://doi.org/10.1016/0022-0531(86)90025-6).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- With two to five firms, no common punishment quantity works below the threshold. -/
theorem stickDiscount_le_of_isSubgamePerfect (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hn5 : n ≤ 5)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (x : {q : ℝ // 0 ≤ q})
    (hσ : IsSubgamePerfect (game n a b k) δ
      (stickAndCarrot (collusiveProfile n a b k hb hk.le) (uniformProfile n x))) :
    stickDiscount n ≤ δ := by
  have hn0 : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR5 : (n : ℝ) ≤ 5 := by exact_mod_cast hn5
  have hm : 0 < a - k := sub_pos.mpr hk
  have hδ' : 0 < 1 - δ := sub_pos.mpr hδ1
  set i : Fin n := ⟨0, hn0⟩
  set c := collusiveProfile n a b k hb hk.le with hc
  set s := uniformProfile n x with hs
  have hV : stickValue (game n a b k) δ c s i =
      (1 - δ) * (x.val * (a - b * (n * x.val) - k)) + δ * collusiveProfit n a b k := by
    rw [stickValue, hc, collusiveProfit_eq, hs, uniform_payoff]
  have hloss := punishment_loss (a := a) (k := k) hb hn0 x.val
  -- Cheating on collusion must not pay.
  have hcoll : b * (((n : ℝ) + 1) / 2) ^ 2 *
      (symmetricQuantity n a b k - collusiveQuantity n a b k) ^ 2 ≤
        δ * (n * b * (x.val - collusiveQuantity n a b k) ^ 2) := by
    let y : {q : ℝ // 0 ≤ q} := ⟨deviationQuantity n a b k, deviationQuantity_nonneg n hb hk.le⟩
    have hbest : (game n a b k).payoff i (Function.update c i y) = deviationProfit n a b k :=
      deviationProfit_eq hb hk.le i
    have hon : IsOnTrack c s [] := trivial
    have hpre : prescribed c s [] = c := ite_eq_left hon
    have hne : Function.update c i y ≠ c := by
      intro heq
      rw [heq, hc, collusiveProfit_eq] at hbest
      exact (payoff_ordering hb hk hn).2.ne hbest
    have hcon := constraint_of_stickAndCarrot _ hδ0 hδ1 hσ [] i y (by rwa [hpre])
    rw [hpre, ite_eq_left hon, hV, hbest, hc, collusiveProfit_eq] at hcon
    rw [← collusion_gain hb hn0, ← hloss]
    refine le_of_mul_le_mul_left ?_ hδ'
    linarith
  have hd : 0 < symmetricQuantity n a b k - collusiveQuantity n a b k := by
    have h := monopoly_gap hb hk hn
    rw [nashTotalQuantity, ← div_lt_iff₀' (by linarith)] at h
    exact sub_pos.mpr h
  have hy : 0 < (x.val - collusiveQuantity n a b k) ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) fun h => ?_
    rw [← h, mul_zero, mul_zero] at hcoll
    exact absurd hcoll (not_le.mpr (by positivity))
  -- So the punishment differs from collusion, and its own constraint applies.
  have hsc : s ≠ c := by
    intro h
    have hv := congrArg Subtype.val (congrFun h i)
    change x.val = collusiveQuantity n a b k at hv
    rw [hv, sub_self, zero_pow two_ne_zero] at hy
    exact lt_irrefl _ hy
  have hoff : ¬ IsOnTrack c s [s] := fun h => hsc (h.trans (ite_eq_left trivial))
  have hpre : prescribed c s [s] = s := ite_eq_right hoff
  have hpunish : ∀ y : {q : ℝ // 0 ≤ q}, y ≠ x →
      (game n a b k).payoff i (Function.update s i y) ≤
        stickValue (game n a b k) δ c s i := by
    intro y hyx
    have hne : Function.update s i y ≠ s := fun h => hyx (by
      have hv := congrFun h i
      rwa [Function.update_self] at hv)
    have hcon := constraint_of_stickAndCarrot _ hδ0 hδ1 hσ [s] i y (by rwa [hpre])
    rw [hpre, ite_eq_right hoff] at hcon
    exact le_of_mul_le_mul_left (by linarith) hδ'
  rw [stickDiscount_le_iff hn0]
  rcases le_or_gt 0 (bestReply n a b k x.val) with hR | hR
  · -- The best reply is feasible: combine the two gains with the triangle inequality.
    have hpun : b * (((n : ℝ) + 1) / 2) ^ 2 * (x.val - symmetricQuantity n a b k) ^ 2 ≤
        δ * (n * b * (x.val - collusiveQuantity n a b k) ^ 2) := by
      rw [← punishment_gain hb, ← hloss]
      by_cases hyx : (⟨bestReply n a b k x.val, hR⟩ : {q : ℝ // 0 ≤ q}) = x
      · have hv : bestReply n a b k x.val = x.val := congrArg Subtype.val hyx
        have hzero : b * bestReply n a b k x.val ^ 2 - x.val * (a - b * (n * x.val) - k) = 0 := by
          have hdef : 2 * b * bestReply n a b k x.val = a - k - ((n : ℝ) - 1) * b * x.val := by
            unfold bestReply
            field_simp
          rw [hv] at hdef ⊢
          linear_combination x.val * hdef
        rw [hzero, hloss]
        positivity
      · have hle := hpunish _ hyx
        rw [hs, uniform_bestReply hb, ← hs, hV] at hle
        linarith
    have htri : (x.val - collusiveQuantity n a b k) ^ 2 ≤
        2 * (x.val - symmetricQuantity n a b k) ^ 2 +
          2 * (symmetricQuantity n a b k - collusiveQuantity n a b k) ^ 2 := by
      linarith [sq_nonneg ((x.val - symmetricQuantity n a b k) -
        (symmetricQuantity n a b k - collusiveQuantity n a b k))]
    have hsum := mul_le_mul_of_nonneg_left htri
      (mul_nonneg hb.le (sq_nonneg (((n : ℝ) + 1) / 2)))
    refine le_of_mul_le_mul_right ?_ (mul_pos hb hy)
    linarith
  · -- The best reply is to shut down, so the punishment must be worth at least zero.
    have hbig : a - k < ((n : ℝ) - 1) * b * x.val := by
      rw [bestReply, div_lt_iff₀ (by linarith)] at hR
      linarith
    have hx0 : (⟨0, le_rfl⟩ : {q : ℝ // 0 ≤ q}) ≠ x := by
      intro h
      rw [← h] at hbig
      linarith
    have hzero := hpunish _ hx0
    have hpay : (game n a b k).payoff i (Function.update s i ⟨0, le_rfl⟩) = 0 := by
      rw [game_payoff_update, profit_update, zero_mul]
    rw [hpay, hV] at hzero
    have hdist : (a - k) * ((n : ℝ) + 1) ≤
        2 * n * b * ((n : ℝ) - 1) * (x.val - collusiveQuantity n a b k) := by
      have hq : 2 * n * b * collusiveQuantity n a b k = a - k := by
        unfold collusiveQuantity monopolyQuantity
        field_simp
      linear_combination 2 * (n : ℝ) * hbig.le + ((n : ℝ) - 1) * hq
    have hsq := pow_le_pow_left₀ (by positivity) hdist 2
    have hprofit : 4 * n * b * collusiveProfit n a b k = (a - k) ^ 2 := by
      unfold collusiveProfit
      field_simp
    have hbound : (1 - δ) * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hm 2)
      have h1 := mul_le_mul_of_nonneg_left hsq hδ'.le
      have h2 : (1 - δ) * (n * b * (x.val - collusiveQuantity n a b k) ^ 2) ≤
          collusiveProfit n a b k := by
        rw [← hloss]
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ 4 * n * b * ((n : ℝ) - 1) ^ 2)
      linear_combination h1 + h3 + ((n : ℝ) - 1) ^ 2 * hprofit
    nlinarith

/-- **Theorem 7:** with two to five firms, some one-period punishment at a common quantity sustains
the monopoly output iff `(n + 1) ^ 2 / (16 * n) ≤ δ`. -/
theorem exists_stick_isSubgamePerfect_iff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hn5 : n ≤ 5)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ x : {q : ℝ // 0 ≤ q}, IsSubgamePerfect (game n a b k) δ
      (stickAndCarrot (collusiveProfile n a b k hb hk.le) (uniformProfile n x))) ↔
        stickDiscount n ≤ δ := by
  refine ⟨fun ⟨x, hσ⟩ => stickDiscount_le_of_isSubgamePerfect hb hk hn hn5 hδ0 hδ1 x hσ,
    fun h => ⟨⟨mirrorQuantity n a b k, ?_⟩, mirror_isSubgamePerfect hb hk hn hδ1 h _ rfl⟩⟩
  have hgap := monopoly_gap hb hk hn
  rw [nashTotalQuantity, ← div_lt_iff₀' (by exact_mod_cast (by omega : 0 < n))] at hgap
  have hq : collusiveQuantity n a b k < symmetricQuantity n a b k := hgap
  rw [mirrorQuantity]
  linarith [symmetricQuantity_nonneg n a b k hb hk.le]

/-- With two to five firms, the punishment needs strictly less patience than grim trigger. -/
theorem stickDiscount_lt_criticalDiscount (hn : 0 < n) (hn5 : n ≤ 5) :
    stickDiscount n < criticalDiscount n := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR5 : (n : ℝ) ≤ 5 := by exact_mod_cast hn5
  rw [stickDiscount, criticalDiscount]
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)

end Leancollusion

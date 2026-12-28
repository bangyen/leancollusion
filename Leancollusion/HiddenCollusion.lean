/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.JointDeviations
public import Leancollusion.PartialCollusion

/-!
# Theorem 33: collusion below a screen's threshold

Suppose that an authority only acts when the markup screen reads more than some threshold. Firms can
then collude just below it. This file finds what that is worth to them.

Industry profit is a quadratic in the price with its peak at the monopoly price. So a reading of `s`
gives the firms `s * (2 - s)` of what full collusion would add to the Nash profit, which is more
than `s`. A reading of one half already gives three quarters.

The authority is not a player here, and the screen is assumed to use the true demand and costs.

## Theorems

* `nash_industry_profit`: the firms' total profit at the Nash equilibrium.
* `output_of_screen`: total output, from the screen reading.
* `industry_gain`: the firms' total gain, from the screen reading.
* `exists_agreement_at_screen`: firms can choose any reading up to `maxScreen`, and what each gains.
* `exists_agreement_below`: some profitable agreement stays below any positive threshold.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k s δ : ℝ}

/-- The firms' total profit at the Nash equilibrium. -/
theorem nash_industry_profit (hb : 0 < b) :
    n * nashProfit n a b k =
      nashTotalQuantity n a b k * (a - b * nashTotalQuantity n a b k - k) := by
  unfold nashProfit nashTotalQuantity symmetricQuantity
  field_simp
  ring

/-- Total output, from the screen reading. -/
theorem output_of_screen (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) {Q : ℝ}
    (hs : markupScreen (a - b * Q) (a - b * nashTotalQuantity n a b k)
      (a - b * monopolyQuantity a b k) = s) :
    Q = nashTotalQuantity n a b k -
      s * (nashTotalQuantity n a b k - monopolyQuantity a b k) := by
  rw [markupScreen, div_eq_iff (price_gap_pos hb hk hn).ne'] at hs
  exact mul_left_cancel₀ hb.ne' (by linarith)

/-- **Theorem 33:** at a screen reading of `s`, the firms together gain `s * (2 - s)` times as much
as at the monopoly output, compared with the Nash equilibrium. The firms may produce different
quantities. -/
theorem industry_gain (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (q : Fin n → {q : ℝ // 0 ≤ q})
    (hs : markupScreen (a - b * ∑ i, (q i).val) (a - b * nashTotalQuantity n a b k)
      (a - b * monopolyQuantity a b k) = s) :
    ∑ i, (game n a b k).payoff i q - n * nashProfit n a b k =
      s * (2 - s) * (n * (collusiveProfit n a b k - nashProfit n a b k)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hM : 2 * (b * monopolyQuantity a b k) = a - k := by
    unfold monopolyQuantity
    field_simp
  have hC : n * collusiveProfit n a b k =
      monopolyQuantity a b k * (a - b * monopolyQuantity a b k - k) := by
    unfold collusiveProfit monopolyQuantity
    field_simp
    ring
  rw [sum_payoff, mul_sub (n : ℝ), nash_industry_profit hb, hC, output_of_screen hb hk hn hs]
  linear_combination -(s * (2 - s) * (nashTotalQuantity n a b k - monopolyQuantity a b k) -
    s * (nashTotalQuantity n a b k - monopolyQuantity a b k)) * hM

/-- Firms that produce the same quantity under grim trigger can choose any reading `s` up to
`maxScreen`. Each then gains `s * (2 - s)` times as much as by sharing the monopoly output. -/
theorem exists_agreement_at_screen (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hs0 : 0 < s) (hs1 : s ≤ 1) (hs : s ≤ maxScreen n δ) :
    ∃ q : {q : ℝ // 0 ≤ q},
      IsSubgamePerfect (game n a b k) δ
          (grimTrigger (uniformProfile n q) (symmetricProfile n a b k hb hk.le)) ∧
        markupScreen (a - b * (n * q.val)) (a - b * nashTotalQuantity n a b k)
          (a - b * monopolyQuantity a b k) = s ∧
        ∀ i, (game n a b k).payoff i (uniformProfile n q) - nashProfit n a b k =
          s * (2 - s) * (collusiveProfit n a b k - nashProfit n a b k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hgap := price_gap_pos (n := n) hb hk hn
  have hd := sub_pos.2 (monopoly_gap (n := n) hb hk hn)
  have hM : 0 ≤ monopolyQuantity a b k := div_nonneg (sub_nonneg.2 hk.le) (by linarith)
  set q := (nashTotalQuantity n a b k -
    s * (nashTotalQuantity n a b k - monopolyQuantity a b k)) / n with hqdef
  have hq0 : 0 ≤ q :=
    div_nonneg (by linarith [mul_le_of_le_one_left hd.le hs1]) hn0.le
  have hnq : n * q = nashTotalQuantity n a b k -
      s * (nashTotalQuantity n a b k - monopolyQuantity a b k) := mul_div_cancel₀ _ hn0.ne'
  have hqN : q < symmetricQuantity n a b k := by
    rw [hqdef, div_lt_iff₀' hn0]
    exact sub_lt_self _ (mul_pos hs0 hd)
  have hscreen : markupScreen (a - b * (n * q)) (a - b * nashTotalQuantity n a b k)
      (a - b * monopolyQuantity a b k) = s := by
    rw [markupScreen, div_eq_iff hgap.ne', hnq]
    ring
  refine ⟨⟨q, hq0⟩, ?_, hscreen, fun i => ?_⟩
  · exact (uniform_isSubgamePerfect_iff_screen hb hk hn hδ0 hδ1 ⟨q, hq0⟩ hqN).2
      (hscreen.trans_le hs)
  · have hsum : ∑ i, (uniformProfile n ⟨q, hq0⟩ i).val = n * q := by
      simp only [uniformProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have h := industry_gain hb hk hn (uniformProfile n ⟨q, hq0⟩) (hsum ▸ hscreen)
    simp only [uniform_payoff, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [uniform_payoff]
    exact mul_left_cancel₀ hn0.ne' (by linarith)

/-- Whatever positive threshold the screen uses, firms with any patience can collude below it and
all gain. -/
theorem exists_agreement_below (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : {q : ℝ // 0 ≤ q},
      IsSubgamePerfect (game n a b k) δ
          (grimTrigger (uniformProfile n q) (symmetricProfile n a b k hb hk.le)) ∧
        markupScreen (a - b * (n * q.val)) (a - b * nashTotalQuantity n a b k)
          (a - b * monopolyQuantity a b k) ≤ τ ∧
        ∀ i, nashProfit n a b k < (game n a b k).payoff i (uniformProfile n q) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmax : 0 < maxScreen n δ := div_pos (by positivity) (screenDenominator_pos hn hδ1)
  set s := min τ (min 1 (maxScreen n δ))
  have hs0 : 0 < s := lt_min hτ (lt_min one_pos hmax)
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨q, h, hscreen, hgain⟩ := exists_agreement_at_screen hb hk hn hδ0.le hδ1 hs0 hs1
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨q, h, hscreen.trans_le (min_le_left _ _), fun i => sub_pos.1 ?_⟩
  rw [hgain]
  exact mul_pos (mul_pos hs0 (by linarith)) (sub_pos.2 (payoff_ordering hb hk hn).1)

end Leancollusion

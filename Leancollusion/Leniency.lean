/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.Enforcement
import Mathlib.Tactic

/-!
# Theorem 34: leniency

As in Theorem 31, an authority finds the cartel with probability `ρ` in each period while the
agreement lasts, and fines each firm `F`. Now a firm that departs also reports the cartel, and is
spared the fine for that period.

Then the expected fine counts in full against colluding. In Theorem 31 it only counts by a factor
`δ * (1 - ρ)`, since a cheater pays it once as well. So with leniency a smaller fine deters as much.

As there, this is about one firm's best plan. The reporting firm pays nothing at all, and what
happens to the others does not matter to it.

Leniency programs were studied by Motta and Polo (2003). Their model of investigations, where
leniency can also make collusion easier, is not covered.

## Definitions

* `lenientPayoff`: expected payoffs in each period of a plan, when a departing firm is not fined.

## Theorems

* `lenient_collusion_iff`: when collusion survives leniency.
* `lenient_iff_higher_fine`: leniency works like a fine `1 / (δ * (1 - ρ))` times as high.
* `enforced_of_lenient`: collusion that survives leniency also survives without it.

## References

* Massimo Motta and Michele Polo (2003), *Leniency Programs and Cartel Prosecution*, International
  Journal of Industrial Organization 21(3), 347–379.
  [DOI: 10.1016/S0167-7187(02)00057-7](https://doi.org/10.1016/S0167-7187(02)00057-7).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ ρ F : ℝ}

open Classical in
/-- Firm `i`'s expected payoff in each period of the plan `x`, when its rivals share the monopoly
output. It only pays the fine `F`, with probability `ρ`, if it keeps to the agreement. -/
noncomputable def lenientPayoff (n : ℕ) (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) (ρ F : ℝ) (i : Fin n)
    (x : ℕ → {q : ℝ // 0 ≤ q}) : ℕ → ℝ :=
  noisyPayoff ρ 1 (nashProfit n a b k)
    (fun y => (game n a b k).payoff i (Function.update (collusiveProfile n a b k hb hk) i y) -
      if y = collusiveProfile n a b k hb hk i then ρ * F else 0)
    (collusiveProfile n a b k hb hk i) x

/-- **Theorem 34:** when a departing firm is spared the fine, no firm gains by any plan of
departures from the monopoly output iff this holds. -/
theorem lenient_collusion_iff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hF : 0 ≤ F) (i : Fin n) :
    (∀ x, averagePayoff δ (lenientPayoff n a b k hb hk.le ρ F i x) ≤
      averagePayoff δ (lenientPayoff n a b k hb hk.le ρ F i
        fun _ => collusiveProfile n a b k hb hk.le i)) ↔
      criticalDiscount n + ρ * F / (deviationProfit n a b k - nashProfit n a b k) ≤
        δ * (1 - ρ) := by
  classical
  have hord := payoff_ordering hb hk hn
  have hDN : 0 < deviationProfit n a b k - nashProfit n a b k :=
    sub_pos.2 (hord.1.trans hord.2)
  have hfine := mul_nonneg hρ0 hF
  have hbest := deviationProfit_eq (a := a) (k := k) hb hk.le i
  have hne : (⟨deviationQuantity n a b k, deviationQuantity_nonneg n hb hk.le⟩ : {q : ℝ // 0 ≤ q}) ≠
      collusiveProfile n a b k hb hk.le i := fun heq => by
    rw [heq, Function.update_eq_self, collusiveProfit_eq] at hbest
    exact hord.2.ne hbest
  have h := noisy_iff (δ := δ) (α := ρ) (β := 1) (pn := nashProfit n a b k)
    (pc := collusiveProfit n a b k - ρ * F) (d := deviationProfit n a b k)
    (c := collusiveProfile n a b k hb hk.le i)
    (f := fun y => (game n a b k).payoff i
      (Function.update (collusiveProfile n a b k hb hk.le) i y) -
        if y = collusiveProfile n a b k hb hk.le i then ρ * F else 0)
    hδ0 hδ1 hρ0 hρ1 zero_le_one le_rfl
    (by rw [Function.update_eq_self, collusiveProfit_eq, ite_eq_left rfl])
    (fun y => (sub_le_self _ (by split_ifs <;> linarith)).trans (deviation_le hb hk.le i y))
    (by rw [hbest, ite_eq_right hne, sub_zero]) (by linarith)
  refine h.trans ?_
  rw [← criticalDiscount_eq hb hk hn, ← add_div, div_le_iff₀ hDN]
  constructor <;> intro h <;> linarith

/-- Leniency works like a fine `1 / (δ * (1 - ρ))` times as high without it. -/
theorem lenient_iff_higher_fine (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hF : 0 ≤ F) (i : Fin n) :
    (∀ x, averagePayoff δ (lenientPayoff n a b k hb hk.le ρ F i x) ≤
      averagePayoff δ (lenientPayoff n a b k hb hk.le ρ F i
        fun _ => collusiveProfile n a b k hb hk.le i)) ↔
      ∀ x, averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ (F / (δ * (1 - ρ))) i x) ≤
        averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ (F / (δ * (1 - ρ))) i
          fun _ => collusiveProfile n a b k hb hk.le i) := by
  rw [lenient_collusion_iff hb hk hn hδ0.le hδ1 hρ0 hρ1.le hF,
    enforced_collusion_iff hb hk hn hδ0.le hδ1 hρ0 hρ1.le]
  have h1 : 1 - ρ ≠ 0 := (sub_pos.2 hρ1).ne'
  have hid : δ * (1 - ρ) * (1 - ρ * (F / (δ * (1 - ρ))) /
      (deviationProfit n a b k - nashProfit n a b k)) =
        δ * (1 - ρ) - ρ * F / (deviationProfit n a b k - nashProfit n a b k) := by
    have hw : δ * (1 - ρ) ≠ 0 := mul_ne_zero hδ0.ne' h1
    rw [mul_sub, mul_one, ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel₀ _ hw]
  rw [hid, le_sub_iff_add_le]

/-- Collusion that survives leniency would also survive without it. -/
theorem enforced_of_lenient (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hF : 0 ≤ F) (i : Fin n)
    (h : ∀ x, averagePayoff δ (lenientPayoff n a b k hb hk.le ρ F i x) ≤
      averagePayoff δ (lenientPayoff n a b k hb hk.le ρ F i
        fun _ => collusiveProfile n a b k hb hk.le i)) :
    ∀ x, averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ F i x) ≤
      averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ F i
        fun _ => collusiveProfile n a b k hb hk.le i) := by
  have hord := payoff_ordering hb hk hn
  rw [enforced_collusion_iff hb hk hn hδ0 hδ1 hρ0 hρ1]
  rw [lenient_collusion_iff hb hk hn hδ0 hδ1 hρ0 hρ1 hF] at h
  have hfine : 0 ≤ ρ * F / (deviationProfit n a b k - nashProfit n a b k) :=
    div_nonneg (mul_nonneg hρ0 hF) (sub_pos.2 (hord.1.trans hord.2)).le
  have hw1 : δ * (1 - ρ) ≤ 1 := (mul_le_of_le_one_right hδ0 (by linarith)).trans hδ1.le
  linarith [mul_le_of_le_one_left hfine hw1]

end Leancollusion

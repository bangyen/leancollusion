/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.NoisyDetection
import Mathlib.Tactic

/-!
# Theorem 31: detection and fines

An authority looks for the cartel. In each period while the agreement lasts, it finds it with
probability `ρ`. Then every firm pays a fine `F` and the agreement ends for good. Cheating also ends
it, and does not protect the cheater from that period's fine. After the end, firms earn the Nash
profit and pay no more fines.

Collusion lasts iff `δ * (1 - ρ) * (1 - ρ * F / (D - N))` is at least the threshold without an
authority, where `D` is the profit from cheating and `N` the Nash profit. So detection alone works
like impatience, and fines work on top of that.

Like Theorem 24, this is about one firm's best plan and not an equilibrium of a formal game. The
authority never fines firms that do not collude, and `ρ` does not depend on what the firms do.

The question of how enforcement changes what a cartel does is that of Block, Nold and Sidak (1981).
Their model, where the cartel chooses its price with detection in mind, is not covered.

## Definitions

* `enforcedPayoff`: expected payoffs in each period of a plan, with fines.

## Theorems

* `enforced_collusion_iff`: when collusion survives an authority.
* `enforced_collusion_no_fine`: detection without fines works like impatience.
* `fine_deters`: an expected fine that no firm is patient enough to accept.
* `enough_fine_deters`: any chance of detection deters with a high enough fine.

## References

* Michael Kent Block, Frederick Carl Nold and Joseph Gregory Sidak (1981), *The Deterrent Effect of
  Antitrust Enforcement*, Journal of Political Economy 89(3), 429–445.
  [DOI: 10.1086/260979](https://doi.org/10.1086/260979).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ ρ F : ℝ}

/-- Firm `i`'s expected payoff in each period of the plan `x`, when its rivals share the monopoly
output. Before the agreement ends, it pays the fine `F` with probability `ρ`. -/
noncomputable def enforcedPayoff (n : ℕ) (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) (ρ F : ℝ) (i : Fin n)
    (x : ℕ → {q : ℝ // 0 ≤ q}) : ℕ → ℝ :=
  noisyPayoff ρ 1 (nashProfit n a b k)
    (fun y => (game n a b k).payoff i
      (Function.update (collusiveProfile n a b k hb hk) i y) - ρ * F)
    (collusiveProfile n a b k hb hk i) x

/-- **Theorem 31:** with detection of probability `ρ` and a fine `F`, no firm gains by any plan of
departures from the monopoly output iff this holds. -/
theorem enforced_collusion_iff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (i : Fin n) :
    (∀ x, averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ F i x) ≤
      averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ F i
        fun _ => collusiveProfile n a b k hb hk.le i)) ↔
      criticalDiscount n ≤
        δ * (1 - ρ) * (1 - ρ * F / (deviationProfit n a b k - nashProfit n a b k)) := by
  have hord := payoff_ordering hb hk hn
  have hDN : 0 < deviationProfit n a b k - nashProfit n a b k :=
    sub_pos.2 (hord.1.trans hord.2)
  have h := noisy_iff (δ := δ) (α := ρ) (β := 1) (pn := nashProfit n a b k)
    (pc := collusiveProfit n a b k - ρ * F) (d := deviationProfit n a b k - ρ * F)
    (c := collusiveProfile n a b k hb hk.le i)
    (f := fun y => (game n a b k).payoff i
      (Function.update (collusiveProfile n a b k hb hk.le) i y) - ρ * F)
    hδ0 hδ1 hρ0 hρ1 zero_le_one le_rfl (by rw [Function.update_eq_self, collusiveProfit_eq])
    (fun y => sub_le_sub_right (deviation_le hb hk.le i y) _)
    (congrArg (· - ρ * F) (deviationProfit_eq hb hk.le i)) (sub_lt_sub_right hord.2 _)
  refine h.trans ?_
  rw [← criticalDiscount_eq hb hk hn, div_le_iff₀ hDN]
  have hid : δ * (1 - ρ) * (1 - ρ * F / (deviationProfit n a b k - nashProfit n a b k)) *
      (deviationProfit n a b k - nashProfit n a b k) =
        δ * (1 - ρ) * (deviationProfit n a b k - nashProfit n a b k - ρ * F) := by
    have := hDN.ne'
    field_simp
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Without fines, a chance `ρ` of detection has the same effect as a discount factor of
`δ * (1 - ρ)`. -/
theorem enforced_collusion_no_fine (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (i : Fin n) :
    (∀ x, averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ 0 i x) ≤
      averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ 0 i
        fun _ => collusiveProfile n a b k hb hk.le i)) ↔
      criticalDiscount n ≤ δ * (1 - ρ) := by
  rw [enforced_collusion_iff hb hk hn hδ0 hδ1 hρ0 hρ1, mul_zero, zero_div, sub_zero, mul_one]

/-- If the expected fine is at least what a firm gains per period by colluding, collusion never
lasts, however patient the firms are. -/
theorem fine_deters (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (i : Fin n)
    (hF : collusiveProfit n a b k - nashProfit n a b k ≤ ρ * F) :
    ¬ ∀ x, averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ F i x) ≤
      averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ F i
        fun _ => collusiveProfile n a b k hb hk.le i) := by
  have hord := payoff_ordering hb hk hn
  have hDN : 0 < deviationProfit n a b k - nashProfit n a b k :=
    sub_pos.2 (hord.1.trans hord.2)
  have hDC := sub_pos.2 hord.2
  rw [enforced_collusion_iff hb hk hn hδ0 hδ1 hρ0 hρ1, not_le, ← criticalDiscount_eq hb hk hn,
    lt_div_iff₀ hDN, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hDN.ne']
  have hw0 : 0 ≤ δ * (1 - ρ) := mul_nonneg hδ0 (sub_nonneg.2 hρ1)
  have hw1 : δ * (1 - ρ) < 1 := (mul_le_of_le_one_right hδ0 (by linarith)).trans_lt hδ1
  calc _ ≤ δ * (1 - ρ) * (deviationProfit n a b k - collusiveProfit n a b k) :=
        mul_le_mul_of_nonneg_left (by linarith) hw0
    _ < _ := mul_lt_of_lt_one_left hDC hw1

/-- However small the chance of detection, a high enough fine deters firms of any patience. -/
theorem enough_fine_deters (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (i : Fin n) :
    ∃ F, ∀ δ, 0 ≤ δ → δ < 1 →
      ¬ ∀ x, averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ F i x) ≤
        averagePayoff δ (enforcedPayoff n a b k hb hk.le ρ F i
          fun _ => collusiveProfile n a b k hb hk.le i) :=
  ⟨(collusiveProfit n a b k - nashProfit n a b k) / ρ, fun _ hδ0 hδ1 =>
    fine_deters hb hk hn hδ0 hδ1 hρ0.le hρ1 i (mul_div_cancel₀ _ hρ0.ne').ge⟩

end Leancollusion

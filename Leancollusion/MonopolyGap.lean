/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.Basic
import Mathlib.Tactic

/-!
# Theorem 2: the monopoly gap and the markup screen

Joint-monopoly output is strictly below Nash output when there are at least two firms, so the
markup screen has a `[0, 1]` scale with separated endpoints. This says nothing about how well the
screen detects collusion.

`regulator/screens.py` uses the same formula, but for a market where firms set prices and share
customers. The Nash price there is not the Cournot one, so the theorems here are not about that
market. Theorem 40 says when the scale makes sense there.

## Definitions

* `monopolyQuantity`: joint-monopoly output.
* `nashTotalQuantity`: total output at the Nash equilibrium.
* `markupScreen`: where a mean price lies between Nash and monopoly.

## Theorems

* `monopoly_optimal`: `monopolyQuantity` maximizes industry profit.
* `monopoly_gap`: monopoly output is below total Nash output.
* `price_gap_eq`: the price gap in closed form.
* `price_gap_pos`: the price gap is positive.
* `screen_nash_zero`: the screen is 0 at the Nash price.
* `screen_monopoly_one`: the screen is 1 at the monopoly price.

## References

* Jean Tirole (1988), *The Theory of Industrial Organization*, Ch. 1 and 5.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k : ℝ}

/-- Joint-monopoly output (Tirole 1988, Ch. 1). -/
noncomputable def monopolyQuantity (a b k : ℝ) : ℝ := (a - k) / (2 * b)

/-- Total output at the Nash equilibrium. -/
noncomputable def nashTotalQuantity (n : ℕ) (a b k : ℝ) : ℝ := n * symmetricQuantity n a b k

/-- No total output earns the industry more than `monopolyQuantity`. -/
theorem monopoly_optimal (hb : 0 < b) (Q : ℝ) :
    Q * (a - b * Q - k) ≤
      monopolyQuantity a b k * (a - b * monopolyQuantity a b k - k) := by
  have hM : 2 * b * monopolyQuantity a b k = a - k := by
    unfold monopolyQuantity
    field_simp
  have hgap : monopolyQuantity a b k * (a - b * monopolyQuantity a b k - k) -
      Q * (a - b * Q - k) = b * (Q - monopolyQuantity a b k) ^ 2 := by
    linear_combination (Q - monopolyQuantity a b k) * hM
  exact sub_nonneg.mp (hgap ▸ mul_nonneg hb.le (sq_nonneg _))

/-- The gap between the monopoly and Nash prices, which is the screen's denominator. -/
theorem price_gap_eq (n : ℕ) (hb : 0 < b) :
    (a - b * monopolyQuantity a b k) - (a - b * nashTotalQuantity n a b k) =
      (a - k) * ((n : ℝ) - 1) / (2 * ((n : ℝ) + 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold monopolyQuantity nashTotalQuantity symmetricQuantity
  field_simp
  ring

/-- With at least two firms, the monopoly price is strictly above the Nash price. -/
theorem price_gap_pos (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) :
    0 < (a - b * monopolyQuantity a b k) - (a - b * nashTotalQuantity n a b k) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [price_gap_eq n hb]
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- **Theorem 2:** with at least two firms, joint-monopoly output is strictly below Nash output.
(Tirole 1988, Ch. 5.) -/
theorem monopoly_gap (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) :
    monopolyQuantity a b k < nashTotalQuantity n a b k :=
  lt_of_mul_lt_mul_left (by linarith [price_gap_pos hb hk hn]) hb.le

/-- The markup screen: where a mean price lies between Nash (0) and monopoly (1). It only means this
when the two prices differ, as in `price_gap_pos`. If they are equal, Lean's division gives 0.
(The formula is that of `regulator/screens.py` in the regulator repository.) -/
noncomputable def markupScreen (pbar pN pM : ℝ) : ℝ := (pbar - pN) / (pM - pN)

/-- The screen is 0 at the Nash price. -/
theorem screen_nash_zero (pN pM : ℝ) : markupScreen pN pN pM = 0 := by
  rw [markupScreen, sub_self, zero_div]

/-- The screen is 1 at the monopoly price, and its denominator is not zero. -/
theorem screen_monopoly_one (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) :
    markupScreen (a - b * monopolyQuantity a b k)
      (a - b * nashTotalQuantity n a b k) (a - b * monopolyQuantity a b k) = 1 :=
  div_self (price_gap_pos hb hk hn).ne'

end Leancollusion

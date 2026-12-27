/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.OptimalPunishment
public import Leancollusion.Payoffs
import Mathlib.Tactic

/-!
# Theorem 17: collusion with threats that need not be credible

Theorem 6 gives a limit that no equilibrium can beat, and Theorem 10 reaches it with at least five
firms. For two to four firms the exact threshold of a subgame-perfect equilibrium is not found.

Here firms only need a Nash equilibrium of the repeated game, so they may threaten what they would
not want to carry out. Then the limit is exact for any number of firms from two up: they threaten to
flood the market forever. So for two to four firms, any gap between the limit and the exact
threshold is due to the threats having to be credible. `Leancollusion.CredibleThreats` and
`Leancollusion.TwoPeriodsAhead` show that there is one in each case. Flooding the market may need a
negative price, since prices are not truncated at zero.

## Theorems

* `flood_payoff_le`: no firm earns anything in a flooded market.
* `collusion_isRepeatedNash_iff`: the exact threshold for any number of firms.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- If the rivals of a firm flood the market, no quantity earns it anything. -/
theorem flood_payoff_le (hb : 0 < b) {x : {q : ℝ // 0 ≤ q}}
    (hx : a - k ≤ ((n : ℝ) - 1) * b * x.val) (i : Fin n) (y : {q : ℝ // 0 ≤ q}) :
    (game n a b k).payoff i (Function.update (uniformProfile n x) i y) ≤ 0 := by
  rw [cheater_payoff]
  refine mul_nonpos_of_nonneg_of_nonpos y.property ?_
  linarith [mul_nonneg hb.le y.property]

/-- **Theorem 17:** with at least two firms, some Nash equilibrium of the repeated game shares the
monopoly output in every period iff `((n - 1) / (n + 1)) ^ 2 ≤ δ`. -/
theorem collusion_isRepeatedNash_iff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsRepeatedNash (game n a b k) δ σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) ↔ leastDiscount n ≤ δ := by
  refine ⟨fun ⟨σ, hσ, hplay⟩ =>
    leastDiscount_le_of_isRepeatedNash hb hk (by omega) hδ0 hδ1 hσ hplay, fun h => ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let x : {q : ℝ // 0 ≤ q} :=
    ⟨(a - k) / (((n : ℝ) - 1) * b), div_nonneg (sub_nonneg.mpr hk.le) (mul_pos hn1 hb).le⟩
  have hx : a - k ≤ ((n : ℝ) - 1) * b * x.val :=
    (mul_div_cancel₀ (a - k) (mul_pos hn1 hb).ne').ge
  refine ⟨grimTrigger (collusiveProfile n a b k hb hk.le) (uniformProfile n x),
    grimTrigger_isRepeatedNash _ hδ0 hδ1 (v := fun _ => 0) (flood_payoff_le hb hx) fun i y => ?_,
    play_grimTrigger _ _⟩
  rw [mul_zero, add_zero, collusiveProfit_eq]
  exact (mul_le_mul_of_nonneg_left (deviation_le hb hk.le i y) (sub_nonneg.mpr hδ1.le)).trans
    ((leastDiscount_le_iff hb hk (by omega)).1 h)

end Leancollusion

/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.OptimalPunishment
import Leancollusion.TargetedCartels
import Leancollusion.TwoPeriodsAhead
import Mathlib.Tactic

/-!
# Theorem 20: only cartels of five or more reach the limit

At the limit of Theorem 6, some subgame-perfect equilibrium shares the monopoly output iff there are
at least five firms. Theorem 10 has the equilibrium, and Theorem 19 rules out two, three and four
firms.

## Theorems

* `limit_attained_iff`: the limit is reached iff there are at least five firms.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k : ℝ}

/-- **Theorem 20:** at the limit of Theorem 6 itself, some subgame-perfect equilibrium shares the
monopoly output in every period iff there are at least five firms. -/
theorem limit_attained_iff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) :
    (∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) (leastDiscount n) σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) ↔ 5 ≤ n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ leastDiscount n := sq_nonneg _
  have h1 : leastDiscount n < 1 := by
    rw [leastDiscount, div_pow, div_lt_one (by positivity)]
    nlinarith
  constructor
  · rintro ⟨σ, hσ, hplay⟩
    by_contra hlt
    have hlt := not_le.mp hlt
    interval_cases n
    · have := two_firms_bound hb hk h0 h1 hσ hplay
      norm_num [leastDiscount] at this
    · have := three_firms_bound hb hk h0 h1 hσ hplay
      norm_num [leastDiscount] at this
    · have := four_firms_bound hb hk h0 h1 hσ hplay
      norm_num [leastDiscount] at this
  · exact fun h5 => (collusion_sustainable_iff_of_five_le hb hk h5 h0 h1).2 le_rfl

end Leancollusion

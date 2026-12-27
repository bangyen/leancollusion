/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.UnequalCosts
import Mathlib.Tactic

/-!
# Theorem 1: the Cournot-Nash equilibrium is unique

MathEconLib proves that the symmetric profile, where every firm produces
`(a - k) / (b * (n + 1))`, is a Nash equilibrium. This file proves that there is no other pure
equilibrium, symmetric or not.

This is the case of equal costs in `Leancollusion.UnequalCosts`. There the first-order conditions
fix each firm's quantity once total output is known, and only one total output is consistent.

## Theorems

* `game_isNash_iff`: a profile is a Nash equilibrium iff it is the symmetric one.

## References

* Jean Tirole (1988), *The Theory of Industrial Organization*, Ch. 5.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {n : ℕ} {a b k : ℝ}

/-- **Theorem 1:** the symmetric profile is the only pure Nash equilibrium of the linear Cournot
game. (Tirole 1988, Ch. 5.) -/
theorem game_isNash_iff (hb : 0 < b) (hk : k ≤ a) (q : Fin n → {q : ℝ // 0 ≤ q}) :
    (game n a b k).IsNash q ↔ q = symmetricProfile n a b k hb hk := by
  refine ⟨fun hq => ?_, fun h => h ▸ symmetricProfile_isNash n a b k hb hk⟩
  rw [← unequalGame_const] at hq
  exact unequal_isNash_unique hb hq (symmetricProfile_isNash n a b k hb hk)

end Leancollusion

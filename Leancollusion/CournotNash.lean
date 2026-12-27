/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.Basic
import Mathlib.Tactic

/-!
# Theorem 1: the Cournot-Nash equilibrium is unique

MathEconLib proves that the symmetric profile, where every firm produces
`(a - k) / (b * (n + 1))`, is a Nash equilibrium. This file proves that there is no other pure
equilibrium, symmetric or not.

The first-order conditions tie each firm's quantity to the price-cost margin, which is the same for
every firm. So all firms produce the same amount, and adding up gives the margin.

## Theorems

* `slope_of_no_gain`: first-order conditions for a concave quadratic on a half-line.
* `isNash_firstOrder`: the first-order conditions at any equilibrium.
* `cournotNash_iff`: a profile is a Nash equilibrium iff it is the symmetric one.

## References

* Jean Tirole (1988), *The Theory of Industrial Organization*, Ch. 5.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {n : ℕ} {a b k : ℝ}

/-- First-order conditions for a concave quadratic on a half-line: if no step `t ≥ -q` gains, the
slope `d` at `q` is nonpositive, and it is zero unless `q` is at the boundary. -/
theorem slope_of_no_gain {b d q : ℝ} (hb : 0 < b) (hq : 0 ≤ q)
    (h : ∀ t, -q ≤ t → t * d ≤ b * t ^ 2) : d ≤ 0 ∧ (q = 0 ∨ d = 0) := by
  have hhalf : d = 2 * b * (d / (2 * b)) := by field_simp
  have hle : d ≤ 0 := by
    by_contra hd
    have ht : 0 < d / (2 * b) := div_pos (not_le.mp hd) (by linarith)
    have := h _ (by linarith)
    nlinarith [mul_pos hb (mul_pos ht ht)]
  refine ⟨hle, hq.eq_or_lt.imp Eq.symm fun hq => ?_⟩
  by_contra hd
  have hd : d < 0 := lt_of_le_of_ne hle hd
  have ht : max (-q) (d / (2 * b)) < 0 :=
    max_lt (by linarith) (div_neg_of_neg_of_pos hd (by linarith))
  have hdt : d ≤ 2 * b * max (-q) (d / (2 * b)) :=
    hhalf.le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
  have := h _ (le_max_left (-q) (d / (2 * b)))
  nlinarith [mul_pos hb (mul_pos_of_neg_of_neg ht ht), mul_le_mul_of_nonpos_left hdt ht.le]

/-- At any Nash equilibrium the margin `a - k - b * Q` is at most `b` times each firm's quantity,
with equality for every firm that produces. -/
theorem isNash_firstOrder (hb : 0 < b) {q : Fin n → {q : ℝ // 0 ≤ q}}
    (hq : (game n a b k).IsNash q) (i : Fin n) :
    a - k - b * ∑ j, (q j).val ≤ b * (q i).val ∧
      ((q i).val = 0 ∨ b * (q i).val = a - k - b * ∑ j, (q j).val) := by
  have h := slope_of_no_gain (d := a - k - b * ∑ j, (q j).val - b * (q i).val) hb (q i).property
    fun t ht => by
      have h := (StrategicGame.isNash_iff _ _).1 hq i ⟨(q i).val + t, by linarith⟩
      rw [game_payoff_update, profit_update] at h
      change _ ≤ (q i).val * (a - b * ∑ j, (q j).val - k) at h
      linarith
  exact ⟨by linarith [h.1], h.2.imp_right fun h => by linarith⟩

/-- **Theorem 1:** the symmetric profile is the only pure Nash equilibrium of the linear Cournot
game. (Tirole 1988, Ch. 5.) -/
theorem cournotNash_iff (hb : 0 < b) (hk : k ≤ a) (q : Fin n → {q : ℝ // 0 ≤ q}) :
    (game n a b k).IsNash q ↔ q = symmetricProfile n a b k hb hk := by
  refine ⟨fun hq => ?_, fun h => h ▸ symmetricProfile_isNash n a b k hb hk⟩
  have hfoc := isNash_firstOrder hb hq
  set m := a - k - b * ∑ j, (q j).val with hm
  -- The margin cannot be negative: nobody would produce, and it would equal `a - k`.
  have hm0 : 0 ≤ m := by
    by_contra hneg
    have hzero : ∀ j, (q j).val = 0 := fun j => (hfoc j).2.resolve_right fun h => by
      linarith [mul_nonneg hb.le (q j).property]
    simp only [hzero, Finset.sum_const_zero] at hm
    linarith
  have hall : ∀ j, b * (q j).val = m := fun j => (hfoc j).2.elim
    (fun h => le_antisymm (by rw [h, mul_zero]; exact hm0) (hfoc j).1) id
  have hsum : b * ∑ j, (q j).val = n * m := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => hall j, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  funext i
  apply Subtype.ext
  change (q i).val = (a - k) / (b * ((n : ℝ) + 1))
  rw [eq_div_iff (by positivity)]
  linear_combination ((n : ℝ) + 1) * hall i - hsum - hm

end Leancollusion

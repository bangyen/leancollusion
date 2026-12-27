/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.SubgamePerfect
import Mathlib.Tactic

/-!
# Theorem 5: how much collusion impatient firms can sustain

Theorem 4 says when firms can share the monopoly output. Here they may agree on any common quantity
`q` below the Nash quantity, again under grim trigger. The agreement is subgame perfect exactly when
`q` is at least `leastQuantity`, which has a closed form and is below the Nash quantity whenever
`0 < δ`. So some collusion is always sustainable, however impatient the firms are.

In terms of the markup screen, the agreement is sustainable exactly when the screen reads at most
`8 * n * δ / ((n + 1) ^ 2 - δ * (n - 1) ^ 2)`. This bound reaches 1, the monopoly reading, exactly
at the critical discount factor of Theorem 4.

The punishment is always Nash reversion. A harsher one may sustain more:
`Leancollusion.ScreenCap` has the bound for any punishment.

## Definitions

* `uniformProfile`: every firm produces the same quantity.
* `bestReply`: a firm's best quantity when each rival produces `q`.
* `leastQuantity`: the lowest quantity that grim trigger sustains.
* `maxScreen`: the highest screen reading that grim trigger sustains.

## Theorems

* `uniform_payoff`: each firm's profit at a common quantity.
* `uniform_deviation_gap`: how far a deviation falls short of the best one.
* `uniform_isSubgamePerfect_iff_payoff`: subgame perfection as one inequality in profits.
* `screenDenominator_pos`: the denominator in both closed forms is positive.
* `uniform_isSubgamePerfect_iff`: subgame perfection as a lower bound on the quantity.
* `leastQuantity_lt`: the lowest sustainable quantity is below the Nash quantity.
* `exists_profitable_collusion`: for any `0 < δ`, firms can beat the Nash profit.
* `uniform_isSubgamePerfect_iff_screen`: subgame perfection as an upper bound on the screen.
* `one_le_maxScreen_iff`: the bound reaches the monopoly reading at the critical discount factor.

## References

* James W. Friedman (1971), *A Non-cooperative Equilibrium for Supergames*, Review of Economic
  Studies 38(1), 1-12.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- Every firm produces `q`. -/
def uniformProfile (n : ℕ) (q : {q : ℝ // 0 ≤ q}) : Fin n → {q : ℝ // 0 ≤ q} := fun _ => q

/-- A firm's best quantity when each of its rivals produces `q`. -/
noncomputable def bestReply (n : ℕ) (a b k q : ℝ) : ℝ := (a - k - ((n : ℝ) - 1) * b * q) / (2 * b)

/-- The lowest common quantity that grim trigger sustains. -/
noncomputable def leastQuantity (n : ℕ) (a b k δ : ℝ) : ℝ :=
  (a - k) * (((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) * ((n : ℝ) + 3)) /
    (b * ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) ^ 2))

/-- The highest markup-screen reading that grim trigger sustains. -/
noncomputable def maxScreen (n : ℕ) (δ : ℝ) : ℝ :=
  8 * n * δ / (((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) ^ 2)

/-- Each firm's profit when every firm produces `q`. -/
theorem uniform_payoff (q : {q : ℝ // 0 ≤ q}) (i : Fin n) :
    (game n a b k).payoff i (uniformProfile n q) = q.val * (a - b * (n * q.val) - k) := by
  change q.val * (a - b * ∑ _j : Fin n, q.val - k) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- How far a deviation to `x` falls short of the best one, which earns `b * bestReply ^ 2`. -/
theorem uniform_deviation_gap (hb : 0 < b) (q x : {q : ℝ // 0 ≤ q}) (i : Fin n) :
    b * bestReply n a b k q.val ^ 2 -
        (game n a b k).payoff i (Function.update (uniformProfile n q) i x) =
      b * (x.val - bestReply n a b k q.val) ^ 2 := by
  have hR : 2 * b * bestReply n a b k q.val = a - k - ((n : ℝ) - 1) * b * q.val := by
    unfold bestReply
    field_simp
  rw [game_payoff_update, profit_update]
  simp only [uniformProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination x.val * hR

/-- For a common quantity below Nash, grim trigger is subgame perfect iff the best deviation does
not pay. -/
theorem uniform_isSubgamePerfect_iff_payoff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q : {q : ℝ // 0 ≤ q}) (hq : q.val < symmetricQuantity n a b k) :
    IsSubgamePerfect (game n a b k) δ
        (grimTrigger (uniformProfile n q) (symmetricProfile n a b k hb hk.le)) ↔
      (1 - δ) * (b * bestReply n a b k q.val ^ 2) + δ * nashProfit n a b k ≤
        q.val * (a - b * (n * q.val) - k) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmargin : q.val * (b * ((n : ℝ) + 1)) < a - k :=
    (lt_div_iff₀ (mul_pos hb (by linarith))).mp hq
  have hbest : q.val < bestReply n a b k q.val := by
    rw [bestReply, lt_div_iff₀ (by linarith)]
    linarith
  constructor
  · intro h
    let i : Fin n := ⟨0, by omega⟩
    let x : {q : ℝ // 0 ≤ q} := ⟨bestReply n a b k q.val, q.property.trans hbest.le⟩
    have hgap := uniform_deviation_gap (a := a) (k := k) hb q x i
    rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hgap
    have hne : Function.update (uniformProfile n q) i x ≠ uniformProfile n q := by
      intro heq
      have hx := congrFun heq i
      rw [Function.update_self] at hx
      exact hbest.ne' (congrArg Subtype.val hx)
    have hcon := constraint_of_isSubgamePerfect _ hδ0 hδ1 h i x hne
    rwa [← hgap, nashProfit_eq, uniform_payoff] at hcon
  · intro h
    refine grimTrigger_isSubgamePerfect _ hδ0 hδ1 (symmetricProfile_isNash n a b k hb hk.le)
      fun i x => ?_
    rw [nashProfit_eq, uniform_payoff]
    have hgap := uniform_deviation_gap (a := a) (k := k) hb q x i
    have hle := sub_nonneg.mp (hgap ▸ mul_nonneg hb.le (sq_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hδ1.le)]

/-- The denominator shared by `leastQuantity` and `maxScreen` is positive. -/
theorem screenDenominator_pos (hn : 2 ≤ n) (hδ1 : δ < 1) :
    0 < ((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hδ1.le) (sq_nonneg ((n : ℝ) - 1))]

/-- **Theorem 5:** a common quantity below Nash is sustained by grim trigger iff it is at least
`leastQuantity`. -/
theorem uniform_isSubgamePerfect_iff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q : {q : ℝ // 0 ≤ q}) (hq : q.val < symmetricQuantity n a b k) :
    IsSubgamePerfect (game n a b k) δ
        (grimTrigger (uniformProfile n q) (symmetricProfile n a b k hb hk.le)) ↔
      leastQuantity n a b k δ ≤ q.val := by
  have hD := screenDenominator_pos hn hδ1
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmargin : 0 < a - k - q.val * (b * ((n : ℝ) + 1)) :=
    sub_pos.mpr ((lt_div_iff₀ (mul_pos hb hn1)).mp hq)
  rw [uniform_isSubgamePerfect_iff_payoff hb hk hn hδ0 hδ1 q hq, leastQuantity,
    div_le_iff₀ (mul_pos (mul_pos hb hn1) hD), ← sub_nonneg]
  -- The slack in the profit inequality is a positive multiple of the slack in the quantity.
  have hfactor : q.val * (a - b * (n * q.val) - k) -
        ((1 - δ) * (b * bestReply n a b k q.val ^ 2) + δ * nashProfit n a b k) =
      (a - k - q.val * (b * ((n : ℝ) + 1))) / (4 * b * ((n : ℝ) + 1) ^ 2) *
        (q.val * (b * ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) ^ 2)) -
          (a - k) * (((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) * ((n : ℝ) + 3))) := by
    unfold bestReply nashProfit
    field_simp
    ring
  rw [hfactor, mul_nonneg_iff_of_pos_left (div_pos hmargin (by positivity)), sub_nonneg]

/-- Any patience at all sustains a quantity below Nash. -/
theorem leastQuantity_lt (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    leastQuantity n a b k δ < symmetricQuantity n a b k := by
  have hD := screenDenominator_pos hn hδ1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← sub_pos]
  have hgap : symmetricQuantity n a b k - leastQuantity n a b k δ =
      4 * δ * (a - k) * ((n : ℝ) - 1) /
        (b * ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) ^ 2)) := by
    have hD' := hD.ne'
    unfold symmetricQuantity leastQuantity
    field_simp
    ring
  rw [hgap]
  exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    (mul_pos (mul_pos hb hn1) hD)

/-- However impatient the firms are, as long as `0 < δ`, some agreement under grim trigger is
subgame perfect and gives every firm more than the Nash profit. -/
theorem exists_profitable_collusion (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ q : {q : ℝ // 0 ≤ q},
      IsSubgamePerfect (game n a b k) δ
          (grimTrigger (uniformProfile n q) (symmetricProfile n a b k hb hk.le)) ∧
        ∀ i, nashProfit n a b k < (game n a b k).payoff i (uniformProfile n q) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hm : 0 < a - k := sub_pos.mpr hk
  have hC : collusiveQuantity n a b k < symmetricQuantity n a b k := by
    have h := monopoly_gap hb hk hn
    rwa [nashTotalQuantity, ← div_lt_iff₀' hn0] at h
  set q := max (leastQuantity n a b k δ) (collusiveQuantity n a b k)
  have hq0 : 0 ≤ q := (collusiveQuantity_nonneg n hb hk.le).trans (le_max_right _ _)
  have hqN : q < symmetricQuantity n a b k := max_lt (leastQuantity_lt hb hk hn hδ0 hδ1) hC
  refine ⟨⟨q, hq0⟩, (uniform_isSubgamePerfect_iff hb hk hn hδ0.le hδ1 _ hqN).2 (le_max_left _ _),
    fun i => ?_⟩
  rw [uniform_payoff, ← sub_pos]
  have hfactor : q * (a - b * (n * q) - k) - nashProfit n a b k =
      (symmetricQuantity n a b k - q) * (n * b * q - (a - k) / ((n : ℝ) + 1)) := by
    unfold nashProfit symmetricQuantity
    field_simp
    ring
  rw [hfactor]
  refine mul_pos (sub_pos.mpr hqN) (sub_pos.mpr ?_)
  have hhalf : n * b * collusiveQuantity n a b k = (a - k) / 2 := by
    unfold collusiveQuantity monopolyQuantity
    field_simp
  calc (a - k) / ((n : ℝ) + 1) < (a - k) / 2 := div_lt_div_of_pos_left hm two_pos (by linarith)
    _ = n * b * collusiveQuantity n a b k := hhalf.symm
    _ ≤ n * b * q := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- **Theorem 5, for the screen:** a common quantity below Nash is sustained by grim trigger iff the
markup screen, at the price it gives, reads at most `maxScreen`. -/
theorem uniform_isSubgamePerfect_iff_screen (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q : {q : ℝ // 0 ≤ q}) (hq : q.val < symmetricQuantity n a b k) :
    IsSubgamePerfect (game n a b k) δ
        (grimTrigger (uniformProfile n q) (symmetricProfile n a b k hb hk.le)) ↔
      markupScreen (a - b * (n * q.val)) (a - b * nashTotalQuantity n a b k)
        (a - b * monopolyQuantity a b k) ≤ maxScreen n δ := by
  have hD := screenDenominator_pos hn hδ1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm : 0 < a - k := sub_pos.mpr hk
  rw [uniform_isSubgamePerfect_iff hb hk hn hδ0 hδ1 q hq, ← sub_nonneg,
    ← sub_nonneg (b := markupScreen _ _ _)]
  have hfactor : maxScreen n δ - markupScreen (a - b * (n * q.val))
        (a - b * nashTotalQuantity n a b k) (a - b * monopolyQuantity a b k) =
      2 * n * b * ((n : ℝ) + 1) / ((a - k) * ((n : ℝ) - 1)) *
        (q.val - leastQuantity n a b k δ) := by
    have hD' := hD.ne'
    have hm' := hm.ne'
    have hn1' := hn1.ne'
    rw [markupScreen, price_gap_eq n hb]
    unfold maxScreen leastQuantity nashTotalQuantity symmetricQuantity
    field_simp
    ring
  rw [hfactor, mul_nonneg_iff_of_pos_left (div_pos (by positivity) (mul_pos hm hn1))]

/-- The bound on the screen reaches the monopoly reading exactly at the critical discount factor, as
Theorem 4 says it should. -/
theorem one_le_maxScreen_iff (hn : 2 ≤ n) (hδ1 : δ < 1) :
    1 ≤ maxScreen n δ ↔ criticalDiscount n ≤ δ := by
  rw [maxScreen, one_le_div (screenDenominator_pos hn hδ1), criticalDiscount,
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end Leancollusion

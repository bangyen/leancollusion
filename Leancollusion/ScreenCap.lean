/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.OptimalPunishment
public import Mathlib.Analysis.Real.Sqrt
import Leancollusion.OneShot
import Mathlib.Tactic

/-!
# Theorem 11: a cap on the markup screen

Theorem 5 caps the markup screen when firms use grim trigger. This cap holds for any pure
strategies. If every firm produces the same quantity in every period of a Nash equilibrium of the
repeated game, then the screen reads at most

  `4 * n * √δ / ((n - 1) * ((n + 1) - (n - 1) * √δ))`.

The reason is the one behind Theorem 6: a firm that cheats once and then shuts down earns its best
one-period profit, and no punishment can take that away. The cap reaches 1, the monopoly reading,
exactly at the limit of Theorem 6.

`Leancollusion.ScreenCapAttained` shows when firms can attain the cap, and
`Leancollusion.EveryPeriod` extends it to quantities that differ between firms and over time. A
reading below the cap does not mean that there is no collusion.

From Abreu (1986) this takes only the setting, where any punishment is allowed. The cap is worked
out here for the linear Cournot game.

## Definitions

* `leastQuantityAny`: a lower bound on the common quantities that pure strategies can sustain.
* `screenCap`: the matching upper bound on the screen reading.

## Theorems

* `capDenominator_pos`: the denominator in both closed forms is positive.
* `security_bound`: cheating once and then shutting down must not pay.
* `security_slack`: that condition as a product of two factors.
* `leastQuantityAny_le_nash`: the least quantity is at most the Nash quantity.
* `leastQuantityAny_le_iff`: that condition as a lower bound on the quantity.
* `bestReply_pos`: below the Nash quantity, a firm's best reply is positive.
* `leastQuantityAny_le`: no strategies sustain a lower common quantity.
* `screenCap_sub`: the gap between the cap and the screen.
* `screen_le_screenCap`: no strategies sustain a higher screen reading.
* `one_le_screenCap_iff`: the cap reaches the monopoly reading at the limit of Theorem 6.

## References

* Dilip Abreu (1986), *Extremal Equilibria of Oligopolistic Supergames*, Journal of Economic Theory
  39(1), 191–225. [DOI: 10.1016/0022-0531(86)90025-6](https://doi.org/10.1016/0022-0531(86)90025-6).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- A lower bound on the common quantities that pure strategies can sustain. It is exact for Nash
equilibria of the repeated game, by `leastQuantityAny_isRepeatedNash_iff`. -/
noncomputable def leastQuantityAny (n : ℕ) (a b k δ : ℝ) : ℝ :=
  (a - k) * (1 - √δ) / (b * (((n : ℝ) + 1) - ((n : ℝ) - 1) * √δ))

/-- An upper bound on the markup-screen reading that a common quantity can give. -/
noncomputable def screenCap (n : ℕ) (δ : ℝ) : ℝ :=
  4 * n * √δ / (((n : ℝ) - 1) * (((n : ℝ) + 1) - ((n : ℝ) - 1) * √δ))

/-- The denominator shared by `leastQuantityAny` and `screenCap` is positive. -/
theorem capDenominator_pos (hn : 2 ≤ n) (hδ1 : δ < 1) :
    0 < ((n : ℝ) + 1) - ((n : ℝ) - 1) * √δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : √δ ≤ 1 := Real.sqrt_le_one.mpr hδ1.le
  linarith [mul_le_mul_of_nonneg_left hr (by linarith : (0 : ℝ) ≤ n - 1)]

/-- In any Nash equilibrium of the repeated game where every firm always produces `q`, one period of
the best deviation followed by shutting down does not pay. -/
theorem security_bound (hb : 0 < b) (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsRepeatedNash (game n a b k) δ σ) (q : {q : ℝ // 0 ≤ q})
    (hplay : ∀ t, play σ [] t = uniformProfile n q) (hq : 0 ≤ bestReply n a b k q.val) :
    (1 - δ) * (b * bestReply n a b k q.val ^ 2) ≤ q.val * (a - b * (n * q.val) - k) := by
  let i : Fin n := ⟨0, hn⟩
  have hle := secure_le_value hδ0 hδ1 hσ (fun q hq => (shutdown_payoff q i hq).ge)
    ⟨bestReply n a b k q.val, hq⟩
  have hstart : (fun j => σ j []) = uniformProfile n q := hplay 0
  rw [hstart, uniform_bestReply hb, value_of_constant hδ0 hδ1 hplay, uniform_payoff, mul_zero,
    add_zero] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- The slack in `security_bound` is zero at `leastQuantityAny` and at one higher quantity. -/
theorem security_slack (hb : 0 < b) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q : ℝ) :
    q * (a - b * (n * q) - k) - (1 - δ) * (b * bestReply n a b k q ^ 2) =
      b * ((1 - δ) * ((n : ℝ) - 1) ^ 2 + 4 * n) / 4 * ((q - leastQuantityAny n a b k δ) *
        ((a - k) * (1 + √δ) / (b * (((n : ℝ) + 1) + ((n : ℝ) - 1) * √δ)) - q)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hw := (capDenominator_pos hn hδ1).ne'
  have hr0 : 0 ≤ √δ := Real.sqrt_nonneg δ
  have hw' : ((n : ℝ) + 1) + ((n : ℝ) - 1) * √δ ≠ 0 :=
    (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by linarith) hr0)).ne'
  have hδ : δ = √δ ^ 2 := (Real.sq_sqrt hδ0).symm
  unfold bestReply leastQuantityAny
  set r := √δ
  rw [hδ]
  obtain ⟨w, hwr⟩ : ∃ w, w = ((n : ℝ) + 1) - ((n : ℝ) - 1) * r := ⟨_, rfl⟩
  obtain ⟨w', hwr'⟩ : ∃ w', w' = ((n : ℝ) + 1) + ((n : ℝ) - 1) * r := ⟨_, rfl⟩
  rw [← hwr] at hw ⊢
  rw [← hwr'] at hw' ⊢
  field_simp
  rw [hwr, hwr']
  ring

/-- The least quantity is at most the Nash quantity. -/
theorem leastQuantityAny_le_nash (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ1 : δ < 1) :
    leastQuantityAny n a b k δ ≤ symmetricQuantity n a b k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [leastQuantityAny, symmetricQuantity, div_le_div_iff₀
    (mul_pos hb (capDenominator_pos hn hδ1)) (mul_pos hb (by linarith))]
  linarith [mul_nonneg (mul_nonneg (sub_pos.mpr hk).le hb.le) (Real.sqrt_nonneg δ)]

/-- Below the Nash quantity, `security_bound` holds exactly from `leastQuantityAny` up. -/
theorem leastQuantityAny_le_iff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) {q : ℝ} (hq : q < symmetricQuantity n a b k) :
    (1 - δ) * (b * bestReply n a b k q ^ 2) ≤ q * (a - b * (n * q) - k) ↔
      leastQuantityAny n a b k δ ≤ q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr0 : 0 ≤ √δ := Real.sqrt_nonneg δ
  have hm : 0 < a - k := sub_pos.mpr hk
  have hcoef : 0 < b * ((1 - δ) * ((n : ℝ) - 1) ^ 2 + 4 * n) / 4 := by
    have := mul_nonneg (sub_nonneg.mpr hδ1.le) (sq_nonneg ((n : ℝ) - 1))
    exact div_pos (mul_pos hb (by linarith)) (by norm_num)
  have hupper : 0 < (a - k) * (1 + √δ) / (b * (((n : ℝ) + 1) + ((n : ℝ) - 1) * √δ)) - q := by
    refine sub_pos.mpr (hq.trans_le ?_)
    rw [symmetricQuantity, div_le_div_iff₀ (mul_pos hb (by linarith))
      (mul_pos hb (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by linarith) hr0)))]
    linarith [mul_nonneg (mul_nonneg hm.le hb.le) hr0]
  rw [← sub_nonneg, security_slack hb hn hδ0 hδ1, mul_nonneg_iff_of_pos_left hcoef,
    mul_nonneg_iff_of_pos_right hupper, sub_nonneg]

/-- Below the Nash quantity, a firm's best reply is to produce something. -/
theorem bestReply_pos (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) {q : ℝ}
    (hq : q < symmetricQuantity n a b k) : 0 < bestReply n a b k q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < a - k := sub_pos.mpr hk
  have hmargin : q * (b * ((n : ℝ) + 1)) < a - k :=
    (lt_div_iff₀ (mul_pos hb (by linarith))).mp hq
  refine div_pos ?_ (by linarith)
  rcases le_total 0 q with h | h
  · linarith [mul_nonneg hb.le h]
  · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - 1) (mul_nonneg hb.le (neg_nonneg.mpr h))]

/-- No strategies sustain a common quantity below `leastQuantityAny`. -/
theorem leastQuantityAny_le (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsRepeatedNash (game n a b k) δ σ) (q : {q : ℝ // 0 ≤ q})
    (hplay : ∀ t, play σ [] t = uniformProfile n q) :
    leastQuantityAny n a b k δ ≤ q.val := by
  rcases lt_or_ge q.val (symmetricQuantity n a b k) with hq | hq
  · exact (leastQuantityAny_le_iff hb hk hn hδ0 hδ1 hq).1
      (security_bound hb (by omega) hδ0 hδ1 hσ q hplay (bestReply_pos hb hk hn hq).le)
  · exact (leastQuantityAny_le_nash hb hk hn hδ1).trans hq

/-- The gap between the cap and the screen is a positive multiple of the gap in quantities. -/
theorem screenCap_sub (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ1 : δ < 1) (q : ℝ) :
    screenCap n δ - markupScreen (a - b * (n * q)) (a - b * nashTotalQuantity n a b k)
        (a - b * monopolyQuantity a b k) =
      2 * n * b * ((n : ℝ) + 1) / ((a - k) * ((n : ℝ) - 1)) *
        (q - leastQuantityAny n a b k δ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hw := (capDenominator_pos hn hδ1).ne'
  have hm' : a - k ≠ 0 := (sub_pos.mpr hk).ne'
  have hn1' : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [markupScreen, price_gap_eq n hb]
  unfold screenCap leastQuantityAny nashTotalQuantity symmetricQuantity
  obtain ⟨w, hwr⟩ : ∃ w, w = ((n : ℝ) + 1) - ((n : ℝ) - 1) * √δ := ⟨_, rfl⟩
  rw [← hwr] at hw ⊢
  field_simp
  rw [hwr]
  ring

/-- **Theorem 11:** if every firm always produces the same quantity in a Nash equilibrium of the
repeated game, the markup screen reads at most `screenCap`. -/
theorem screen_le_screenCap (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsRepeatedNash (game n a b k) δ σ) (q : {q : ℝ // 0 ≤ q})
    (hplay : ∀ t, play σ [] t = uniformProfile n q) :
    markupScreen (a - b * (n * q.val)) (a - b * nashTotalQuantity n a b k)
      (a - b * monopolyQuantity a b k) ≤ screenCap n δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← sub_nonneg, screenCap_sub hb hk hn hδ1]
  exact mul_nonneg (div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith)))
    (sub_nonneg.mpr (leastQuantityAny_le hb hk hn hδ0 hδ1 hσ q hplay))

/-- The cap reaches the monopoly reading exactly at the limit of Theorem 6. -/
theorem one_le_screenCap_iff (hn : 2 ≤ n) (hδ1 : δ < 1) :
    1 ≤ screenCap n δ ↔ leastDiscount n ≤ δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hpos : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := div_pos (by linarith) hn1
  rw [leastDiscount, ← Real.le_sqrt' hpos, div_le_iff₀ hn1, screenCap,
    one_le_div (mul_pos (by linarith) (capDenominator_pos hn hδ1))]
  constructor <;> intro h
  · refine le_of_mul_le_mul_right ?_ hn1
    linarith
  · linarith [mul_le_mul_of_nonneg_right h hn1.le]

end Leancollusion

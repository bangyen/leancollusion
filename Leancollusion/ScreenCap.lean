/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.SymmetricPunishment
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Theorem 11: the highest the markup screen can read

Theorem 5 caps the markup screen when firms use grim trigger. This cap holds for any pure
strategies. If every firm produces the same quantity in every period of a subgame-perfect
equilibrium, then the screen reads at most

  `4 * n * √δ / ((n - 1) * ((n + 1) - (n - 1) * √δ))`.

The reason is the one behind Theorem 6: a firm that cheats once and then shuts down earns its best
one-period profit, and no punishment can take that away. The cap reaches 1, the monopoly reading,
exactly at the limit of Theorem 6.

`Leancollusion.ScreenCapAttained` shows when firms can attain the cap. The cap is about common,
constant quantities. It is not about prices that vary over time, and it does not say that a reading
below it means no collusion.

## Definitions

* `leastQuantityAny`: the lowest common quantity that any strategies can sustain.
* `screenCap`: the highest screen reading that any strategies can sustain.

## Theorems

* `capDenominator_pos`: the denominator in both closed forms is positive.
* `security_bound`: cheating once and then shutting down must not pay.
* `security_slack`: that condition as a product of two factors.
* `leastQuantityAny_le`: no strategies sustain a lower common quantity.
* `screen_le_screenCap`: no strategies sustain a higher screen reading.
* `one_le_screenCap_iff`: the cap reaches the monopoly reading at the limit of Theorem 6.

## References

* Dilip Abreu (1986), *Extremal Equilibria of Oligopolistic Supergames*, Journal of Economic Theory
  39(1), 191-225.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- The lowest common quantity that any strategies can sustain. -/
noncomputable def leastQuantityAny (n : ℕ) (a b k δ : ℝ) : ℝ :=
  (a - k) * (1 - √δ) / (b * (((n : ℝ) + 1) - ((n : ℝ) - 1) * √δ))

/-- The highest markup-screen reading that any strategies can sustain. -/
noncomputable def screenCap (n : ℕ) (δ : ℝ) : ℝ :=
  4 * n * √δ / (((n : ℝ) - 1) * (((n : ℝ) + 1) - ((n : ℝ) - 1) * √δ))

/-- The denominator shared by `leastQuantityAny` and `screenCap` is positive. -/
theorem capDenominator_pos (hn : 2 ≤ n) (hδ1 : δ < 1) :
    0 < ((n : ℝ) + 1) - ((n : ℝ) - 1) * √δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : √δ ≤ 1 := Real.sqrt_le_one.mpr hδ1.le
  linarith [mul_le_mul_of_nonneg_left hr (by linarith : (0 : ℝ) ≤ n - 1)]

/-- In any subgame-perfect equilibrium where every firm always produces `q`, one period of the best
deviation followed by shutting down does not pay. -/
theorem security_bound (hb : 0 < b) (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ) (q : {q : ℝ // 0 ≤ q})
    (hplay : ∀ t, play σ [] t = uniformProfile n q) (hq : 0 ≤ bestReply n a b k q.val) :
    (1 - δ) * (b * bestReply n a b k q.val ^ 2) ≤ q.val * (a - b * (n * q.val) - k) := by
  let i : Fin n := ⟨0, hn⟩
  have hgap := uniform_deviation_gap (a := a) (k := k) hb q ⟨_, hq⟩ i
  rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hgap
  have hpath : value (game n a b k) δ σ [] i = (q.val * (a - b * (n * q.val) - k) : ℝ) := by
    have hval := averagePayoff_eq (u := fun t => (game n a b k).payoff i (play σ [] t)) hδ0.le hδ1
      (congrArg _ (hplay 0)) fun t => congrArg _ (hplay (t + 1))
    rw [value, hval, uniform_payoff]
    congr 1
    ring
  have hle := oneShot_le_value _ hδ0 hσ (fun h => value_nonneg hδ0.le hδ1 hσ h i) []
    ⟨bestReply n a b k q.val, hq⟩
  have hstart : (fun j => σ j []) = uniformProfile n q := hplay 0
  rw [hstart, ← hgap, hpath, mul_zero, add_zero] at hle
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

/-- No strategies sustain a common quantity below `leastQuantityAny`. -/
theorem leastQuantityAny_le (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ) (q : {q : ℝ // 0 ≤ q})
    (hplay : ∀ t, play σ [] t = uniformProfile n q) (hq : q.val < symmetricQuantity n a b k) :
    leastQuantityAny n a b k δ ≤ q.val := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr0 : 0 ≤ √δ := Real.sqrt_nonneg δ
  have hm : 0 < a - k := sub_pos.mpr hk
  have hmargin : q.val * (b * ((n : ℝ) + 1)) < a - k :=
    (lt_div_iff₀ (mul_pos hb (by linarith))).mp hq
  have hbest : 0 ≤ bestReply n a b k q.val :=
    div_nonneg (by linarith [mul_nonneg hb.le q.property]) (by linarith)
  have hslack := sub_nonneg.mpr (security_bound hb (by omega) hδ0 hδ1 hσ q hplay hbest)
  rw [security_slack hb hn hδ0.le hδ1] at hslack
  have hcoef : 0 < b * ((1 - δ) * ((n : ℝ) - 1) ^ 2 + 4 * n) / 4 := by
    have := mul_nonneg (sub_nonneg.mpr hδ1.le) (sq_nonneg ((n : ℝ) - 1))
    exact div_pos (mul_pos hb (by linarith)) (by norm_num)
  have hupper : 0 < (a - k) * (1 + √δ) / (b * (((n : ℝ) + 1) + ((n : ℝ) - 1) * √δ)) - q.val := by
    refine sub_pos.mpr (hq.trans_le ?_)
    rw [symmetricQuantity, div_le_div_iff₀ (mul_pos hb (by linarith))
      (mul_pos hb (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by linarith) hr0)))]
    linarith [mul_nonneg (mul_nonneg hm.le hb.le) hr0]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right hslack hcoef) hupper)

/-- **Theorem 11:** if every firm always produces the same quantity in a subgame-perfect equilibrium
of any kind, the markup screen reads at most `screenCap`. -/
theorem screen_le_screenCap (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ) (q : {q : ℝ // 0 ≤ q})
    (hplay : ∀ t, play σ [] t = uniformProfile n q) (hq : q.val < symmetricQuantity n a b k) :
    markupScreen (a - b * (n * q.val)) (a - b * nashTotalQuantity n a b k)
      (a - b * monopolyQuantity a b k) ≤ screenCap n δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm : 0 < a - k := sub_pos.mpr hk
  have hfactor : screenCap n δ - markupScreen (a - b * (n * q.val))
        (a - b * nashTotalQuantity n a b k) (a - b * monopolyQuantity a b k) =
      2 * n * b * ((n : ℝ) + 1) / ((a - k) * ((n : ℝ) - 1)) *
        (q.val - leastQuantityAny n a b k δ) := by
    have hw := (capDenominator_pos hn hδ1).ne'
    have hm' := hm.ne'
    have hn1' := hn1.ne'
    rw [markupScreen, price_gap_eq n hb]
    unfold screenCap leastQuantityAny nashTotalQuantity symmetricQuantity
    obtain ⟨w, hwr⟩ : ∃ w, w = ((n : ℝ) + 1) - ((n : ℝ) - 1) * √δ := ⟨_, rfl⟩
    rw [← hwr] at hw ⊢
    field_simp
    rw [hwr]
    ring
  rw [← sub_nonneg, hfactor]
  exact mul_nonneg (div_nonneg (by positivity) (mul_nonneg hm.le hn1.le))
    (sub_nonneg.mpr (leastQuantityAny_le hb hk hn hδ0 hδ1 hσ q hplay hq))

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

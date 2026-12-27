/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.EveryPeriod
public import Leancollusion.FiveFirms
import Mathlib.Tactic

/-!
# Theorem 13: more firms make collusion harder

Every threshold on the discount factor rises with the number of firms, and the cap on the markup
screen falls towards zero. So in a market with many firms the screen cannot read much in any
equilibrium, unless the firms are very patient.

## Theorems

* `leastDiscount_lt_of_lt`: more firms raise the limit of Theorem 6.
* `criticalDiscount_lt_of_lt`: more firms raise the grim-trigger threshold.
* `screenCap_lt_of_lt`: more firms lower the cap on the screen.
* `screenCap_mono`: more patience raises the cap on the screen.
* `screenCap_le`: a simple bound on the cap that vanishes as firms are added.
* `leastDiscount_le_of_totalOutput_le`: no equilibrium reaches the monopoly output below the limit.
* `monopoly_output_iff`: when some equilibrium reaches it, with at least five firms.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n m : ℕ} {a b k δ δ' : ℝ}

/-- More firms raise the lowest discount factor at which the monopoly output can be shared. -/
theorem leastDiscount_lt_of_lt (hn : 1 ≤ n) (hnm : n < m) : leastDiscount n < leastDiscount m := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
  refine pow_lt_pow_left₀ ?_ (div_nonneg (by linarith) (by linarith)) two_ne_zero
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- More firms raise the discount factor that grim trigger needs. -/
theorem criticalDiscount_lt_of_lt (hn : 1 ≤ n) (hnm : n < m) :
    criticalDiscount n < criticalDiscount m := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
  rw [criticalDiscount, criticalDiscount, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hprod : 1 < (m : ℝ) * n := by nlinarith
  linarith [mul_pos (sub_pos.mpr hnm') (sub_pos.mpr hprod)]

/-- More firms lower the cap on the markup screen. -/
theorem screenCap_lt_of_lt (hn : 2 ≤ n) (hnm : n < m) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    screenCap m δ < screenCap n δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
  have hr0 : 0 < √δ := Real.sqrt_pos.mpr hδ0
  have hr1 : √δ ≤ 1 := Real.sqrt_le_one.mpr hδ1.le
  have hprod : 1 < (m : ℝ) * n := by nlinarith
  rw [screenCap, screenCap, div_lt_div_iff₀
    (mul_pos (by linarith) (capDenominator_pos (hn.trans hnm.le) hδ1))
    (mul_pos (by linarith) (capDenominator_pos hn hδ1))]
  have hkey : 0 < ((m : ℝ) - n) * ((m * n + 1) - √δ * (m * n - 1)) :=
    mul_pos (sub_pos.mpr hnm')
      (by linarith [mul_le_mul_of_nonneg_right hr1 (sub_pos.mpr hprod).le])
  linarith [mul_pos hr0 hkey]

/-- More patience raises the cap on the markup screen. -/
theorem screenCap_mono (hn : 2 ≤ n) (hδ : δ ≤ δ') (hδ1 : δ' < 1) :
    screenCap n δ ≤ screenCap n δ' := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : √δ ≤ √δ' := Real.sqrt_le_sqrt hδ
  rw [screenCap, screenCap, div_le_div_iff₀
    (mul_pos (by linarith) (capDenominator_pos hn (hδ.trans_lt hδ1)))
    (mul_pos (by linarith) (capDenominator_pos hn hδ1))]
  have hcoef : 0 ≤ 4 * (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith [mul_le_mul_of_nonneg_left hr hcoef]

/-- The cap is at most `8 / ((n - 1) * (1 - √δ))`, so it vanishes as firms are added. -/
theorem screenCap_le (hn : 2 ≤ n) (hδ1 : δ < 1) :
    screenCap n δ ≤ 8 / (((n : ℝ) - 1) * (1 - √δ)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hr0 : 0 ≤ √δ := Real.sqrt_nonneg δ
  have hr1 : √δ < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  rw [screenCap, div_le_div_iff₀ (mul_pos hn1 (capDenominator_pos hn hδ1))
    (mul_pos hn1 (sub_pos.mpr hr1))]
  have h1 : 4 * n * √δ * (1 - √δ) ≤ 8 * (((n : ℝ) + 1) - ((n : ℝ) - 1) * √δ) := by
    have h2 : √δ * (1 - √δ) ≤ 1 * (1 - √δ) :=
      mul_le_mul_of_nonneg_right hr1.le (sub_pos.mpr hr1).le
    linarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 4 * n),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * n - 8) (sub_pos.mpr hr1).le]
  linarith [mul_le_mul_of_nonneg_left h1 hn1.le]

/-- If total output is ever as low as the monopoly output, however it is split, then `δ` is at least
the limit of Theorem 6. -/
theorem leastDiscount_le_of_totalOutput_le (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    {h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}}
    (hh : totalOutput σ h ≤ monopolyQuantity a b k) : leastDiscount n ≤ δ := by
  by_contra hδ
  have hlt := screen_lt_one_every hb hk hn hδ0 hδ1 (not_le.mp hδ) hσ h
  have hgap := price_gap_pos hb hk hn
  rw [markupScreen, div_lt_one hgap] at hlt
  linarith [mul_le_mul_of_nonneg_left hh hb.le]

/-- With at least five firms, some subgame-perfect equilibrium in pure strategies brings total
output down to the monopoly output, at some point and split in some way, iff `δ` is at least the
limit. -/
theorem monopoly_output_iff (hb : 0 < b) (hk : k < a) (hn : 5 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧
        ∃ h, totalOutput σ h ≤ monopolyQuantity a b k) ↔ leastDiscount n ≤ δ := by
  refine ⟨fun ⟨σ, hσ, h, hh⟩ =>
    leastDiscount_le_of_totalOutput_le hb hk (by omega) hδ0 hδ1 hσ hh, fun hδ => ?_⟩
  obtain ⟨σ, hσ, hplay⟩ := (collusion_sustainable_iff_of_five_le hb hk hn hδ0.le hδ1).2 hδ
  refine ⟨σ, hσ, [], le_of_eq ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hq : ∀ j, (σ j []).val = collusiveQuantity n a b k := fun j =>
    congrArg Subtype.val (congrFun (hplay 0) j)
  simp only [totalOutput, hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [collusiveQuantity, mul_div_cancel₀ _ hn0]

end Leancollusion

/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PowerSharesScale
public import Leancollusion.QualityShares
import Mathlib.Tactic

/-!
# Theorem 43: quality differences raise the average price

The markup screen reads the average price, and its zero is the Nash price of firms with equal
quality. If competing firms differ in quality, their average price is at least that Nash price. So
the screen reads zero or more for them, although they do not collude.

The two prices come from the same equations. Added up over firms, they give a bound on the average
price in which the qualities no longer appear.

This is about any equilibrium at which somebody buys. That one exists is only shown for equal
qualities.

## Theorems

* `average_mem`: the average price is between cost and `a`.
* `priceGap_average_nonpos`: the average price is on the high side of the root of `priceGap`.
* `nash_le_average`: the average price is at least the Nash price for equal qualities.
* `best_le_average_of_intensity_le_one`: with a power of at most one, it is at least the best
  common price.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {n : ℕ} {w : Fin n → ℝ} {a k γ : ℝ} {p : Fin n → {p : ℝ // 0 < p}}

/-- The average price is between cost and `a`. -/
theorem average_mem (hn : 0 < n) (hk : 0 < k) (hw : ∀ i, 0 < w i) (hdem : ∑ j, (p j).val < n * a)
    (hp : (qualityGame n w γ a k).IsNash p) :
    k < (∑ j, (p j).val) / n ∧ (∑ j, (p j).val) / n < a := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [lt_div_iff₀ hn0, div_lt_iff₀ hn0]
  refine ⟨?_, by linarith⟩
  have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin n))
    fun i _ => cost_lt_of_isNash hn hk hw hdem hp i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- The average price is at or above the root of `priceGap`. -/
theorem priceGap_average_nonpos (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hw : ∀ i, 0 < w i)
    (hdem : ∑ j, (p j).val < n * a) (hp : (qualityGame n w γ a k).IsNash p) :
    priceGap n γ a k ((∑ j, (p j).val) / n) ≤ 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hkm, hma⟩ := average_mem hn hk hw hdem hp
  have hsum : ∑ j, (p j).val = n * ((∑ j, (p j).val) / n) := (mul_div_cancel₀ _ hn0.ne').symm
  set m := (∑ j, (p j).val) / n with hm
  have hmk : 0 < m - k := sub_pos.2 hkm
  have hW : 0 < ∑ j, w j * (p j).val ^ (-γ) :=
    Finset.sum_pos (fun j _ => mul_pos (hw j) (Real.rpow_pos_of_pos (p j).2 _))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  -- By convexity, the sum of the left sides is lowest if all prices are the average.
  have hterm : ∀ i, 1 + k * (2 / (m - k) - ((p i).val - k) / (m - k) ^ 2) ≤
      (p i).val / ((p i).val - k) := by
    intro i
    have hi := sub_pos.2 (cost_lt_of_isNash hn hk hw hdem hp i)
    have h1 : 2 / (m - k) - ((p i).val - k) / (m - k) ^ 2 ≤ 1 / ((p i).val - k) := by
      rw [div_sub_div _ _ hmk.ne' (by positivity), div_le_div_iff₀ (by positivity) hi]
      nlinarith [mul_nonneg hmk.le (sq_nonneg ((p i).val - k - (m - k)))]
    have h2 : (p i).val / ((p i).val - k) = 1 + k * (1 / ((p i).val - k)) := by
      field_simp
      ring
    rw [h2]
    linarith [mul_le_mul_of_nonneg_left h1 hk.le]
  have hadd := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _)
    fun i _ => price_equation hn hk hγ hw hdem hp i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    ← Finset.sum_div, div_self hW.ne', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum] at hadd
  have hlow := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_div, Finset.sum_sub_distrib, hsum] at hlow
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlow
  have hma' : 0 < a - m := sub_pos.2 hma
  have hfin : n + k * (n / (m - k)) + γ ≤ n * γ + m / (a - m) := by
    have e1 : (n : ℝ) * 2 / (m - k) - (n * m - n * k) / (m - k) ^ 2 = n / (m - k) := by
      field_simp
      ring
    have e2 : n * m / (n * a - n * m) = m / (a - m) := by
      rw [← mul_sub, mul_div_mul_left _ _ hn0.ne']
    rw [e1] at hlow
    rw [e2] at hadd
    linarith
  have hprod := mul_le_mul_of_nonneg_right hfin (mul_pos hmk hma').le
  rw [show (n + k * (n / (m - k)) + γ) * ((m - k) * (a - m)) =
      (n * (m - k) + k * n + γ * (m - k)) * (a - m) by field_simp,
    show (n * γ + m / (a - m)) * ((m - k) * (a - m)) =
      n * γ * ((m - k) * (a - m)) + m * (m - k) by field_simp] at hprod
  unfold priceGap
  linarith

/-- **Theorem 43:** if competing firms differ in quality, their average price is at least the Nash
price of firms with equal quality. -/
theorem nash_le_average (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hw : ∀ i, 0 < w i)
    (hdem : ∑ j, (p j).val < n * a) (hp : (qualityGame n w γ a k).IsNash p)
    (P : {p : ℝ // 0 < p}) (hkP : k < P.val) (hPa : P.val < a)
    (hP : (intensityGame n γ a k).IsNash (samePrice n P)) : P.val ≤ (∑ j, (p j).val) / n := by
  obtain ⟨hkm, hma⟩ := average_mem hn hk hw hdem hp
  refine not_lt.1 fun h => not_lt.2 (priceGap_average_nonpos hn hk hγ hw hdem hp) ?_
  exact (priceGap_pos_iff hn hk hkP hPa ((intensity_isNash_iff hn hk hγ P hkP hPa).1 hP)
    hkm.le hma.le).2 h

/-- With a power of at most one, the average price of competing firms is at least the best common
price, whatever their qualities. -/
theorem best_le_average_of_intensity_le_one (hn : 2 ≤ n) (hk : 0 < k) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hw : ∀ i, 0 < w i) (hdem : ∑ j, (p j).val < n * a) (hp : (qualityGame n w γ a k).IsNash p) :
    (a + k) / 2 ≤ (∑ j, (p j).val) / n := by
  have hn0 : 0 < n := by omega
  obtain ⟨hkm, hma⟩ := average_mem hn0 hk hw hdem hp
  obtain ⟨P, hP0, hkP, hPa, hP⟩ := exists_priceGap_eq_zero (γ := γ) hn0 hk (hkm.trans hma)
  have hN := (intensity_isNash_iff hn0 hk hγ ⟨P, hP0⟩ hkP hPa).2 hP
  exact (best_le_nash_of_intensity_le_one hn hk hγ hγ1 _ hkP hPa hN).trans
    (nash_le_average hn0 hk hγ hw hdem hp _ hkP hPa hN)

end Leancollusion

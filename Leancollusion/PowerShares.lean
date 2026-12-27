/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Theorem 39: the market of the regulator simulations

This is the one-period market that `CartelEnv` in the regulator repository uses by default. Firms
set prices. Demand is `a` minus the average price, and a firm's share of it is proportional to one
over the square of its price. The Nash price there is found by a search on a grid. Here it is exact.

A common price between cost `k` and `a` is a Nash equilibrium iff it is a root of `priceGap`, and
there is exactly one.

The model leaves out demand shocks, the limits on prices and the small constant that the code adds
to prices. It covers one period and only equilibria with a common price.

## Definitions

* `powerGame`: the game.
* `samePrice`: every firm names the same price.
* `priceGap`: positive below the Nash price and negative above it.

## Theorems

* `samePrice_payoff`: what firms earn at a common price.
* `samePrice_payoff_le`: `(a + k) / 2` is the best common price.
* `powerGame_deviation`: what a firm earns when it alone changes its price.
* `payoff_gap`: what a change of price loses, as a square and a multiple of `priceGap`.
* `samePrice_isNash_iff`: a common price is a Nash equilibrium iff `priceGap` is zero.
* `priceGap_pos_iff`: a price is below the Nash price iff `priceGap` is positive.
* `existsUnique_samePrice_isNash`: there is exactly one such price.
-/

@[expose] public section

namespace Leancollusion

open Filter MathEconLib.GameTheory

variable {n : ℕ} {a k P : ℝ}

/-- Firms set prices, and each gets a share of demand proportional to one over its price squared. -/
noncomputable def powerGame (n : ℕ) (a k : ℝ) :
    StrategicGame (Fin n) (fun _ => {p : ℝ // 0 < p}) ℝ where
  payoff i p := ((p i).val - k) * (((p i).val ^ 2)⁻¹ / ∑ j, ((p j).val ^ 2)⁻¹) *
    max 0 (a - (∑ j, (p j).val) / n)

/-- Every firm names the price `P`. -/
def samePrice (n : ℕ) (P : {p : ℝ // 0 < p}) : Fin n → {p : ℝ // 0 < p} := fun _ => P

/-- Zero at the Nash price, positive below it and negative above it. -/
def priceGap (n : ℕ) (a k P : ℝ) : ℝ :=
  n * P * (a - P) - (P - k) * (2 * ((n : ℝ) - 1) * (a - P) + P)

/-- What a firm earns when it alone names `x`. -/
theorem powerGame_deviation (hn : 0 < n) (P x : {p : ℝ // 0 < p}) (i : Fin n) :
    (powerGame n a k).payoff i (Function.update (samePrice n P) i x) =
      (x.val - k) * (P.val ^ 2 / (P.val ^ 2 + ((n : ℝ) - 1) * x.val ^ 2)) *
        max 0 (a - (x.val + ((n : ℝ) - 1) * P.val) / n) := by
  have hsum : ∀ f : {p : ℝ // 0 < p} → ℝ,
      ∑ j, f (Function.update (samePrice n P) i x j) = f x + ((n : ℝ) - 1) * f P := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), samePrice],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  change ((Function.update (samePrice n P) i x i).val - k) * _ * _ = _
  rw [hsum fun p => (p.val ^ 2)⁻¹, hsum fun p => p.val, Function.update_self]
  have hx := x.2
  have hP := P.2
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  congr 2
  have h1 : 0 < P.val ^ 2 + ((n : ℝ) - 1) * x.val ^ 2 := by positivity
  have h2 : 0 < (x.val ^ 2)⁻¹ + ((n : ℝ) - 1) * (P.val ^ 2)⁻¹ := by positivity
  rw [div_eq_div_iff h2.ne' h1.ne']
  field_simp

/-- Firms with a common price share the market. -/
theorem samePrice_payoff (hn : 0 < n) (P : {p : ℝ // 0 < p}) (i : Fin n) :
    (powerGame n a k).payoff i (samePrice n P) = (P.val - k) * max 0 (a - P.val) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP := P.2
  have h := powerGame_deviation (a := a) (k := k) hn P P i
  rw [show Function.update (samePrice n P) i P = samePrice n P from
    Function.update_eq_self i (samePrice n P)] at h
  rw [h, show P.val + ((n : ℝ) - 1) * P.val = n * P.val by ring,
    mul_div_cancel_left₀ _ hn0.ne',
    show P.val ^ 2 + ((n : ℝ) - 1) * P.val ^ 2 = n * P.val ^ 2 by ring]
  field_simp

/-- No common price earns more than `(a + k) / 2`. -/
theorem samePrice_payoff_le (hn : 0 < n) (P Q : {p : ℝ // 0 < p}) (hk : k < a)
    (hQ : Q.val = (a + k) / 2) (i : Fin n) :
    (powerGame n a k).payoff i (samePrice n P) ≤ (powerGame n a k).payoff i (samePrice n Q) := by
  rw [samePrice_payoff hn, samePrice_payoff hn, hQ,
    max_eq_right (by linarith : 0 ≤ a - (a + k) / 2)]
  refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
  rcases le_total (a - P.val) 0 with h | h
  · rw [max_eq_left h, mul_zero]
    nlinarith
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (2 * P.val - a - k)]

/-- What a firm loses when it changes its price to `x`, up to a positive factor. -/
theorem payoff_gap (n : ℕ) (a k P x : ℝ) :
    (P - k) * (a - P) * (P ^ 2 + ((n : ℝ) - 1) * x ^ 2) -
        (x - k) * P ^ 2 * (n * a - (x + ((n : ℝ) - 1) * P)) =
      ((P - k) * (a - P) * ((n : ℝ) - 1) + P ^ 2) * (x - P) ^ 2 +
        priceGap n a k P * P * (P - x) := by
  unfold priceGap
  ring

/-- **Theorem 39:** a common price between cost and `a` is a Nash equilibrium iff `priceGap` is zero
there. -/
theorem samePrice_isNash_iff (hn : 0 < n) (P : {p : ℝ // 0 < p}) (hkP : k < P.val)
    (hPa : P.val < a) :
    (powerGame n a k).IsNash (samePrice n P) ↔ priceGap n a k P.val = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hP := P.2
  have hC : 0 < (P.val - k) * (a - P.val) * ((n : ℝ) - 1) + P.val ^ 2 := by
    have := mul_nonneg (mul_nonneg (sub_pos.2 hkP).le (sub_pos.2 hPa).le) hn1
    positivity
  -- While there is demand, a change of price does not pay iff `payoff_gap` is not negative.
  have hdev : ∀ (i : Fin n) (x : {p : ℝ // 0 < p}), 0 ≤ a - (x.val + ((n : ℝ) - 1) * P.val) / n →
      ((powerGame n a k).payoff i (Function.update (samePrice n P) i x) ≤
        (powerGame n a k).payoff i (samePrice n P) ↔
          0 ≤ ((P.val - k) * (a - P.val) * ((n : ℝ) - 1) + P.val ^ 2) * (x.val - P.val) ^ 2 +
            priceGap n a k P.val * P.val * (P.val - x.val)) := by
    intro i x hx
    have hD : 0 < P.val ^ 2 + ((n : ℝ) - 1) * x.val ^ 2 := by positivity
    rw [powerGame_deviation hn, samePrice_payoff hn, max_eq_right hx,
      max_eq_right (sub_pos.2 hPa).le, ← payoff_gap, sub_nonneg,
      show (x.val - k) * (P.val ^ 2 / (P.val ^ 2 + ((n : ℝ) - 1) * x.val ^ 2)) *
        (a - (x.val + ((n : ℝ) - 1) * P.val) / n) =
          (x.val - k) * P.val ^ 2 * (n * a - (x.val + ((n : ℝ) - 1) * P.val)) /
            (P.val ^ 2 + ((n : ℝ) - 1) * x.val ^ 2) / n by field_simp,
      div_le_div_iff_of_pos_right hn0, div_le_iff₀ hD]
  rw [StrategicGame.isNash_iff]
  constructor
  · intro h
    by_contra hG
    set G := priceGap n a k P.val with hGdef
    set C := (P.val - k) * (a - P.val) * ((n : ℝ) - 1) + P.val ^ 2
    -- A small step in the direction of `G` would pay.
    have hlim : ∀ f : ℝ → ℝ, Continuous f → 0 < f 0 → ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0), 0 < f s :=
      fun f hf h0 => (hf.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, ⟨⟨h1, h2⟩, h3⟩, hs⟩ := (((hlim (fun s => P.val + s * G) (by fun_prop)
      (by rwa [zero_mul, add_zero])).and
      (hlim (fun s => a - (P.val + s * G + ((n : ℝ) - 1) * P.val) / n)
        (by fun_prop) (by
        rw [zero_mul, add_zero, show P.val + ((n : ℝ) - 1) * P.val = n * P.val by ring,
          mul_div_cancel_left₀ _ hn0.ne']
        exact sub_pos.2 hPa))).and
      (hlim (fun s => P.val - s * C) (by fun_prop) (by rwa [zero_mul, sub_zero]))).and
        self_mem_nhdsWithin |>.exists
    have hle := (hdev ⟨0, hn⟩ ⟨P.val + s * G, h1⟩ h2.le).1 (h _ _)
    have hsG : 0 < s * G ^ 2 := mul_pos hs (by positivity)
    have := mul_pos hsG h3
    linarith
  · intro hG i x
    rcases le_total 0 (a - (x.val + ((n : ℝ) - 1) * P.val) / n) with hx | hx
    · rw [hdev i x hx, hG, zero_mul, zero_mul, add_zero]
      positivity
    · rw [powerGame_deviation hn, max_eq_left hx, mul_zero, samePrice_payoff hn,
        max_eq_right (sub_pos.2 hPa).le]
      exact div_nonneg (mul_nonneg (sub_pos.2 hkP).le (sub_pos.2 hPa).le) hn0.le

/-- Between cost and `a`, `priceGap` is positive exactly below its root. -/
theorem priceGap_pos_iff (hn : 0 < n) (hk : 0 < k) (hkP : k < P) (hPa : P < a)
    (hP : priceGap n a k P = 0) {x : ℝ} (hkx : k ≤ x) (hxa : x ≤ a) :
    0 < priceGap n a k x ↔ x < P := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- Divide out the root. What is left is linear and negative at both ends.
  let L : ℝ → ℝ := fun y => ((n : ℝ) - 3) * (y + P) + ((2 - n) * a - (2 * n - 3) * k)
  have hfac : ∀ y, priceGap n a k y = (y - P) * L y := by
    intro y
    have : priceGap n a k y - priceGap n a k P = (y - P) * L y := by
      simp only [priceGap, L]
      ring
    rwa [hP, sub_zero] at this
  have hLk : L k < 0 := by
    have h : 0 < priceGap n a k k := by
      rw [priceGap, sub_self, zero_mul, sub_zero]
      exact mul_pos (mul_pos hn0 hk) (by linarith)
    rw [hfac] at h
    exact neg_of_mul_pos_right h (by linarith)
  have hLa : L a < 0 := by
    have h : priceGap n a k a < 0 := by
      have := mul_pos (show 0 < a - k by linarith) (show 0 < a by linarith)
      rw [priceGap, sub_self, mul_zero, mul_zero]
      linarith
    rw [hfac] at h
    exact neg_of_mul_neg_right h (by linarith)
  have hL : L x < 0 := by
    have h : (a - k) * L x = (a - x) * L k + (x - k) * L a := by
      simp only [L]
      ring
    nlinarith [mul_nonneg (sub_nonneg.2 hxa) (neg_pos.2 hLk).le,
      mul_nonneg (sub_nonneg.2 hkx) (neg_pos.2 hLa).le]
  rw [hfac, ← sub_neg (a := x)]
  exact ⟨fun h => neg_of_mul_pos_left h hL.le, fun h => mul_pos_of_neg_of_neg h hL⟩

/-- Exactly one common price between cost and `a` is a Nash equilibrium. -/
theorem existsUnique_samePrice_isNash (hn : 0 < n) (hk : 0 < k) (hka : k < a) :
    ∃! P : {p : ℝ // 0 < p}, k < P.val ∧ P.val < a ∧
      (powerGame n a k).IsNash (samePrice n P) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow : 0 < priceGap n a k k := by
    rw [priceGap, sub_self, zero_mul, sub_zero]
    exact mul_pos (mul_pos hn0 hk) (sub_pos.2 hka)
  have hhigh : priceGap n a k a < 0 := by
    have := mul_pos (sub_pos.2 hka) (hk.trans hka)
    rw [priceGap, sub_self, mul_zero, mul_zero]
    linarith
  have hcont : Continuous (priceGap n a k) := by
    unfold priceGap
    fun_prop
  obtain ⟨P, ⟨hkP, hPa⟩, hP⟩ := intermediate_value_Ioo' hka.le hcont.continuousOn ⟨hhigh, hlow⟩
  refine ⟨⟨P, hk.trans hkP⟩, ⟨hkP, hPa, (samePrice_isNash_iff hn _ hkP hPa).2 hP⟩, ?_⟩
  rintro Q ⟨hkQ, hQa, hQ⟩
  have hQ := (samePrice_isNash_iff hn Q hkQ hQa).1 hQ
  refine Subtype.ext (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))
  · exact ((priceGap_pos_iff hn hk hkQ hQa hQ hkP.le hPa.le).2 h).ne' hP
  · exact ((priceGap_pos_iff hn hk hkP hPa hP hkQ.le hQa.le).2 h).ne' hQ

end Leancollusion

/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import MathEconLib.GameTheory.Strategic.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The market of the regulator simulations

This is the one-period market of `CartelEnv` in the regulator repository. Firms set prices. Demand
is `a` minus the average price, and a firm's share of it is proportional to one over its price to
the power `γ`. The code calls `γ` `competition_intensity`, and its default is `2`. Firms can also
differ in quality `w i`, which multiplies that number.

The model leaves out demand shocks, the limits on prices and the small constant that the
code adds to prices. Theorems 39 to 44 use it.

## Definitions

* `qualityGame`: the game with any power and any qualities.
* `intensityGame`: the game with any power and equal qualities.
* `powerGame`: the game with the default power.
* `samePrice`: every firm names the same price.

## Theorems

* `qualityGame_one`: with equal qualities, `qualityGame` is `intensityGame`.
* `intensityGame_two`: with the power `2`, `intensityGame` is `powerGame`.
* `sum_update_price`: sums over firms when one of them changes its price.
* `sum_erase_samePrice`: sums over a firm's rivals when they name the same price.
* `powerGame_deviation`: what a firm earns when it alone leaves a common price.
* `samePrice_payoff`: what firms earn at a common price.
* `samePrice_payoff_le`: `(a + k) / 2` is the best common price.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {n : ℕ} {a k γ : ℝ}

/-- Firms set prices, and each gets a share of demand proportional to its quality `w i` over its
price to the power `γ`. -/
noncomputable def qualityGame (n : ℕ) (w : Fin n → ℝ) (γ a k : ℝ) :
    StrategicGame (Fin n) (fun _ => {p : ℝ // 0 < p}) ℝ where
  payoff i p := ((p i).val - k) * (w i * (p i).val ^ (-γ) / ∑ j, w j * (p j).val ^ (-γ)) *
    max 0 (a - (∑ j, (p j).val) / n)

/-- The game when firms have the same quality. -/
noncomputable def intensityGame (n : ℕ) (γ a k : ℝ) :
    StrategicGame (Fin n) (fun _ => {p : ℝ // 0 < p}) ℝ where
  payoff i p := ((p i).val - k) * ((p i).val ^ (-γ) / ∑ j, (p j).val ^ (-γ)) *
    max 0 (a - (∑ j, (p j).val) / n)

/-- The same with the default power, so with the square of the price. -/
noncomputable def powerGame (n : ℕ) (a k : ℝ) :
    StrategicGame (Fin n) (fun _ => {p : ℝ // 0 < p}) ℝ where
  payoff i p := ((p i).val - k) * (((p i).val ^ 2)⁻¹ / ∑ j, ((p j).val ^ 2)⁻¹) *
    max 0 (a - (∑ j, (p j).val) / n)

/-- Every firm names the price `P`. -/
def samePrice (n : ℕ) (P : {p : ℝ // 0 < p}) : Fin n → {p : ℝ // 0 < p} := fun _ => P

/-- Equal qualities do not matter. -/
theorem qualityGame_one : qualityGame n (fun _ => 1) γ a k = intensityGame n γ a k := by
  simp only [qualityGame, intensityGame, one_mul]

/-- With the default power this is `powerGame`. -/
theorem intensityGame_two : intensityGame n 2 a k = powerGame n a k := by
  have h : ∀ p : {p : ℝ // 0 < p}, p.val ^ (-2 : ℝ) = (p.val ^ 2)⁻¹ := fun p => by
    rw [Real.rpow_neg p.2.le, Real.rpow_two]
  simp only [intensityGame, powerGame, h]

/-- A sum over firms when one of them alone names `x`. -/
theorem sum_update_price (p : Fin n → {p : ℝ // 0 < p}) (x : {p : ℝ // 0 < p}) (i : Fin n)
    (f : Fin n → {p : ℝ // 0 < p} → ℝ) :
    ∑ j, f j (Function.update p i x j) = f i x + ∑ j ∈ Finset.univ.erase i, f j (p j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- A sum over a firm's rivals when they all name `P`. -/
theorem sum_erase_samePrice (hn : 0 < n) (P : {p : ℝ // 0 < p}) (i : Fin n)
    (f : {p : ℝ // 0 < p} → ℝ) :
    ∑ j ∈ Finset.univ.erase i, f (samePrice n P j) = ((n : ℝ) - 1) * f P := by
  simp only [samePrice]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]

/-- What a firm earns when it alone names `x`, with the default power. -/
theorem powerGame_deviation (hn : 0 < n) (P x : {p : ℝ // 0 < p}) (i : Fin n) :
    (powerGame n a k).payoff i (Function.update (samePrice n P) i x) =
      (x.val - k) * (P.val ^ 2 / (P.val ^ 2 + ((n : ℝ) - 1) * x.val ^ 2)) *
        max 0 (a - (x.val + ((n : ℝ) - 1) * P.val) / n) := by
  change ((Function.update (samePrice n P) i x i).val - k) * _ * _ = _
  rw [sum_update_price _ x i fun _ p => (p.val ^ 2)⁻¹,
    sum_erase_samePrice hn P i fun p => (p.val ^ 2)⁻¹,
    sum_update_price _ x i fun _ p => p.val,
    sum_erase_samePrice hn P i fun p => p.val, Function.update_self]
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

end Leancollusion

/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.DepartureProfit
public import Leancollusion.PowerShares
import Mathlib.Tactic

/-!
# Equilibria when firms differ in quality

This is the market of the regulator simulations when firms differ in quality, as they do there with
`use_enhanced_market_shares`. A firm's quality only scales its rivals' part of the market, so the
results of `DepartureProfit` apply. In equilibrium each firm's price solves an equation in that
price and in totals that are the same for all firms.

That an equilibrium exists is only shown for equal qualities, in Theorem 39.

## Theorems

* `qualityGame_update`: what a firm earns when it alone changes its price.
* `rivals_nonneg`: the rivals' part of the market is not negative.
* `quality_isNash_iff`: prices are an equilibrium iff every firm's slope is zero.
* `cost_lt_of_isNash`: in equilibrium every firm charges more than cost.
* `price_equation`: the equation for each firm's price.
* `price_le_of_quality_le`: a firm of higher quality charges at least as much.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {n : ℕ} {w : Fin n → ℝ} {a k γ : ℝ}

/-- What a firm earns when it alone changes its price to `x`. -/
theorem qualityGame_update (hw : ∀ i, 0 < w i) (p : Fin n → {p : ℝ // 0 < p})
    (x : {p : ℝ // 0 < p}) (i : Fin n) :
    (qualityGame n w γ a k).payoff i (Function.update p i x) =
      (x.val - k) * (x.val ^ (-γ) / (x.val ^ (-γ) +
        (∑ j ∈ Finset.univ.erase i, w j * (p j).val ^ (-γ)) / w i)) *
          max 0 (a - (x.val + ∑ j ∈ Finset.univ.erase i, (p j).val) / n) := by
  change ((Function.update p i x i).val - k) * _ * _ = _
  rw [sum_update_price p x i fun j p => w j * p.val ^ (-γ), sum_update_price p x i fun _ p => p.val,
    Function.update_self]
  have hi := hw i
  congr 2
  rw [← mul_div_mul_left _ (x.val ^ (-γ) + _) hi.ne', mul_add, mul_div_cancel₀ _ hi.ne']

/-- The rivals' part of the market, in units of the firm's own quality, is not negative. -/
theorem rivals_nonneg (hw : ∀ i, 0 < w i) (p : Fin n → {p : ℝ // 0 < p}) (i : Fin n) :
    0 ≤ (∑ j ∈ Finset.univ.erase i, w j * (p j).val ^ (-γ)) / w i :=
  div_nonneg (Finset.sum_nonneg fun j _ =>
    (mul_pos (hw j) (Real.rpow_pos_of_pos (p j).2 _)).le) (hw i).le

/-- If every firm charges more than cost and there is demand, prices are a Nash equilibrium iff
every firm's slope is zero. -/
theorem quality_isNash_iff (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hw : ∀ i, 0 < w i)
    (p : Fin n → {p : ℝ // 0 < p}) (hkp : ∀ i, k < (p i).val) (hdem : ∑ j, (p j).val < n * a) :
    (qualityGame n w γ a k).IsNash p ↔ ∀ i, departureSlope n γ a k
      ((∑ j ∈ Finset.univ.erase i, w j * (p j).val ^ (-γ)) / w i)
        (∑ j ∈ Finset.univ.erase i, (p j).val) (p i).val = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [StrategicGame.isNash_iff]
  refine forall_congr' fun i => ?_
  have hpB : (p i).val < n * a - ∑ j ∈ Finset.univ.erase i, (p j).val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hdem
    linarith
  have hself : (qualityGame n w γ a k).payoff i p = departureProfit n γ a k
      ((∑ j ∈ Finset.univ.erase i, w j * (p j).val ^ (-γ)) / w i)
        (∑ j ∈ Finset.univ.erase i, (p j).val) (p i).val := by
    have h := qualityGame_update (γ := γ) (a := a) (k := k) hw p (p i) i
    rw [Function.update_eq_self, max_eq_right] at h
    · exact h
    · rw [sub_nonneg, div_le_iff₀ hn0]
      linarith
  rw [← forall_le_departureProfit_iff hn hk hγ (rivals_nonneg hw p i) (hkp i) hpB, hself]
  exact forall_congr' fun x => by rw [qualityGame_update hw]

/-- In a Nash equilibrium with demand, every firm charges more than cost. -/
theorem cost_lt_of_isNash (hn : 0 < n) (hk : 0 < k) (hw : ∀ i, 0 < w i)
    {p : Fin n → {p : ℝ // 0 < p}} (hdem : ∑ j, (p j).val < n * a)
    (hp : (qualityGame n w γ a k).IsNash p) (i : Fin n) :
    k < (p i).val := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hle
  have hle := not_lt.1 hle
  have hdev := (StrategicGame.isNash_iff _ _).1 hp i
  have hself := qualityGame_update (γ := γ) (a := a) (k := k) hw p (p i) i
  rw [Function.update_eq_self] at hself
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hdem
  have hc := rivals_nonneg (γ := γ) hw p i
  have hpos : ∀ x : {p : ℝ // 0 < p}, x.val + ∑ j ∈ Finset.univ.erase i, (p j).val < n * a →
      0 < x.val ^ (-γ) / (x.val ^ (-γ) +
        (∑ j ∈ Finset.univ.erase i, w j * (p j).val ^ (-γ)) / w i) *
        max 0 (a - (x.val + ∑ j ∈ Finset.univ.erase i, (p j).val) / n) := by
    intro x hx
    have := Real.rpow_pos_of_pos x.2 (-γ)
    refine mul_pos (by positivity) (lt_max_of_lt_right ?_)
    rw [sub_pos, div_lt_iff₀ hn0]
    linarith
  have hown := hpos (p i) hdem
  rcases lt_or_ge (k + ∑ j ∈ Finset.univ.erase i, (p j).val) (n * a) with hB | hB
  · -- A price a little above cost would earn something.
    have hx : 0 < (k + (n * a - ∑ j ∈ Finset.univ.erase i, (p j).val)) / 2 := by linarith
    have h := hdev ⟨_, hx⟩
    rw [hself, qualityGame_update hw, mul_assoc, mul_assoc] at h
    have h1 := mul_pos (show 0 < (k + (n * a - ∑ j ∈ Finset.univ.erase i, (p j).val)) / 2 - k by
      linarith) (hpos ⟨_, hx⟩ (by change _ / 2 + _ < _; linarith))
    exact absurd (h1.trans_le h)
      (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) hown.le))
  · -- The firm sells at a loss, and would lose nothing at cost.
    have h := hdev ⟨k, hk⟩
    rw [hself, qualityGame_update hw, mul_assoc, mul_assoc, sub_self, zero_mul] at h
    exact absurd h (not_le.2 (mul_neg_of_neg_of_pos (by linarith) hown))

/-- In a Nash equilibrium with demand, each firm's price solves an equation in that price and in
totals that are the same for all firms. -/
theorem price_equation (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hw : ∀ i, 0 < w i)
    {p : Fin n → {p : ℝ // 0 < p}} (hdem : ∑ j, (p j).val < n * a)
    (hp : (qualityGame n w γ a k).IsNash p) (i : Fin n) :
    (p i).val / ((p i).val - k) +
        γ * (w i * (p i).val ^ (-γ) / ∑ j, w j * (p j).val ^ (-γ)) =
      γ + (p i).val / (n * a - ∑ j, (p j).val) := by
  have hkp := cost_lt_of_isNash hn hk hw hdem hp
  have h := (quality_isNash_iff hn hk hγ hw p hkp hdem).1 hp i
  have hR : 0 < n * a - ∑ j, (p j).val := sub_pos.2 hdem
  have hW : 0 < ∑ j, w j * (p j).val ^ (-γ) :=
    Finset.sum_pos (fun j _ => mul_pos (hw j) (Real.rpow_pos_of_pos (p j).2 _))
      ⟨i, Finset.mem_univ i⟩
  have h1 := Finset.add_sum_erase _ (fun j => w j * (p j).val ^ (-γ)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase _ (fun j => (p j).val) (Finset.mem_univ i)
  have hi := (p i).2
  have hwi := hw i
  have hki := sub_pos.2 (hkp i)
  have hs : 0 < (p i).val ^ (-γ) := Real.rpow_pos_of_pos hi _
  rw [departureSlope, show n * a - ∑ j ∈ Finset.univ.erase i, (p j).val - (p i).val =
    n * a - ∑ j, (p j).val by linarith, eq_sub_of_add_eq' h1,
    show (p i).val ^ (-γ) + (∑ j, w j * (p j).val ^ (-γ) - w i * (p i).val ^ (-γ)) / w i =
      (∑ j, w j * (p j).val ^ (-γ)) / w i by
        field_simp
        ring] at h
  generalize ∑ j, w j * (p j).val ^ (-γ) = W at *
  generalize n * a - ∑ j, (p j).val = R at *
  field_simp at h ⊢
  linarith

/-- In a Nash equilibrium with demand, a firm of higher quality charges at least as much. -/
theorem price_le_of_quality_le (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hw : ∀ i, 0 < w i)
    {p : Fin n → {p : ℝ // 0 < p}} (hdem : ∑ j, (p j).val < n * a)
    (hp : (qualityGame n w γ a k).IsNash p) {i j : Fin n} (hij : w i ≤ w j) :
    (p i).val ≤ (p j).val := by
  have hkp := cost_lt_of_isNash hn hk hw hdem hp
  refine not_lt.1 fun hlt => ?_
  have hj := sub_pos.2 (hkp j)
  have h1 : (p i).val / ((p i).val - k) < (p j).val / ((p j).val - k) := by
    rw [div_lt_div_iff₀ (sub_pos.2 (hkp i)) hj]
    linarith [mul_lt_mul_of_pos_left hlt hk]
  have hW : 0 < ∑ j, w j * (p j).val ^ (-γ) :=
    Finset.sum_pos (fun j _ => mul_pos (hw j) (Real.rpow_pos_of_pos (p j).2 _))
      ⟨i, Finset.mem_univ i⟩
  have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul hij (Real.rpow_le_rpow_of_nonpos (p j).2 hlt.le (neg_nonpos.2 hγ))
      (Real.rpow_pos_of_pos (p i).2 _).le (hw j).le) hW.le) hγ
  have h3 := div_lt_div_of_pos_right hlt (sub_pos.2 hdem)
  linarith [price_equation hn hk hγ hw hdem hp i, price_equation hn hk hγ hw hdem hp j]

end Leancollusion

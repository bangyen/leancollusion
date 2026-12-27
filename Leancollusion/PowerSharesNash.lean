/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PowerShares
public import Leancollusion.PriceGap
import Leancollusion.DepartureProfit
import Mathlib.Tactic

/-!
# Theorem 39: the Nash price in the simulations' market

The regulator simulations find the Nash price by a search on a grid that assumes a common price.
Here it is exact, for any power `γ ≥ 0`. Prices at which there is demand are a Nash equilibrium iff
all firms charge the same root of `priceGap` between cost `k` and `a`. There is exactly one.

Firms cannot charge different prices in equilibrium. What makes a price best for a firm depends only
on the price itself and on totals that are the same for all firms, and one price at most satisfies
it.

Prices so high that nobody buys are left out. If they are high enough, no firm can change that
alone.

## Theorems

* `intensity_isNash_iff`: a common price is a Nash equilibrium iff `priceGap` is zero.
* `cost_lt_of_isNash`: in equilibrium every firm charges more than cost.
* `eq_of_isNash`: in equilibrium all firms charge the same price.
* `existsUnique_intensity_isNash`: there is exactly one equilibrium with demand.
* `samePrice_isNash_iff`: the criterion for the default power.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {n : ℕ} {a k γ : ℝ}

/-- If every firm charges more than cost and there is demand, prices are a Nash equilibrium iff
every firm's slope is zero. -/
private theorem isNash_iff_departureSlope (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ)
    (p : Fin n → {p : ℝ // 0 < p}) (hkp : ∀ i, k < (p i).val) (hdem : ∑ j, (p j).val < n * a) :
    (intensityGame n γ a k).IsNash p ↔ ∀ i, departureSlope n γ a k
      (∑ j ∈ Finset.univ.erase i, (p j).val ^ (-γ)) (∑ j ∈ Finset.univ.erase i, (p j).val)
        (p i).val = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [StrategicGame.isNash_iff]
  refine forall_congr' fun i => ?_
  have hc : 0 ≤ ∑ j ∈ Finset.univ.erase i, (p j).val ^ (-γ) :=
    Finset.sum_nonneg fun j _ => (Real.rpow_pos_of_pos (p j).2 _).le
  have hpB : (p i).val < n * a - ∑ j ∈ Finset.univ.erase i, (p j).val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hdem
    linarith
  have hself : (intensityGame n γ a k).payoff i p = departureProfit n γ a k
      (∑ j ∈ Finset.univ.erase i, (p j).val ^ (-γ)) (∑ j ∈ Finset.univ.erase i, (p j).val)
        (p i).val := by
    have h := intensityGame_update (γ := γ) (a := a) (k := k) p (p i) i
    rw [Function.update_eq_self, max_eq_right] at h
    · exact h
    · rw [sub_nonneg, div_le_iff₀ hn0]
      linarith
  rw [← forall_le_departureProfit_iff hn hk hγ hc (hkp i) hpB, hself]
  exact forall_congr' fun x => by rw [intensityGame_update]

/-- **Theorem 39:** a common price between cost and `a` is a Nash equilibrium iff `priceGap` is zero
there. -/
theorem intensity_isNash_iff (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (P : {p : ℝ // 0 < p})
    (hkP : k < P.val) (hPa : P.val < a) :
    (intensityGame n γ a k).IsNash (samePrice n P) ↔ priceGap n γ a k P.val = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hdem : ∑ j, (samePrice n P j).val < n * a := by
    simp only [samePrice]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left hPa hn0
  rw [isNash_iff_departureSlope hn hk hγ (samePrice n P) (fun _ => hkP) hdem,
    ← departureSlope_eq_zero_iff hn hk hkP hPa]
  have hsum := fun i => sum_erase_samePrice hn P i fun p => p.val ^ (-γ)
  have hsum' := fun i => sum_erase_samePrice hn P i fun p => p.val
  simp only [hsum, hsum']
  exact ⟨fun h => h ⟨0, hn⟩, fun h _ => h⟩

/-- In a Nash equilibrium with demand, every firm charges more than cost. -/
theorem cost_lt_of_isNash (hn : 0 < n) (hk : 0 < k) {p : Fin n → {p : ℝ // 0 < p}}
    (hdem : ∑ j, (p j).val < n * a) (hp : (intensityGame n γ a k).IsNash p) (i : Fin n) :
    k < (p i).val := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hle
  have hle := not_lt.1 hle
  have hdev := (StrategicGame.isNash_iff _ _).1 hp i
  have hself := intensityGame_update (γ := γ) (a := a) (k := k) p (p i) i
  rw [Function.update_eq_self] at hself
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hdem
  have hc : 0 ≤ ∑ j ∈ Finset.univ.erase i, (p j).val ^ (-γ) :=
    Finset.sum_nonneg fun j _ => (Real.rpow_pos_of_pos (p j).2 _).le
  have hpos : ∀ x : {p : ℝ // 0 < p}, x.val + ∑ j ∈ Finset.univ.erase i, (p j).val < n * a →
      0 < x.val ^ (-γ) / (x.val ^ (-γ) + ∑ j ∈ Finset.univ.erase i, (p j).val ^ (-γ)) *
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
    rw [hself, intensityGame_update, mul_assoc, mul_assoc] at h
    have h1 := mul_pos (show 0 < (k + (n * a - ∑ j ∈ Finset.univ.erase i, (p j).val)) / 2 - k by
      linarith) (hpos ⟨_, hx⟩ (by change _ / 2 + _ < _; linarith))
    exact absurd (h1.trans_le h)
      (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) hown.le))
  · -- The firm sells at a loss, and would lose nothing at cost.
    have h := hdev ⟨k, hk⟩
    rw [hself, intensityGame_update, mul_assoc, mul_assoc, sub_self, zero_mul] at h
    exact absurd h (not_le.2 (mul_neg_of_neg_of_pos (by linarith) hown))

/-- In a Nash equilibrium with demand, all firms charge the same price. -/
theorem eq_of_isNash (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) {p : Fin n → {p : ℝ // 0 < p}}
    (hdem : ∑ j, (p j).val < n * a) (hp : (intensityGame n γ a k).IsNash p) (i j : Fin n) :
    p i = p j := by
  have hkp := cost_lt_of_isNash hn hk hdem hp
  have hslope := (isNash_iff_departureSlope hn hk hγ p hkp hdem).1 hp
  have hR : 0 < n * a - ∑ j, (p j).val := sub_pos.2 hdem
  have hW : 0 < ∑ j, (p j).val ^ (-γ) :=
    Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (p j).2 _) ⟨i, Finset.mem_univ i⟩
  -- Each firm's condition in terms of its own price and the totals.
  have hcond : ∀ i, (p i).val / ((p i).val - k) + γ * ((p i).val ^ (-γ) / ∑ j, (p j).val ^ (-γ)) =
      γ + (p i).val / (n * a - ∑ j, (p j).val) := by
    intro i
    have h := hslope i
    have h1 := Finset.add_sum_erase _ (fun j => (p j).val ^ (-γ)) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase _ (fun j => (p j).val) (Finset.mem_univ i)
    rw [departureSlope, h1, show n * a - ∑ j ∈ Finset.univ.erase i, (p j).val - (p i).val =
      n * a - ∑ j, (p j).val by linarith, eq_sub_of_add_eq' h1] at h
    have hi := (p i).2
    have hki := sub_pos.2 (hkp i)
    generalize ∑ j, (p j).val ^ (-γ) = W at *
    generalize n * a - ∑ j, (p j).val = R at *
    field_simp at h ⊢
    linarith
  have key : ∀ i j, ¬ (p i).val < (p j).val := by
    intro i j hlt
    have hi := sub_pos.2 (hkp i)
    have h1 : (p j).val / ((p j).val - k) < (p i).val / ((p i).val - k) := by
      rw [div_lt_div_iff₀ (sub_pos.2 (hkp j)) hi]
      linarith [mul_lt_mul_of_pos_left hlt hk]
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (p i).2 hlt.le (neg_nonpos.2 hγ)) hW.le) hγ
    have h3 := div_lt_div_of_pos_right hlt hR
    linarith [hcond i, hcond j]
  exact Subtype.ext (le_antisymm (not_lt.1 (key j i)) (not_lt.1 (key i j)))

/-- There is exactly one Nash equilibrium with demand. -/
theorem existsUnique_intensity_isNash (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hka : k < a) :
    ∃! p : Fin n → {p : ℝ // 0 < p},
      ∑ j, (p j).val < n * a ∧ (intensityGame n γ a k).IsNash p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow : 0 < priceGap n γ a k k := by
    rw [priceGap, sub_self, zero_mul, sub_zero]
    exact mul_pos (mul_pos hn0 hk) (sub_pos.2 hka)
  have hhigh : priceGap n γ a k a < 0 := by
    have := mul_pos (sub_pos.2 hka) (hk.trans hka)
    rw [priceGap, sub_self, mul_zero, mul_zero]
    linarith
  have hcont : Continuous (priceGap n γ a k) := by
    unfold priceGap
    fun_prop
  obtain ⟨P, ⟨hkP, hPa⟩, hP⟩ := intermediate_value_Ioo' hka.le hcont.continuousOn ⟨hhigh, hlow⟩
  have hsum : ∀ Q : {p : ℝ // 0 < p}, ∑ j, (samePrice n Q j).val = n * Q.val := fun Q => by
    simp only [samePrice]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨samePrice n ⟨P, hk.trans hkP⟩, ⟨?_, (intensity_isNash_iff hn hk hγ _ hkP hPa).2 hP⟩, ?_⟩
  · rw [hsum]
    exact mul_lt_mul_of_pos_left hPa hn0
  · rintro q ⟨hdem, hq⟩
    have hsame : q = samePrice n (q ⟨0, hn⟩) := funext fun i => eq_of_isNash hn hk hγ hdem hq i _
    have hkQ := cost_lt_of_isNash hn hk hdem hq ⟨0, hn⟩
    generalize q ⟨0, hn⟩ = Q at *
    subst hsame
    rw [hsum] at hdem
    have hQa := lt_of_mul_lt_mul_left hdem hn0.le
    have hQ := (intensity_isNash_iff hn hk hγ Q hkQ hQa).1 hq
    refine congrArg _ (Subtype.ext (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)))
    · exact ((priceGap_pos_iff hn hk hkQ hQa hQ hkP.le hPa.le).2 h).ne' hP
    · exact ((priceGap_pos_iff hn hk hkP hPa hP hkQ.le hQa.le).2 h).ne' hQ

/-- The criterion for the default power. -/
theorem samePrice_isNash_iff (hn : 0 < n) (hk : 0 < k) (P : {p : ℝ // 0 < p}) (hkP : k < P.val)
    (hPa : P.val < a) :
    (powerGame n a k).IsNash (samePrice n P) ↔ priceGap n 2 a k P.val = 0 := by
  rw [← intensityGame_two, intensity_isNash_iff hn hk two_pos.le P hkP hPa]

end Leancollusion

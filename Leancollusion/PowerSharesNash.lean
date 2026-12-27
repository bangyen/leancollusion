/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PowerShares
public import Leancollusion.PriceGap
import Leancollusion.QualityShares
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
* `eq_of_isNash`: in equilibrium all firms charge the same price.
* `existsUnique_intensity_isNash`: there is exactly one equilibrium with demand.
* `samePrice_isNash_iff`: the criterion for the default power.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {n : ℕ} {a k γ : ℝ}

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
  rw [← qualityGame_one, quality_isNash_iff hn hk hγ (fun _ => one_pos) (samePrice n P)
    (fun _ => hkP) hdem, ← departureSlope_eq_zero_iff hn hk hkP hPa]
  have hsum := fun i => sum_erase_samePrice hn P i fun p => p.val ^ (-γ)
  have hsum' := fun i => sum_erase_samePrice hn P i fun p => p.val
  simp only [one_mul, div_one, hsum, hsum']
  exact ⟨fun h => h ⟨0, hn⟩, fun h _ => h⟩

/-- In a Nash equilibrium with demand, all firms charge the same price. -/
theorem eq_of_isNash (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) {p : Fin n → {p : ℝ // 0 < p}}
    (hdem : ∑ j, (p j).val < n * a) (hp : (intensityGame n γ a k).IsNash p) (i j : Fin n) :
    p i = p j := by
  rw [← qualityGame_one] at hp
  have h := fun i j => price_le_of_quality_le hn hk hγ (fun _ => one_pos) hdem hp (i := i) (j := j)
    le_rfl
  exact Subtype.ext (le_antisymm (h i j) (h j i))

/-- There is exactly one Nash equilibrium with demand. -/
theorem existsUnique_intensity_isNash (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hka : k < a) :
    ∃! p : Fin n → {p : ℝ // 0 < p},
      ∑ j, (p j).val < n * a ∧ (intensityGame n γ a k).IsNash p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨P, hP0, hkP, hPa, hP⟩ := exists_priceGap_eq_zero (γ := γ) hn hk hka
  have hsum : ∀ Q : {p : ℝ // 0 < p}, ∑ j, (samePrice n Q j).val = n * Q.val := fun Q => by
    simp only [samePrice]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨samePrice n ⟨P, hP0⟩, ⟨?_, (intensity_isNash_iff hn hk hγ _ hkP hPa).2 hP⟩, ?_⟩
  · rw [hsum]
    exact mul_lt_mul_of_pos_left hPa hn0
  · rintro q ⟨hdem, hq⟩
    have hsame : q = samePrice n (q ⟨0, hn⟩) := funext fun i => eq_of_isNash hn hk hγ hdem hq i _
    have hkQ := cost_lt_of_isNash hn hk (fun _ => one_pos) hdem (qualityGame_one ▸ hq) ⟨0, hn⟩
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

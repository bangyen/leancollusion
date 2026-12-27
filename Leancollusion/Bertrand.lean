/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.GrimTrigger
public import Mathlib.Data.Fintype.Card
import Leancollusion.OneShot
import Mathlib.Tactic

/-!
# Theorem 16: collusion when firms compete in prices

The Bertrand game: firms name prices, all customers go to the cheapest, and firms that tie share
them equally. Goods are identical and firms have the same marginal cost `k`. Demand at price `p` is
`(a - p) / b`, and zero above `a`, as in the Cournot files. Prices may be any real number, even
below cost or negative, and the cheapest firms must serve all of demand. A firm can stay out by
naming a price above its rivals'.

For a common price that never changes, collusion is all or nothing. A price above cost, up to the
monopoly price, can be sustained iff `1 - 1 / n ≤ δ`, whichever price it is. Grim trigger already
does as well as any pure strategies can, since competition drives profits to zero. In the Cournot
game neither is true: impatient firms can collude in part, and harsher punishments than grim trigger
help. Prices that differ between firms or change over time are not covered.

## Definitions

* `marketProfit`: the profit of a firm that serves the whole market.
* `bertrandGame`: the game.
* `commonPrice`: every firm names the same price.

## Theorems

* `marketProfit_le`: market profit rises with the price up to the monopoly price.
* `common_payoff`: firms with a common price share the market.
* `undercut_payoff`: a firm that undercuts takes the whole market.
* `overprice_payoff`: a firm that asks for more sells nothing.
* `deviation_payoff_le`: no departure earns more than the whole market.
* `cost_isNash`: pricing at cost is a Nash equilibrium.
* `cost_payoff`: a firm that prices at cost earns exactly zero.
* `bertrand_grimTrigger`: grim trigger sustains the price for patient firms.
* `bertrand_necessary`: no strategies sustain it for less patient ones.
* `bertrand_sustainable_iff`: the exact threshold.

## References

* Jean Tirole (1988), *The Theory of Industrial Organization*, Ch. 5 and 6.
-/

@[expose] public section

namespace Leancollusion

open Filter MathEconLib.GameTheory

variable {n : ℕ} {a b k δ P : ℝ}

/-- The profit of a firm that serves the whole market at price `p`. -/
noncomputable def marketProfit (a b k p : ℝ) : ℝ := (p - k) * (max 0 (a - p) / b)

open Classical in
/-- Firms name prices, and the cheapest ones share the market equally. -/
noncomputable def bertrandGame (n : ℕ) (a b k : ℝ) : StrategicGame (Fin n) (fun _ => ℝ) ℝ where
  payoff i p := if ∀ j, p i ≤ p j then
    marketProfit a b k (p i) / (Finset.univ.filter fun j => p j = p i).card else 0

/-- Every firm names the price `P`. -/
def commonPrice (n : ℕ) (P : ℝ) : Fin n → ℝ := fun _ => P

/-- Up to the monopoly price, market profit rises with the price. -/
theorem marketProfit_le (hb : 0 < b) (hk : k < a) {x : ℝ} (hx : x ≤ P) (hP : P ≤ (a + k) / 2) :
    marketProfit a b k x ≤ marketProfit a b k P := by
  rw [marketProfit, marketProfit, max_eq_right (by linarith), max_eq_right (by linarith),
    ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hb.le
  linarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ a + k - P - x)]

/-- Firms that name the same price share the market. -/
theorem common_payoff (i : Fin n) :
    (bertrandGame n a b k).payoff i (commonPrice n P) = marketProfit a b k P / n := by
  classical
  have hcard : (Finset.univ.filter fun j => commonPrice n P j = commonPrice n P i).card = n := by
    rw [Finset.filter_true_of_mem (p := fun j => commonPrice n P j = commonPrice n P i)
      fun _ _ => rfl, Finset.card_univ, Fintype.card_fin]
  refine (ite_eq_left fun _ => le_rfl).trans ?_
  change marketProfit a b k P / _ = _
  congr 2

/-- A firm that undercuts a common price takes the whole market. -/
theorem undercut_payoff (i : Fin n) {x : ℝ} (hx : x < P) :
    (bertrandGame n a b k).payoff i (Function.update (commonPrice n P) i x) =
      marketProfit a b k x := by
  classical
  have hval : ∀ j, j ≠ i → Function.update (commonPrice n P) i x j = P :=
    fun j hj => Function.update_of_ne hj _ _
  have hlow : ∀ j, Function.update (commonPrice n P) i x i ≤
      Function.update (commonPrice n P) i x j := by
    intro j
    by_cases hj : j = i
    · rw [hj]
    · rw [Function.update_self, hval j hj]
      exact hx.le
  have hcard : (Finset.univ.filter fun j => Function.update (commonPrice n P) i x j =
      Function.update (commonPrice n P) i x i).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨i, Finset.ext fun j => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton, Function.update_self]
    refine ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, by rw [h, Function.update_self]⟩⟩
    by_contra hj
    rw [hval j hj] at h
    exact hx.ne' h.2
  refine (ite_eq_left hlow).trans ?_
  rw [Function.update_self]
  rw [Function.update_self] at hcard
  convert div_one _ using 2
  exact_mod_cast (by convert hcard : _ = 1)

/-- A firm that names more than its rivals sells nothing. -/
theorem overprice_payoff (hn : 2 ≤ n) (i : Fin n) {x : ℝ} (hx : P < x) :
    (bertrandGame n a b k).payoff i (Function.update (commonPrice n P) i x) = 0 := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  refine ite_eq_right fun h => ?_
  have hij := h j
  rw [Function.update_self, Function.update_of_ne hj] at hij
  exact not_lt.mpr hij hx

/-- From a common price between cost and the monopoly price, no departure earns more than the whole
market does. -/
theorem deviation_payoff_le (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hkP : k ≤ P)
    (hP : P ≤ (a + k) / 2) (i : Fin n) (x : ℝ) :
    (bertrandGame n a b k).payoff i (Function.update (commonPrice n P) i x) ≤
      marketProfit a b k P := by
  have h0 : 0 ≤ marketProfit a b k P :=
    mul_nonneg (sub_nonneg.mpr hkP) (div_nonneg (le_max_left _ _) hb.le)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases lt_trichotomy x P with hx | rfl | hx
  · rw [undercut_payoff i hx]
    exact marketProfit_le hb hk hx.le hP
  · have hself : Function.update (commonPrice n x) i x = commonPrice n x :=
      Function.update_eq_self i (commonPrice n x)
    rw [hself, common_payoff]
    exact div_le_self h0 hn'
  · rw [overprice_payoff hn i hx]
    exact h0

/-- Pricing at cost is a Nash equilibrium. -/
theorem cost_isNash (hb : 0 < b) (hn : 2 ≤ n) :
    (bertrandGame n a b k).IsNash (commonPrice n k) := by
  rw [StrategicGame.isNash_iff]
  intro i x
  have hzero : marketProfit a b k k = 0 := by rw [marketProfit, sub_self, zero_mul]
  rw [common_payoff, hzero, zero_div]
  rcases lt_trichotomy x k with hx | rfl | hx
  · rw [undercut_payoff i hx]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (le_max_left _ _) hb.le)
  · rw [show Function.update (commonPrice n x) i x = commonPrice n x from
      Function.update_eq_self i (commonPrice n x), common_payoff, hzero, zero_div]
  · rw [overprice_payoff hn i hx]

/-- A firm that prices at cost earns exactly zero, whatever its rivals do. -/
theorem cost_payoff (p : Fin n → ℝ) (i : Fin n) (hi : p i = k) :
    (bertrandGame n a b k).payoff i p = 0 := by
  classical
  change (if ∀ j, p i ≤ p j then marketProfit a b k (p i) / _ else 0) = 0
  rw [hi, marketProfit, sub_self, zero_mul, zero_div, ite_self]

/-- Patient firms sustain any common price between cost and the monopoly price by grim trigger. -/
theorem bertrand_grimTrigger (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hkP : k ≤ P)
    (hP : P ≤ (a + k) / 2) (hδ : 1 - 1 / (n : ℝ) ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect (bertrandGame n a b k) δ
      (grimTrigger (commonPrice n P) (commonPrice n k)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hδ0 : 0 ≤ δ := le_trans (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hn')) hδ
  have h0 : 0 ≤ marketProfit a b k P :=
    mul_nonneg (sub_nonneg.mpr hkP) (div_nonneg (le_max_left _ _) hb.le)
  refine grimTrigger_isSubgamePerfect _ hδ0 hδ1 (cost_isNash hb hn) fun i x => ?_
  rw [cost_payoff (k := k) (commonPrice n k) i rfl, mul_zero, add_zero, common_payoff]
  have h1 := mul_le_mul_of_nonneg_left (deviation_payoff_le hb hk hn hkP hP i x)
    (sub_nonneg.mpr hδ1.le)
  have h2 := mul_le_mul_of_nonneg_right (by linarith : 1 - δ ≤ 1 / (n : ℝ)) h0
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := by ring

/-- Less patient firms cannot sustain any common price above cost at which there is demand, with any
pure strategies. -/
theorem bertrand_necessary (hb : 0 < b) (hn : 0 < n) (hkP : k < P) (hP : P < a)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => ℝ) i}
    (hσ : IsSubgamePerfect (bertrandGame n a b k) δ σ)
    (hplay : ∀ t, play σ [] t = commonPrice n P) :
    1 - 1 / (n : ℝ) ≤ δ := by
  let i : Fin n := ⟨0, hn⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 0 < marketProfit a b k P := by
    rw [marketProfit, max_eq_right (by linarith)]
    exact mul_pos (by linarith) (div_pos (by linarith) hb)
  -- Pricing at cost forever guarantees zero.
  have hsec : ∀ h, ((0 : ℝ) : EReal) ≤ value (bertrandGame n a b k) δ σ h i :=
    le_value_of_secure hδ0 hδ1 hσ (x := k) fun p hp => (cost_payoff p i hp).ge
  -- Undercutting by a little earns almost the whole market.
  have hunder : ∀ x < P, (1 - δ) * marketProfit a b k x ≤ marketProfit a b k P / n := by
    intro x hx
    have hle := oneShot_le_value _ hδ0 hσ hsec [] x
    have hstart : (fun j => σ j []) = commonPrice n P := hplay 0
    rw [hstart, undercut_payoff i hx, value_of_constant hδ0 hδ1 hplay, common_payoff, mul_zero,
      add_zero] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hcont : Continuous fun x : ℝ => (1 - δ) * marketProfit a b k x := by
    unfold marketProfit
    fun_prop
  have hlim := le_of_tendsto ((hcont.tendsto P).mono_left (nhdsWithin_le_nhds (s := Set.Iio P)))
    (eventually_nhdsWithin_of_forall hunder)
  rw [div_eq_mul_one_div, mul_comm (marketProfit a b k P)] at hlim
  linarith [le_of_mul_le_mul_right hlim hM]

/-- **Theorem 16:** a common price above cost, up to the monopoly price, can be sustained in a
subgame-perfect equilibrium iff `1 - 1 / n ≤ δ`. (Tirole 1988, Ch. 6.) -/
theorem bertrand_sustainable_iff (hb : 0 < b) (hn : 2 ≤ n) (hkP : k < P)
    (hP : P ≤ (a + k) / 2) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => ℝ) i,
      IsSubgamePerfect (bertrandGame n a b k) δ σ ∧ ∀ t, play σ [] t = commonPrice n P) ↔
        1 - 1 / (n : ℝ) ≤ δ :=
  ⟨fun ⟨_, hσ, hplay⟩ => bertrand_necessary hb (by omega) hkP (by linarith) hδ0 hδ1 hσ hplay,
    fun h => ⟨_, bertrand_grimTrigger hb (by linarith) hn hkP.le hP h hδ1,
      fun t => play_grimTrigger _ _ t⟩⟩

end Leancollusion

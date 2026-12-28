/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import MathEconLib.GameTheory.Strategic.Existence
import Mathlib.Tactic
public import Leancollusion.QualityShares
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Theorem 44: an equilibrium exists when firms differ in quality

In the market of the regulator simulations, some Nash equilibrium has buyers, whatever the qualities
of the firms. The proof uses MathEconLib's theorem on games with continuous payoffs, compact and
convex sets of actions, and payoffs that are quasiconcave in a player's own action.

That theorem alone could give an equilibrium in which nobody buys. So it is applied to a game in
which a firm counts its rivals' prices only up to a total of `(n - 1) * a`. Then every firm can
always earn something, and in equilibrium the cap turns out not to matter.

That there is only one equilibrium with buyers is only shown for equal qualities.

## Definitions

* `cappedGame`: the game with prices from `k` to `n * a` and the cap on rivals' prices.

## Theorems

* `quasiconcaveOn_payoff`: what a firm earns is quasiconcave in its price.
* `best_price_bounds`: where a best price lies, and that its slope is zero.
* `exists_quality_isNash`: an equilibrium with buyers exists.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {n : ℕ} {w : Fin n → ℝ} {a k γ c B : ℝ}

/-- What a firm earns is quasiconcave in its price, for prices of at least cost. -/
theorem quasiconcaveOn_payoff (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (M : ℝ) :
    QuasiconcaveOn ℝ (Set.Icc k M) fun x : ℝ =>
      (x - k) * (x ^ (-γ) / (x ^ (-γ) + c)) * max 0 (a - (x + B) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hzero : ∀ x, n * a - B ≤ x → max 0 (a - (x + B) / n) = 0 := fun x hx =>
    max_eq_left (by rw [sub_nonpos, le_div_iff₀ hn0]; linarith)
  have hprofit : ∀ x, x < n * a - B →
      (x - k) * (x ^ (-γ) / (x ^ (-γ) + c)) * max 0 (a - (x + B) / n) =
        departureProfit n γ a k c B x := fun x hx => by
    rw [departureProfit, max_eq_right]
    rw [sub_nonneg, div_le_iff₀ hn0]
    linarith
  have hnonneg : ∀ x, k ≤ x →
      0 ≤ (x - k) * (x ^ (-γ) / (x ^ (-γ) + c)) * max 0 (a - (x + B) / n) := fun x hx => by
    have := Real.rpow_pos_of_pos (hk.trans_le hx) (-γ)
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 hx) (by positivity)) (le_max_left _ _)
  intro r
  refine Set.OrdConnected.convex ⟨?_⟩
  rintro x ⟨hx, hrx⟩ y ⟨hy, hry⟩ z ⟨hxz, hzy⟩
  refine ⟨⟨hx.1.trans hxz, hzy.trans hy.2⟩, ?_⟩
  beta_reduce at hrx hry ⊢
  rcases hx.1.eq_or_lt with rfl | hkx
  · rw [sub_self, zero_mul, zero_mul] at hrx
    exact hrx.trans (hnonneg z hxz)
  rcases le_or_gt (n * a - B) y with hyA | hyA
  · rw [hzero y hyA, mul_zero] at hry
    exact hry.trans (hnonneg z (hx.1.trans hxz))
  have hzA := hzy.trans_lt hyA
  rw [hprofit x (hxz.trans_lt hzA)] at hrx
  rw [hprofit y hyA] at hry
  rw [hprofit z hzA]
  rcases le_total 0 (departureSlope n γ a k c B z) with h | h
  · exact hrx.trans (departureProfit_le_of_slope_nonneg hn hk hγ hc hkx hxz hzA h)
  · exact hry.trans (departureProfit_le_of_slope_nonpos hn hk hγ hc (hkx.trans_le hxz) hzy hyA h)

/-- If a price is best among those from `k` to `n * a`, it is above cost, its slope is zero, and it
is at most halfway from cost to the price at which demand is gone. -/
theorem best_price_bounds (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hB0 : 0 ≤ B)
    (hB : k < n * a - B) {P : ℝ} (hP : P ∈ Set.Icc k (n * a))
    (hbest : ∀ x ∈ Set.Icc k (n * a),
      (x - k) * (x ^ (-γ) / (x ^ (-γ) + c)) * max 0 (a - (x + B) / n) ≤
        (P - k) * (P ^ (-γ) / (P ^ (-γ) + c)) * max 0 (a - (P + B) / n)) :
    k < P ∧ 2 * P ≤ n * a - B + k ∧ departureSlope n γ a k c B P = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hdem : ∀ x : ℝ, x < n * a - B → 0 < a - (x + B) / n := by
    intro x hx
    rw [sub_pos, div_lt_iff₀ hn0]
    linarith
  have hP0 : 0 < P := hk.trans_le hP.1
  have hs := Real.rpow_pos_of_pos hP0 (-γ)
  -- Some price earns something, so the best one does.
  have hpos : 0 < (P - k) * (P ^ (-γ) / (P ^ (-γ) + c)) * max 0 (a - (P + B) / n) := by
    refine lt_of_lt_of_le ?_ (hbest ((k + (n * a - B)) / 2) ⟨by linarith, by linarith⟩)
    have := Real.rpow_pos_of_pos (show 0 < (k + (n * a - B)) / 2 by linarith) (-γ)
    exact mul_pos (mul_pos (by linarith) (by positivity))
      (lt_max_of_lt_right (hdem _ (by linarith)))
  have hkP : k < P := by
    refine hP.1.lt_of_ne fun h => hpos.ne ?_
    rw [← h, sub_self, zero_mul, zero_mul]
  have hPA : P < n * a - B := by
    refine not_le.1 fun h => hpos.ne ?_
    rw [max_eq_left, mul_zero]
    rw [sub_nonpos, le_div_iff₀ hn0]
    linarith
  have hslope : departureSlope n γ a k c B P = 0 := by
    refine (forall_le_departureProfit_iff hn hk hγ hc hkP hPA).1 fun x => ?_
    rw [max_eq_right (hdem P hPA).le] at hbest hpos
    have hsx := Real.rpow_pos_of_pos x.2 (-γ)
    rcases lt_or_ge x.val k with hx | hx
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity)) (le_max_left _ _)).trans hpos.le
    · rcases le_or_gt x.val (n * a) with hx' | hx'
      · exact hbest x ⟨hx, hx'⟩
      · rw [max_eq_left, mul_zero]
        · exact hpos.le
        · rw [sub_nonpos, le_div_iff₀ hn0]
          linarith
  refine ⟨hkP, ?_, hslope⟩
  have h1 : 1 / (n * a - B - P) ≤ 1 / (P - k) := by
    have : 0 ≤ γ * (c / (P ^ (-γ) + c)) / P := by positivity
    rw [departureSlope] at hslope
    linarith
  linarith [(one_div_le_one_div (sub_pos.2 hPA) (sub_pos.2 hkP)).1 h1]

/-- Prices are from `k` to `n * a`, and a firm counts its rivals' prices only up to a total of
`(n - 1) * a`. -/
noncomputable def cappedGame (n : ℕ) (w : Fin n → ℝ) (γ a k : ℝ) :
    StrategicGame (Fin n) (fun _ => Set.Icc k (n * a)) ℝ where
  payoff i p := ((p i).val - k) * ((p i).val ^ (-γ) / ((p i).val ^ (-γ) +
    (∑ j ∈ Finset.univ.erase i, w j * (p j).val ^ (-γ)) / w i)) *
      max 0 (a - ((p i).val + min (∑ j ∈ Finset.univ.erase i, (p j).val) (((n : ℝ) - 1) * a)) / n)

/-- **Theorem 44:** whatever the qualities of the firms, some Nash equilibrium has buyers. -/
theorem exists_quality_isNash (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hka : k < a)
    (hw : ∀ i, 0 < w i) :
    ∃ p : Fin n → {p : ℝ // 0 < p},
      ∑ j, (p j).val < n * a ∧ (qualityGame n w γ a k).IsNash p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := hk.trans hka
  have hkna : k ≤ n * a := hka.le.trans (le_mul_of_one_le_left ha.le hn1)
  have hc : ∀ (p : Fin n → Set.Icc k (n * a)) (i : Fin n),
      0 ≤ (∑ j ∈ Finset.univ.erase i, w j * (p j).val ^ (-γ)) / w i := fun p i =>
    div_nonneg (Finset.sum_nonneg fun j _ =>
      (mul_pos (hw j) (Real.rpow_pos_of_pos (hk.trans_le (p j).2.1) _)).le) (hw i).le
  have hupdate : ∀ (p : Fin n → Set.Icc k (n * a)) (i : Fin n) (x : Set.Icc k (n * a)),
      (cappedGame n w γ a k).payoff i (Function.update p i x) =
        (x.val - k) * (x.val ^ (-γ) / (x.val ^ (-γ) +
          (∑ j ∈ Finset.univ.erase i, w j * (p j).val ^ (-γ)) / w i)) *
            max 0 (a - (x.val + min (∑ j ∈ Finset.univ.erase i, (p j).val)
              (((n : ℝ) - 1) * a)) / n) := by
    intro p i x
    have hsum : ∀ f : Fin n → Set.Icc k (n * a) → ℝ,
        ∑ j ∈ Finset.univ.erase i, f j (Function.update p i x j) =
          ∑ j ∈ Finset.univ.erase i, f j (p j) := fun f =>
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    change ((Function.update p i x i).val - k) * _ * _ = _
    rw [hsum fun j p => w j * p.val ^ (-γ), hsum fun _ p => p.val, Function.update_self]
  have hne : Nonempty (Set.Icc k (n * a)) := ⟨⟨k, le_rfl, hkna⟩⟩
  have hcont : (cappedGame n w γ a k).Continuous := by
    refine ⟨fun i => ?_⟩
    have hpow : ∀ j, Continuous fun p : Fin n → Set.Icc k (n * a) => (p j).val ^ (-γ) := fun j =>
      (continuous_subtype_val.comp (continuous_apply j)).rpow_const
        fun p => .inl (hk.trans_le (p j).2.1).ne'
    have hval : ∀ j, Continuous fun p : Fin n → Set.Icc k (n * a) => (p j).val := fun j =>
      continuous_subtype_val.comp (continuous_apply j)
    have hC : Continuous fun p : Fin n → Set.Icc k (n * a) =>
        (∑ j ∈ Finset.univ.erase i, w j * (p j).val ^ (-γ)) / w i :=
      (continuous_finsetSum _ fun j _ => (hpow j).const_mul _).div_const _
    have hB : Continuous fun p : Fin n → Set.Icc k (n * a) =>
        ∑ j ∈ Finset.univ.erase i, (p j).val := continuous_finsetSum _ fun j _ => hval j
    refine (((hval i).sub continuous_const).mul ((hpow i).div ((hpow i).add hC) fun p => ?_)).mul
      (continuous_const.max (continuous_const.sub
        (((hval i).add (hB.min continuous_const)).div_const _)))
    exact (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hk.trans_le (p i).2.1) _) (hc p i)).ne'
  obtain ⟨p, hp⟩ := (cappedGame n w γ a k).exists_isNash_of_quasiconcaveOn
    (E := fun _ => ℝ) (k := fun _ => Set.Icc k (n * a)) (fun _ => Homeomorph.refl _)
    (fun _ => convex_Icc _ _) fun p i => by
      have h := quasiconcaveOn_payoff (B := min (∑ j ∈ Finset.univ.erase i, (p j).val)
        (((n : ℝ) - 1) * a)) (a := a) hn hk hγ (hc p i) (n * a)
      intro r
      convert h r using 1
      ext x
      refine and_congr_right fun hx => ?_
      rw [show x = (⟨x, hx⟩ : Set.Icc k (n * a)).val from rfl,
        Subtype.val_injective.extend_apply]
      exact iff_of_eq (congrArg _ (hupdate p i ⟨x, hx⟩))
  rw [StrategicGame.isNash_iff] at hp
  have hB0 : ∀ i, 0 ≤ ∑ j ∈ Finset.univ.erase i, (p j).val := fun i =>
    Finset.sum_nonneg fun j _ => hk.le.trans (p j).2.1
  have hbest := fun i => best_price_bounds hn hk hγ (hc p i)
    (B := min (∑ j ∈ Finset.univ.erase i, (p j).val) (((n : ℝ) - 1) * a))
    (le_min (hB0 i) (mul_nonneg (sub_nonneg.2 hn1) ha.le))
    (by linarith [min_le_right (∑ j ∈ Finset.univ.erase i, (p j).val) (((n : ℝ) - 1) * a)])
    (p i).2 fun x hx => by
      have h := hp i ⟨x, hx⟩
      rwa [hupdate] at h
  -- The cap does not matter: otherwise some rival would charge more than `a`.
  have hcap : ∀ i, ∑ j ∈ Finset.univ.erase i, (p j).val ≤ ((n : ℝ) - 1) * a := by
    intro i
    by_contra hlt
    have hlt := not_le.1 hlt
    obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ.erase i, a < (p j).val := by
      refine Finset.exists_lt_of_sum_lt (f := fun _ => a) ?_
      rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    have h := (hbest j).2.1
    have hi := Finset.add_sum_erase _ (fun j => (p j).val) (Finset.mem_univ i)
    have hj' := Finset.add_sum_erase _ (fun j => (p j).val) (Finset.mem_univ j)
    rcases min_choice (∑ l ∈ Finset.univ.erase j, (p l).val) (((n : ℝ) - 1) * a) with hm | hm <;>
      rw [hm] at h <;> linarith [(hbest i).1]
  have hslope := fun i => (hbest i).2.2
  simp only [min_eq_left (hcap _)] at hslope
  have hdem : ∑ j, (p j).val < n * a := by
    have h := (hbest ⟨0, hn⟩).2.1
    rw [min_eq_left (hcap _)] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    linarith [(hbest ⟨0, hn⟩).1]
  refine ⟨fun i => ⟨(p i).val, hk.trans_le (p i).2.1⟩, hdem, ?_⟩
  exact (quality_isNash_iff hn hk hγ hw _ (fun i => (hbest i).1) hdem).2 hslope

end Leancollusion

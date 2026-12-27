/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.CredibleThreats
import Mathlib.Tactic

/-!
# Theorem 19 for three and four firms

With credible threats three firms need `127 / 500 ≤ δ`, and not just the limit of `1 / 4`, and four
firms need `3601 / 10000 ≤ δ`, and not just `9 / 25`. By Theorem 9 they can share the monopoly
output from `32 / 125` and `361 / 1000` up. So both thresholds are known to within one percent.

It is not enough to look at the first period of a punishment. There the rivals may be able to afford
to flood the market, if collusion follows. But a cheater that is held to nearly nothing must also
have little to gain in the second period, so the rivals must nearly flood the market again. By then
collusion is too far away to repay them.

## Theorems

* `profit_le_of_small_gain`: a bound on total profit from what a cheater could earn.
* `two_periods_ahead`: an inequality that any credible punishment satisfies.
* `three_firms_arithmetic`: for three firms it has no solution below `127 / 500`.
* `three_firms_bound`: three firms need `127 / 500 ≤ δ`.
* `four_firms_arithmetic`: for four firms it has no solution below `3601 / 10000`.
* `four_firms_bound`: four firms need `3601 / 10000 ≤ δ`.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- If total output `x` is at least `1 - t`, total profit is at most a quadratic in `t`. The bound
is sharpest at `t = κ`. -/
theorem profit_le_of_small_gain {t x β κ : ℝ} (hx : 1 - x ≤ t) (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 2) (hβ : β * (2 * κ) = 1 - 2 * κ) : x * (1 - x) ≤ κ / 2 + β * t ^ 2 := by
  have hκ2 : 0 < 2 * κ := by linarith
  have hβ0 : 0 ≤ β * (2 * κ) := by linarith
  have hβ1 : 0 ≤ β := nonneg_of_mul_nonneg_left hβ0 hκ2
  have hid : 2 * κ * (κ / 2 + β * t ^ 2) = κ ^ 2 + (1 - 2 * κ) * t ^ 2 := by
    rw [← hβ]
    ring
  refine le_of_mul_le_mul_left ?_ hκ2
  rw [hid]
  rcases le_total t (1 / 2) with h | h
  · have h1 : x * (1 - x) ≤ t - t ^ 2 := by nlinarith only [hx, h]
    linarith [mul_le_mul_of_nonneg_left h1 hκ2.le, sq_nonneg (t - κ)]
  · have h1 : x * (1 - x) ≤ 1 / 4 := by linarith [sq_nonneg (x - 1 / 2)]
    have h2 : 1 / 4 ≤ t ^ 2 := by nlinarith only [h]
    linarith [mul_le_mul_of_nonneg_left h1 hκ2.le, sq_nonneg (κ - 1 / 2),
      mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - 2 * κ)]

/-- Let `l` and `z` be the outputs of the cheater and of its rivals in the first period of a harsh
punishment. Looking two periods ahead bounds what the rivals would gain by switching to `y`. -/
theorem two_periods_ahead (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) {c : ℝ}
    (hc : 1 / (4 * n) < (1 - δ) * ((n + 1) ^ 2 / (16 * n ^ 2)) + δ * c) :
    ∃ l z : ℝ, 0 ≤ l ∧ (∀ y, 0 ≤ y → y * (1 - z - y) < c) ∧
      ∀ β κ y : ℝ, 0 < κ → κ ≤ 1 / 2 → β * (2 * κ) = 1 - 2 * κ → 0 ≤ β → 0 ≤ y →
        (1 - δ) * (y * ((n - 1) * (1 - l) - (n - 2) * z - (n - 1) * y) + (l + z) * (l + z - 1) -
          4 * β * (l * (l + z - 1))) ≤ δ * (1 - δ) * (κ / 2) + 4 * β * c + δ ^ 2 / 4 := by
  have hδ' : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hn1 : (0 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨v, hv0, P, hA0, hA, hh, htotal⟩ := exists_harsh_path hb hk hn hδ0 hδ1 hσ hplay hc
  have hδv := mul_nonneg hδ0.le hv0
  refine ⟨P.l 0, (n - 1) * P.h 0, P.l_nonneg 0, hh, fun β κ y hκ hκ' hβ hβ0 hy => ?_⟩
  -- The cheater has little to gain next period either, which limits total profit then.
  obtain ⟨t, htz, hgain⟩ : ∃ t, 1 - (P.l 1 + (n - 1) * P.h 1) ≤ t ∧
      (1 - δ) * (P.l 0 * (1 - (P.l 0 + (n - 1) * P.h 0))) + δ * ((1 - δ) * (t ^ 2 / 4)) ≤ c := by
    refine ⟨max 0 (1 - (n - 1) * P.h 1), le_max_of_le_right (by linarith [P.l_nonneg 1]), ?_⟩
    have h1 := P.A_eq 0
    have h2 := mul_le_mul_of_nonneg_left (P.A_dev 1 (max 0 (1 - (n - 1) * P.h 1) / 2)
      (div_nonneg (le_max_left _ _) two_pos.le)) hδ0.le
    have h3 := mul_nonneg hδ0.le hδv
    rcases max_cases 0 (1 - (n - 1) * P.h 1) with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0] at h2 ⊢ <;> linarith
  have h1 := mul_le_mul_of_nonneg_left (P.B_dev 0 y hy) hn1
  have h2 := P.total_eq 0
  have h3 := congrArg (δ * ·) (P.total_eq 1)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htotal 2) hδ0.le) hδ0.le
  have h5 := mul_le_mul_of_nonneg_left (profit_le_of_small_gain htz hκ hκ' hβ)
    (mul_nonneg hδ0.le hδ')
  have h6 := mul_le_mul_of_nonneg_left hgain (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hβ0)
  have h7 := mul_nonneg hn1 hδv
  linarith

/-- The inequality that three firms would have to satisfy has no solution. -/
theorem three_firms_arithmetic {l z : ℝ} (hl0 : 0 ≤ l) (hz : 4577 / 5000 < z) (hδ : 1 / 4 ≤ δ)
    (hδ' : δ < 127 / 500)
    (hcombine : ∀ β κ y : ℝ, 0 < κ → κ ≤ 1 / 2 → β * (2 * κ) = 1 - 2 * κ → 0 ≤ β → 0 ≤ y →
      (1 - δ) * (y * (2 * (1 - l) - z - 2 * y) + (l + z) * (l + z - 1) -
        4 * β * (l * (l + z - 1))) ≤
          δ * (1 - δ) * (κ / 2) + 4 * β * (178929 / 100000000) + δ ^ 2 / 4) : False := by
  have hδe : δ * (1 - δ) ≤ 1895 / 10000 := by nlinarith only [hδ, hδ']
  have hδs : δ ^ 2 / 4 ≤ 1613 / 100000 := by nlinarith only [hδ, hδ']
  have hfinal : ∀ G K : ℝ, (1 - δ) * G ≤ K → K < 746 / 1000 * G → 0 < G → False := by
    intro G K h1 h2 hG
    linarith [mul_le_mul_of_nonneg_right (by linarith : 746 / 1000 ≤ 1 - δ) hG.le]
  obtain ⟨w, hw⟩ : ∃ w, w = z - 4577 / 5000 := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by linarith
  obtain rfl : z = 4577 / 5000 + w := by linarith
  have hw2 := sq_nonneg w
  rcases le_total (l + (4577 / 5000 + w) / 2) 1 with hY | hY
  · have hY0 : 0 ≤ (1 - l - (4577 / 5000 + w) / 2) / 2 := by linarith
    rcases le_total l (1 / 10) with h1 | h1
    · have ha := mul_nonneg hl0 (sub_nonneg.mpr h1)
      have hb := mul_nonneg hw0 (sub_nonneg.mpr h1)
      exact hfinal _ (1895 / 10000 * (1 / 10) + 6 * (178929 / 100000000) + 1613 / 100000)
        ((hcombine (3 / 2) (1 / 5) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hY0).trans (by linarith)) (by linarith) (by linarith)
    · have ha := mul_nonneg (sub_nonneg.mpr h1) hw0
      have hb := sq_nonneg (l - 1 / 10)
      exact hfinal _ (1895 / 10000 * (1 / 4) + 1613 / 100000)
        ((hcombine 0 (1 / 2) _ (by norm_num) (by norm_num) (by norm_num) le_rfl
          hY0).trans (by linarith)) (by linarith) (by linarith)
  · have hs : 7 / 5 ≤ l + (4577 / 5000 + w) := by linarith
    have ha := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs)
    exact hfinal _ (1895 / 10000 * (1 / 4) + 1613 / 100000)
      ((hcombine 0 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) le_rfl
        le_rfl).trans (by linarith)) (by linarith) (by linarith)

/-- **Theorem 19, three firms:** three firms need `127 / 500 ≤ δ` to share the monopoly output in a
subgame-perfect equilibrium. -/
theorem three_firms_bound (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin 3, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game 3 a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile 3 a b k hb hk.le) : 127 / 500 ≤ δ := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hlim := leastDiscount_le_of_isRepeatedNash hb hk three_pos hδ0 hδ1 hσ.isRepeatedNash hplay
  norm_num [leastDiscount] at hlim
  obtain ⟨l, z, hl0, hh, hbound⟩ := two_periods_ahead (c := 178929 / 100000000) hb hk (by norm_num)
    (by linarith) hδ1 hσ hplay (by push_cast; linarith)
  refine three_firms_arithmetic (z := z) hl0 ?_ hlim hlt fun β κ y h1 h2 h3 h4 h5 => ?_
  · by_contra hz
    have := hh ((1 - z) / 2) (by linarith)
    nlinarith only [this, hz]
  · have := hbound β κ y h1 h2 h3 h4 h5
    push_cast at this
    linarith

/-- The inequality that four firms would have to satisfy has no solution. -/
theorem four_firms_arithmetic {l z : ℝ} (hl0 : 0 ≤ l) (hz : 93 / 94 < z) (hδ : 9 / 25 ≤ δ)
    (hδ' : δ < 3601 / 10000)
    (hcombine : ∀ β κ y : ℝ, 0 < κ → κ ≤ 1 / 2 → β * (2 * κ) = 1 - 2 * κ → 0 ≤ β → 0 ≤ y →
      (1 - δ) * (y * (3 * (1 - l) - 2 * z - 3 * y) + (l + z) * (l + z - 1) -
        4 * β * (l * (l + z - 1))) ≤
          δ * (1 - δ) * (κ / 2) + 4 * β * (1 / 35344) + δ ^ 2 / 4) : False := by
  have hδe : δ * (1 - δ) ≤ 2305 / 10000 := by nlinarith only [hδ, hδ']
  have hδs : δ ^ 2 / 4 ≤ 3242 / 100000 := by nlinarith only [hδ, hδ']
  have hfinal : ∀ G K : ℝ, (1 - δ) * G ≤ K → K < 6399 / 10000 * G → 0 < G → False := by
    intro G K h1 h2 hG
    linarith [mul_le_mul_of_nonneg_right (by linarith : 6399 / 10000 ≤ 1 - δ) hG.le]
  obtain ⟨w, hw⟩ : ∃ w, w = z - 93 / 94 := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by linarith
  obtain rfl : z = 93 / 94 + w := by linarith
  have hw2 := sq_nonneg w
  rcases le_total (l + 2 * (93 / 94 + w) / 3) 1 with hY | hY
  · have hY0 : 0 ≤ (1 - l - 2 * (93 / 94 + w) / 3) / 2 := by linarith
    rcases le_total l (3 / 50) with h1 | h1
    · have ha := mul_nonneg hl0 (sub_nonneg.mpr h1)
      have hb := mul_nonneg hw0 (sub_nonneg.mpr h1)
      exact hfinal _ (2305 / 10000 * (3 / 50) + 38 / 3 / 35344 + 3242 / 100000)
        ((hcombine (19 / 6) (3 / 25) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hY0).trans (by linarith)) (by linarith) (by linarith)
    · obtain ⟨v, hv⟩ : ∃ v, v = l - 3 / 50 := ⟨_, rfl⟩
      have hv0 : 0 ≤ v := by linarith
      obtain rfl : l = 3 / 50 + v := by linarith
      rcases le_total v (7 / 100) with h2 | h2
      · have ha := mul_nonneg hv0 (sub_nonneg.mpr h2)
        have hb := mul_nonneg hw0 (sub_nonneg.mpr h2)
        exact hfinal _ (2305 / 10000 * (1 / 8) + 4 / 35344 + 3242 / 100000)
          ((hcombine 1 (1 / 4) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hY0).trans (by linarith)) (by linarith) (by linarith)
      · have ha := mul_nonneg (sub_nonneg.mpr h2) hw0
        have hb := sq_nonneg (v - 7 / 100)
        exact hfinal _ (2305 / 10000 * (1 / 4) + 3242 / 100000)
          ((hcombine 0 (1 / 2) _ (by norm_num) (by norm_num) (by norm_num) le_rfl
            hY0).trans (by linarith)) (by linarith) (by linarith)
  · have hs : 13 / 10 ≤ l + (93 / 94 + w) := by linarith
    have ha := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs)
    exact hfinal _ (2305 / 10000 * (1 / 4) + 3242 / 100000)
      ((hcombine 0 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) le_rfl
        le_rfl).trans (by linarith)) (by linarith) (by linarith)

/-- **Theorem 19, four firms:** four firms need `3601 / 10000 ≤ δ` to share the monopoly output in a
subgame-perfect equilibrium. -/
theorem four_firms_bound (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin 4, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game 4 a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile 4 a b k hb hk.le) : 3601 / 10000 ≤ δ := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hlim := leastDiscount_le_of_isRepeatedNash hb hk four_pos hδ0 hδ1 hσ.isRepeatedNash hplay
  norm_num [leastDiscount] at hlim
  obtain ⟨l, z, hl0, hh, hbound⟩ := two_periods_ahead (c := 1 / 35344) hb hk (by norm_num)
    (by linarith) hδ1 hσ hplay (by push_cast; linarith)
  refine four_firms_arithmetic (z := z) hl0 ?_ hlim hlt fun β κ y h1 h2 h3 h4 h5 => ?_
  · by_contra hz
    have := hh ((1 - z) / 2) (by linarith)
    nlinarith only [this, hz]
  · have := hbound β κ y h1 h2 h3 h4 h5
    push_cast at this
    linarith

end Leancollusion

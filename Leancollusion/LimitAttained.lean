/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.CredibleThreats
public import Leancollusion.TwoFirms
import Mathlib.Tactic

/-!
# Theorem 20: only cartels of five or more reach the limit

At the limit of Theorem 6, some subgame-perfect equilibrium shares the monopoly output iff there are
at least five firms. Theorem 10 has the equilibrium, and Theorem 19 rules out two and three firms.
This file rules out four.

For four firms it is not enough to look at the first period of a punishment. There the rivals can
afford to flood the market, if collusion follows. But a cheater that is held to nearly nothing must
also have little to gain in the second period, so the rivals must nearly flood the market again. By
then collusion is too far away to repay them.

## Theorems

* `next_period_bound`: a firm's value limits what it can earn by cheating next period.
* `profit_le_of_small_gain`: a bound on total profit from what a cheater could earn.
* `four_firms_arithmetic`: the numeric inequality behind the four-firm bound.
* `four_firms_bound`: four firms need `3601 / 10000 ≤ δ`, and not just `9 / 25`.
* `limit_attained_iff`: the limit is reached iff there are at least five firms.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- Let `l` and `z` be the output of firm `i` and of its rivals after `h`, and `z'` that of its
rivals one period later, in units of `(a - k) / b`. If firm `i`'s value is below `c`, in units of
`(a - k) ^ 2 / b`, it cannot earn much by any choice `y` one period later. -/
theorem next_period_bound (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ) (i : Fin n)
    {h g : History fun _ : Fin n => {q : ℝ // 0 ≤ q}} (hg : g = (fun j => σ j h) :: h)
    {l z z' y c : ℝ} (hy : 0 ≤ y) (hl : l = (σ i h).val * b / (a - k))
    (hz : z = (totalOutput σ h - (σ i h).val) * b / (a - k))
    (hz' : z' = (totalOutput σ g - (σ i g).val) * b / (a - k))
    (hc : value (game n a b k) δ σ h i < ((a - k) ^ 2 / b * c : ℝ)) :
    (1 - δ) * (l * (1 - (l + z))) + δ * ((1 - δ) * (y * (1 - z' - y))) < c := by
  have hm : 0 < a - k := sub_pos.mpr hk
  have hm' := hm.ne'
  have hu : 0 < (a - k) ^ 2 / b := by positivity
  obtain ⟨w, hw⟩ := exists_real_value hb hδ0 hδ1 hσ g i
  have hdev := oneShot_le_value _ hδ0 hσ (fun h => value_nonneg hδ0 hδ1 hσ h i) g
    (scaled a b k hb hk.le y hy)
  rw [hw, mul_zero, add_zero] at hdev
  have hdev := EReal.coe_le_coe_iff.mp hdev
  rw [value_succ _ hδ0 σ h i (hg ▸ hw)] at hc
  have hc := EReal.coe_lt_coe_iff.mp hc
  have h1 : (game n a b k).payoff i (Function.update (fun j => σ j g) i
      (scaled a b k hb hk.le y hy)) = (a - k) ^ 2 / b * (y * (1 - z' - y)) := by
    rw [game_payoff_update, profit_update, hz']
    change y * ((a - k) / b) * (a - b * (totalOutput σ g - (σ i g).val + y * ((a - k) / b)) - k) = _
    field_simp
    ring
  have h2 : (game n a b k).payoff i (fun j => σ j h) =
      (a - k) ^ 2 / b * (l * (1 - (l + z))) := by
    change (σ i h).val * (a - b * totalOutput σ h - k) = _
    rw [hl, hz]
    field_simp
    ring
  rw [h1] at hdev
  rw [h2] at hc
  refine lt_of_mul_lt_mul_left ?_ hu.le
  linarith [mul_le_mul_of_nonneg_left hdev hδ0]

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

/-- The inequality that four firms would have to satisfy has no solution. -/
theorem four_firms_arithmetic {l z : ℝ} (hl0 : 0 ≤ l) (hz : 93 / 94 < z) (hδ : 9 / 25 ≤ δ)
    (hδ' : δ < 3601 / 10000)
    (hcombine : ∀ β κ y : ℝ, 0 < κ → κ ≤ 1 / 2 → β * (2 * κ) = 1 - 2 * κ → 0 ≤ β → 0 ≤ y →
      (1 - δ) * (y * (3 * (1 - l) - 2 * z - 3 * y) + (l + z) * (l + z - 1) -
        4 * β * (l * (l + z - 1))) ≤
          δ * (1 - δ) * (κ / 2) + 4 * β / 35344 + δ ^ 2 / 4) : False := by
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

/-- Four firms need `3601 / 10000 ≤ δ` to share the monopoly output in a subgame-perfect
equilibrium. -/
theorem four_firms_bound (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin 4, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game 4 a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile 4 a b k hb hk.le) : 3601 / 10000 ≤ δ := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hlim := leastDiscount_le_of_isRepeatedNash hb hk four_pos hδ0 hδ1 hσ.isRepeatedNash hplay
  norm_num [leastDiscount] at hlim
  have hm : 0 < a - k := sub_pos.mpr hk
  obtain ⟨h, hval, hh⟩ := exists_harsh_history (c := 1 / 35344) hb hk hδ0 hδ1 hσ 0
    (threat_bound hb hk (by linarith) hδ1 hσ hplay 0 (by push_cast; linarith))
  obtain ⟨g, hg⟩ : ∃ g, g = (fun j => σ j h) :: h := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (σ 0 h).val * b / (a - k) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (totalOutput σ h - (σ 0 h).val) * b / (a - k) := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' = (totalOutput σ g - (σ 0 g).val) * b / (a - k) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = totalOutput σ g * b / (a - k) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := hl ▸ div_nonneg (mul_nonneg (σ 0 h).property hb.le) hm.le
  have hzx : z' ≤ x := by
    rw [hz', hx]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_self _ (σ 0 g).property) hb.le) hm.le
  rw [← hz] at hh
  have hz94 : 93 / 94 < z := by
    by_contra hz''
    have := hh ((1 - z) / 2) (by linarith)
    nlinarith
  -- Total value, looking two periods ahead.
  have hlz : l + z = totalOutput σ h * b / (a - k) := by
    rw [hl, hz]
    ring
  have hB : ∀ w : Fin 4 → ℝ, (∀ j, value (game 4 a b k) δ σ h j = w j) → ∑ j, w j ≤
      (a - k) ^ 2 / b * ((1 - δ) * ((l + z) * (1 - (l + z))) +
        δ * ((1 - δ) * (x * (1 - x)) + δ * (1 / 4))) := by
    intro w hw
    choose w' hw' using fun j => exists_real_value hb hδ0 hδ1 hσ g j
    have hrec : ∀ j, w j = (1 - δ) * (game 4 a b k).payoff j (fun j => σ j h) + δ * w' j :=
      fun j => EReal.coe_eq_coe_iff.mp
        ((hw j).symm.trans (value_succ _ hδ0 σ h j (hg ▸ hw' j)))
    have htoday : ∑ j, (game 4 a b k).payoff j (fun j => σ j h) =
        (a - k) ^ 2 / b * ((l + z) * (1 - (l + z))) := by
      have hm' := hm.ne'
      change ∑ j, (σ j h).val * (a - b * totalOutput σ h - k) = _
      rw [← Finset.sum_mul, hlz]
      change totalOutput σ h * _ = _
      field_simp
      ring
    simp only [hrec, Finset.sum_add_distrib, ← Finset.mul_sum, htoday]
    linarith [mul_le_mul_of_nonneg_left (total_value_le hb hk hδ0 hδ1 g hx hw') hδ0]
  have hbound := fun y hy => punishers_bound (y := y) hb hk hδ0 hδ1 hσ 0 h hy hB hl hz
  push_cast at hbound
  -- The cheater has little to gain next period either, which limits total profit then.
  obtain ⟨t, htz, hgain⟩ : ∃ t, 1 - x ≤ t ∧
      (1 - δ) * (l * (1 - (l + z))) + δ * ((1 - δ) * (t ^ 2 / 4)) < 1 / 35344 := by
    refine ⟨max 0 (1 - z'), le_max_of_le_right (by linarith), ?_⟩
    have hnext := next_period_bound (y := max 0 (1 - z') / 2) hb hk hδ0 hδ1 hσ 0 hg
      (div_nonneg (le_max_left _ _) two_pos.le) hl hz hz' hval
    rcases max_cases 0 (1 - z') with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0] at hnext ⊢ <;> linarith
  -- Combine the two periods. What is left is an inequality in `l` and `z`.
  have hcombine : ∀ β κ y : ℝ, 0 < κ → κ ≤ 1 / 2 → β * (2 * κ) = 1 - 2 * κ → 0 ≤ β → 0 ≤ y →
      (1 - δ) * (y * (3 * (1 - l) - 2 * z - 3 * y) + (l + z) * (l + z - 1) -
        4 * β * (l * (l + z - 1))) ≤
          δ * (1 - δ) * (κ / 2) + 4 * β / 35344 + δ ^ 2 / 4 := by
    intro β κ y hκ hκ' hβ hβ0 hy
    have h1 := hbound y hy
    have h2 := mul_le_mul_of_nonneg_left (profit_le_of_small_gain htz hκ hκ' hβ)
      (mul_nonneg hδ0 (sub_nonneg.mpr hδ1.le))
    have h3 := mul_le_mul_of_nonneg_left hgain.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hβ0)
    norm_num at h1
    linarith
  exact four_firms_arithmetic hl0 hz94 hlim hlt hcombine

/-- **Theorem 20:** at the limit of Theorem 6 itself, some subgame-perfect equilibrium shares the
monopoly output in every period iff there are at least five firms. -/
theorem limit_attained_iff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) :
    (∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) (leastDiscount n) σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) ↔ 5 ≤ n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ leastDiscount n := sq_nonneg _
  have h1 : leastDiscount n < 1 := by
    rw [leastDiscount, div_pow, div_lt_one (by positivity)]
    nlinarith
  constructor
  · rintro ⟨σ, hσ, hplay⟩
    by_contra hlt
    have hlt := not_le.mp hlt
    interval_cases n
    · have := two_firms_bound hb hk h0 h1 hσ hplay
      norm_num [leastDiscount] at this
    · have := three_firms_bound hb hk h0 h1 hσ hplay
      norm_num [leastDiscount] at this
    · have := four_firms_bound hb hk h0 h1 hσ hplay
      norm_num [leastDiscount] at this
  · exact fun h5 => (collusion_sustainable_iff_of_five_le hb hk h5 h0 h1).2 le_rfl

end Leancollusion

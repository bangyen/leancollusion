/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PathReduction
import Mathlib.Tactic

/-!
# Theorem 19: credible threats need more patience

Theorem 17 says that two or three firms could share the monopoly output from the limit of Theorem 6
up, if they could threaten what they would not carry out. Here that is shown to matter. With
credible threats two firms need `5 / 32 ≤ δ`, and not just `1 / 9`, and three firms need
`251 / 1000 ≤ δ`, and not just `1 / 4`.

By Theorem 27 it is enough to look at punishment paths. Close to the limit, the threat must leave a
cheater with almost nothing. Then its rivals must nearly flood the market, and each of them would
rather cut back, since collusion cannot repay the loss.

Two firms can share the monopoly output from `3 / 19` up, so their threshold is known to within
about one percent. For three firms it is between `251 / 1000` and the `4 / 15` of Theorem 9.
`Leancollusion.LimitAttained` has four firms, which need a longer argument.

## Theorems

* `total_eq`: total value from today's total output and tomorrow's total value.
* `exists_harsh_path`: a punishment path that leaves the cheater little.
* `two_firms_arithmetic`: two inequalities with no solution below `5 / 32`.
* `two_firms_bound`: two firms need `5 / 32 ≤ δ`.
* `three_firms_bound`: three firms need `251 / 1000 ≤ δ`.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ v : ℝ}

/-- Total value is today's total profit and tomorrow's total value, weighted by `1 - δ` and `δ`. -/
theorem PunishmentPath.total_eq (P : PunishmentPath n δ v) (t : ℕ) :
    P.A t + (n - 1) * P.B t =
      (1 - δ) * ((P.l t + (n - 1) * P.h t) * (1 - (P.l t + (n - 1) * P.h t))) +
        δ * (P.A (t + 1) + (n - 1) * P.B (t + 1)) := by
  rw [P.A_eq t, P.B_eq t]
  ring

/-- If a worst value of `c` would not deter cheating, some punishment path leaves the cheater less
than `c`, both as its value and as what it could earn in the first period. -/
theorem exists_harsh_path (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) {c : ℝ}
    (hc : 1 / (4 * n) < (1 - δ) * ((n + 1) ^ 2 / (16 * n ^ 2)) + δ * c) :
    ∃ v, 0 ≤ v ∧ ∃ P : PunishmentPath n δ v, 0 ≤ P.A 0 ∧ P.A 0 < c ∧
      (∀ y, 0 ≤ y → y * (1 - (n - 1) * P.h 0 - y) < c) ∧
        ∀ t, P.A t + (n - 1) * P.B t ≤ 1 / 4 := by
  obtain ⟨v, hv0, hv, hpath⟩ := exists_punishmentPath hb hk hn hδ0.le hδ1 hσ hplay
  have hvc : v < c := lt_of_mul_lt_mul_left (by linarith : δ * v < δ * c) hδ0.le
  have hδ' : 0 < 1 - δ := sub_pos.mpr hδ1
  obtain ⟨P, hP0, hP, htotal⟩ := hpath ((1 - δ) * (c - v)) (mul_pos hδ' (sub_pos.mpr hvc))
  refine ⟨v, hv0, P, hv0.trans hP0, ?_, fun y hy => ?_, htotal⟩
  · linarith [mul_pos hδ0 (sub_pos.mpr hvc)]
  · have := P.A_dev 0 y hy
    exact lt_of_mul_lt_mul_left (by linarith) hδ'.le

/-- Suppose that for every `c` above a worst value `V`, some outputs `l` and `z` of the cheater and
its rival leave the cheater less than `c` to gain and pay both firms enough. This is not possible
when `δ < 5 / 32`. -/
theorem two_firms_arithmetic {V : ℝ} (hδ : 1 / 9 ≤ δ) (hδ' : δ < 5 / 32) (hV : V < 13 / 320)
    (h : ∀ c, V < c → ∃ l z : ℝ, 0 ≤ l ∧ 0 ≤ z ∧ (∀ y, 0 ≤ y → y * (1 - z - y) < c) ∧ ∀ y, 0 ≤ y →
      (1 - δ) * (y * (1 - l - y)) + (1 + δ) * V ≤
        (1 - δ) * ((l + z) * (1 - (l + z))) + δ * (1 / 4)) : False := by
  have hδ1 : 0 < 1 - δ := by linarith
  -- Bound the rival's output, and then its profit, by expressions that are linear in `c`.
  have hlinear : ∀ c, V < c → 0 ≤ c → (1 - δ) * (1 / 5 * (2194 / 1000 *
      (1 - (4 * c / (403 / 1000) + 403 / 1000) / 2) - (597 / 1000) ^ 2 - 1)) + (1 + δ) * V ≤
        δ * (1 / 4) := by
    intro c hc hc0
    obtain ⟨l, z, hl, hz, h1, h2⟩ := h c hc
    have hz1 : 1 - z ≤ (4 * c / (403 / 1000) + 403 / 1000) / 2 := by
      rcases le_total z 1 with hz1 | hz1
      · have := h1 ((1 - z) / 2) (by linarith)
        linarith [sq_nonneg (1 - z - 403 / 1000)]
      · linarith
    have hprofit : (1 - δ) * (1 / 5 * (z ^ 2 + z - 1)) + (1 + δ) * V ≤ δ * (1 / 4) := by
      rcases le_total l 1 with hl1 | hl1
      · have := h2 ((1 - l) / 2) (by linarith)
        linarith [mul_nonneg hδ1.le (sq_nonneg (l - (3 / 5 - 4 / 5 * z)))]
      · have := h2 0 le_rfl
        have hgap : 1 / 5 * (z ^ 2 + z - 1) ≤ (l + z) * (l + z - 1) := by
          nlinarith [mul_nonneg hl hz, mul_nonneg (sub_nonneg.mpr hl1) hl]
        linarith [mul_le_mul_of_nonneg_left hgap hδ1.le]
    have htangent : 2194 / 1000 * (1 - (4 * c / (403 / 1000) + 403 / 1000) / 2) -
        (597 / 1000) ^ 2 - 1 ≤ z ^ 2 + z - 1 := by
      linarith [sq_nonneg (z - 597 / 1000)]
    linarith [mul_le_mul_of_nonneg_left htangent hδ1.le]
  -- What is left holds for every `c` above `V`, so also at `V` itself.
  have hV0 : 0 ≤ V := by
    by_contra hneg
    obtain ⟨_, _, _, _, h1, _⟩ := h (V / 2) (by linarith)
    have := h1 0 le_rfl
    linarith
  have hlimit : (1 - δ) * (1 / 5 * (2194 / 1000 *
      (1 - (4 * V / (403 / 1000) + 403 / 1000) / 2) - (597 / 1000) ^ 2 - 1)) + (1 + δ) * V ≤
        δ * (1 / 4) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hlinear (V + ε / 3) (by linarith) (by linarith)
    linarith [mul_pos hδ1 hε, mul_pos (by linarith : 0 < δ) hε]
  have hcoef : 0 < 4388 / 2015 * (1 - δ) - (1 + δ) := by linarith
  linarith [mul_pos (sub_pos.mpr hV) hcoef]

/-- **Theorem 19, two firms:** two firms need `5 / 32 ≤ δ` to share the monopoly output in a
subgame-perfect equilibrium. -/
theorem two_firms_bound (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game 2 a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile 2 a b k hb hk.le) : 5 / 32 ≤ δ := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hlim := leastDiscount_le_of_isRepeatedNash hb hk two_pos hδ0 hδ1 hσ.isRepeatedNash hplay
  norm_num [leastDiscount] at hlim
  obtain ⟨v, -, hv, hpath⟩ := exists_punishmentPath hb hk le_rfl hδ0 hδ1 hσ hplay
  push_cast at hv
  have hsmall : v < 13 / 320 :=
    lt_of_mul_lt_mul_left (by linarith : δ * v < δ * (13 / 320)) hδ0
  refine two_firms_arithmetic hlim hlt hsmall fun c hc => ?_
  obtain ⟨P, hP0, hP, htotal⟩ := hpath ((1 - δ) * (c - v))
    (mul_pos (sub_pos.mpr hδ1) (sub_pos.mpr hc))
  refine ⟨P.l 0, P.h 0, P.l_nonneg 0, P.h_nonneg 0, fun y hy => ?_, fun y hy => ?_⟩
  · have := P.A_dev 0 y hy
    push_cast at this
    exact lt_of_mul_lt_mul_left (by linarith) (sub_pos.mpr hδ1).le
  · have h1 := P.B_dev 0 y hy
    have h2 := P.total_eq 0
    have h3 := mul_le_mul_of_nonneg_left (htotal 1) hδ0
    push_cast at h1 h2 h3
    linarith

/-- **Theorem 19, three firms:** three firms need `251 / 1000 ≤ δ` to share the monopoly output in a
subgame-perfect equilibrium. -/
theorem three_firms_bound (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin 3, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game 3 a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile 3 a b k hb hk.le) : 251 / 1000 ≤ δ := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hlim := leastDiscount_le_of_isRepeatedNash hb hk three_pos hδ0 hδ1 hσ.isRepeatedNash hplay
  norm_num [leastDiscount] at hlim
  obtain ⟨v, hv0, P, hA0, -, hh, htotal⟩ := exists_harsh_path (c := 1 / 1600) hb hk (by norm_num)
    (by linarith) hδ1 hσ hplay (by push_cast; linarith)
  obtain ⟨l, hl⟩ : ∃ l, l = P.l 0 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 2 * P.h 0 := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := hl ▸ P.l_nonneg 0
  have hz95 : 19 / 20 < z := by
    by_contra hz'
    have := hh ((1 - z) / 2) (by linarith)
    push_cast at this
    nlinarith
  have hbound : ∀ y, 0 ≤ y → (1 - δ) * (y * (2 * (1 - l) - z - 2 * y)) ≤
      (1 - δ) * ((l + z) * (1 - (l + z))) + δ * (1 / 4) := by
    intro y hy
    have h1 := P.B_dev 0 y hy
    have h2 := P.total_eq 0
    have h3 := mul_le_mul_of_nonneg_left (htotal 1) hδ0
    push_cast at h1 h2 h3
    rw [hl, hz]
    linarith [mul_nonneg hδ0 hv0]
  rcases le_total (l + z / 2) 1 with hl1 | hl1
  · have := hbound ((1 - l - z / 2) / 2) (by linarith)
    have hgap : 9 / 100 ≤ (1 - l - z / 2) ^ 2 / 2 - (l + z) * (1 - (l + z)) := by
      nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hz95.le), sq_nonneg l,
        sq_nonneg (z - 19 / 20)]
    linarith [mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hδ1.le)]
  · have := hbound 0 le_rfl
    have hgap : 9 / 100 ≤ -((l + z) * (1 - (l + z))) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hδ1.le)]

end Leancollusion

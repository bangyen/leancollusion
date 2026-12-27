/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.GrimTrigger
public import Leancollusion.PartialCartel
import Mathlib.Tactic

/-!
# Theorem 29: when a cartel with outsiders lasts

In the repeated game, the members of the cartel in Theorem 28 share its output equally, the
outsiders respond as they did there, and any departure leads to the Nash equilibrium forever. This
is subgame perfect iff the members gain at all and are patient enough.

Only grim trigger is considered, and only the agreement that is best for the members in a single
period. Impatient members might agree on a larger output, as in Theorem 5.

## Definitions

* `cartelProfile`: the members share `cartelQuantity` equally, and each outsider produces it alone.
* `cartelDiscount`: how patient the members must be.

## Theorems

* `cartelQuantity_nonneg`: `cartelQuantity` is a feasible quantity.
* `cartelProfile_isCartelEquilibrium`: this is an equilibrium in the sense of Theorem 28.
* `cartelProfile_deviation`: what a firm earns by departing from it.
* `cartelConstraint_iff`: when no member gains by cheating.
* `partialCartel_isSubgamePerfect_iff`: when grim trigger sustains it.
* `cartelDiscount_lt_one`: patient enough members exist whenever they gain.
* `cartelDiscount_zero`: with no outsiders, the threshold is that of Theorem 4.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {n o : ℕ} {a b k δ : ℝ} {C : Finset (Fin n)}

/-- `cartelQuantity` is a feasible quantity. -/
theorem cartelQuantity_nonneg (o : ℕ) (hb : 0 < b) (hk : k ≤ a) : 0 ≤ cartelQuantity o a b k :=
  symmetricQuantity_nonneg (o + 1) a b k hb hk

/-- The members share `cartelQuantity` equally, and each outsider produces it alone. -/
noncomputable def cartelProfile (C : Finset (Fin n)) (o : ℕ) (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) :
    Fin n → {q : ℝ // 0 ≤ q} := fun i =>
  if i ∈ C then
    ⟨cartelQuantity o a b k / C.card, div_nonneg (cartelQuantity_nonneg o hb hk) C.card.cast_nonneg⟩
  else ⟨cartelQuantity o a b k, cartelQuantity_nonneg o hb hk⟩

/-- How patient the `m` members must be when there are `o` outsiders. -/
noncomputable def cartelDiscount (m o : ℕ) : ℝ :=
  (((m : ℝ) - 1) * (m + o + 1)) ^ 2 /
    ((((m : ℝ) + 1) * (m + o + 1)) ^ 2 - (2 * m * ((o : ℝ) + 2)) ^ 2)

/-- `cartelProfile` is one of the equilibria in Theorem 28. -/
theorem cartelProfile_isCartelEquilibrium (hb : 0 < b) (hk : k ≤ a) (hC : C.Nonempty)
    (ho : C.card + o = n) : IsCartelEquilibrium n a b k C (cartelProfile C o a b k hb hk) := by
  refine (cartelEquilibrium_iff hb hk hC ho _).2 ⟨?_, fun i hi => ?_⟩
  · have hm : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
    rw [Finset.sum_congr rfl fun i hi => by rw [cartelProfile, ite_eq_left hi], Finset.sum_const,
      nsmul_eq_mul]
    exact mul_div_cancel₀ _ hm
  · rw [cartelProfile, ite_eq_right hi]

/-- What a firm that produces `y` in `cartelProfile` earns by producing `x` instead. -/
theorem cartelProfile_deviation (hb : 0 < b) (hk : k ≤ a) (hC : C.Nonempty) (ho : C.card + o = n)
    (i : Fin n) (x : {q : ℝ // 0 ≤ q}) :
    (game n a b k).payoff i (Function.update (cartelProfile C o a b k hb hk) i x) =
      x.val * (b * (cartelQuantity o a b k + (cartelProfile C o a b k hb hk i).val - x.val)) := by
  have htotal := cartelEquilibrium_total hb hk hC ho (cartelProfile_isCartelEquilibrium hb hk hC ho)
  have hs := cartelQuantity_mul (a := a) (k := k) o hb
  have hN : nashTotalQuantity (o + 1) a b k = (o + 1) * cartelQuantity o a b k := by
    unfold nashTotalQuantity cartelQuantity
    push_cast
    rfl
  rw [game_payoff_update, profit_update, htotal, hN]
  linear_combination -x.val * hs

/-- The members' incentive constraint, in units of the cartel's profit. -/
theorem cartelConstraint_iff {m : ℕ} (hm : 2 ≤ m) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (1 - δ) * (((m : ℝ) + 1) / (2 * m)) ^ 2 + δ * (((o : ℝ) + 2) / (m + o + 1)) ^ 2 ≤ 1 / m ↔
      (o + 1) ^ 2 < m ∧ cartelDiscount m o ≤ δ := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have ho0 : (0 : ℝ) ≤ o := o.cast_nonneg
  have hn0 : (0 : ℝ) < m + o + 1 := by positivity
  have hclear : (1 - δ) * (((m : ℝ) + 1) / (2 * m)) ^ 2 + δ * (((o : ℝ) + 2) / (m + o + 1)) ^ 2 ≤
      1 / m ↔ (((m : ℝ) - 1) * (m + o + 1)) ^ 2 ≤
        δ * ((((m : ℝ) + 1) * (m + o + 1)) ^ 2 - (2 * m * ((o : ℝ) + 2)) ^ 2) := by
    rw [← sub_nonneg, ← sub_nonneg (b := (((m : ℝ) - 1) * (m + o + 1)) ^ 2)]
    have : 1 / (m : ℝ) - ((1 - δ) * (((m : ℝ) + 1) / (2 * m)) ^ 2 +
        δ * (((o : ℝ) + 2) / (m + o + 1)) ^ 2) =
        (δ * ((((m : ℝ) + 1) * (m + o + 1)) ^ 2 - (2 * m * ((o : ℝ) + 2)) ^ 2) -
          (((m : ℝ) - 1) * (m + o + 1)) ^ 2) / (2 * m * (m + o + 1)) ^ 2 := by
      field_simp
      ring
    rw [this, le_div_iff₀ (by positivity), zero_mul]
  -- The denominator exceeds the numerator by a multiple of `m - (o + 1) ^ 2`.
  have hgap : (((m : ℝ) + 1) * (m + o + 1)) ^ 2 - (2 * m * ((o : ℝ) + 2)) ^ 2 =
      (((m : ℝ) - 1) * (m + o + 1)) ^ 2 + 4 * m * ((m - 1) * (m - (o + 1) ^ 2)) := by ring
  have hnum : 0 < (((m : ℝ) - 1) * (m + o + 1)) ^ 2 := by
    have : 0 < (m : ℝ) - 1 := by linarith
    positivity
  rw [hclear]
  have hcast : (o + 1) ^ 2 < m ↔ ((o : ℝ) + 1) ^ 2 < m := by exact_mod_cast Iff.rfl
  rw [hcast, cartelDiscount]
  constructor
  · intro h
    have hden : 0 < (((m : ℝ) + 1) * (m + o + 1)) ^ 2 - (2 * m * ((o : ℝ) + 2)) ^ 2 :=
      pos_of_mul_pos_right (hnum.trans_le h) hδ0
    refine ⟨?_, (div_le_iff₀ hden).2 h⟩
    have hlt := h.trans_lt (mul_lt_of_lt_one_left hden hδ1)
    rw [hgap, lt_add_iff_pos_right] at hlt
    exact sub_pos.1 (pos_of_mul_pos_right (pos_of_mul_pos_right hlt (by linarith)) (by linarith))
  · rintro ⟨h1, h2⟩
    have hden : 0 < (((m : ℝ) + 1) * (m + o + 1)) ^ 2 - (2 * m * ((o : ℝ) + 2)) ^ 2 := by
      rw [hgap]
      have := mul_pos (show 0 < (m : ℝ) - 1 by linarith) (sub_pos.2 h1)
      positivity
    exact (div_le_iff₀ hden).1 h2

/-- **Theorem 29:** with at least two members, grim trigger sustains the cartel in a
subgame-perfect equilibrium iff there are more than `(o + 1) ^ 2` members, with `o` outsiders, and
`cartelDiscount ≤ δ`. -/
theorem partialCartel_isSubgamePerfect_iff (hb : 0 < b) (hk : k < a) (hC : 2 ≤ C.card)
    (ho : C.card + o = n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect (game n a b k) δ
        (grimTrigger (cartelProfile C o a b k hb hk.le) (symmetricProfile n a b k hb hk.le)) ↔
      (o + 1) ^ 2 < C.card ∧ cartelDiscount C.card o ≤ δ := by
  have hC0 : C.Nonempty := Finset.card_pos.1 (by omega)
  have hm : (2 : ℝ) ≤ C.card := by exact_mod_cast hC
  have hm0 : (0 : ℝ) < C.card := by linarith
  have hn : (n : ℝ) = C.card + o := by exact_mod_cast ho.symm
  have hn1 : (0 : ℝ) < C.card + o + 1 := by positivity
  have hs := cartelQuantity_mul (a := a) (k := k) o hb
  have hs0 : 0 < cartelQuantity o a b k :=
    pos_of_mul_pos_right (pos_of_mul_pos_left (hs ▸ sub_pos.2 hk) (by positivity)) hb.le
  have hdev := cartelProfile_deviation (a := a) (k := k) hb hk.le hC0 ho
  have hown : ∀ i, (game n a b k).payoff i (cartelProfile C o a b k hb hk.le) =
      (cartelProfile C o a b k hb hk.le i).val * (b * cartelQuantity o a b k) := fun i => by
    have := hdev i (cartelProfile C o a b k hb hk.le i)
    rwa [Function.update_eq_self, add_sub_cancel_right] at this
  have hin : ∀ i ∈ C, (cartelProfile C o a b k hb hk.le i).val =
      cartelQuantity o a b k / C.card := fun i hi => by rw [cartelProfile, ite_eq_left hi]
  have hout : ∀ i ∉ C, (cartelProfile C o a b k hb hk.le i).val = cartelQuantity o a b k :=
    fun i hi => by rw [cartelProfile, ite_eq_right hi]
  -- Profits in units of the cartel's own profit `P`.
  set s := cartelQuantity o a b k
  have hP : 0 < b * s ^ 2 := by positivity
  have hnash : nashProfit n a b k = b * s ^ 2 * (((o : ℝ) + 2) / (C.card + o + 1)) ^ 2 := by
    rw [nashProfit, ← hs, hn]
    field_simp
  have hbest : ∀ y x : ℝ, x * (b * (s + y - x)) ≤ b * ((s + y) / 2) ^ 2 := fun y x => by
    linarith [mul_nonneg hb.le (sq_nonneg (x - (s + y) / 2))]
  have hD : b * ((s + s / C.card) / 2) ^ 2 =
      b * s ^ 2 * (((C.card : ℝ) + 1) / (2 * C.card)) ^ 2 := by
    field_simp
  rw [← cartelConstraint_iff hC hδ0 hδ1]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hC0
    have hx : 0 ≤ (s + s / C.card) / 2 := by positivity
    have hcon := constraint_of_isSubgamePerfect _ hδ0 hδ1 h i ⟨_, hx⟩ fun heq => by
      have := congrArg Subtype.val (congrFun heq i)
      rw [Function.update_self, hin i hi] at this
      field_simp at this
      linarith
    rw [hdev, hown, hin i hi, nashProfit_eq, hnash] at hcon
    refine le_of_mul_le_mul_left ?_ hP
    calc _ = (1 - δ) * ((s + s / C.card) / 2 * (b * (s + s / C.card - (s + s / C.card) / 2))) +
          δ * (b * s ^ 2 * (((o : ℝ) + 2) / (C.card + o + 1)) ^ 2) := by
            linear_combination -(1 - δ) * hD
      _ ≤ _ := hcon
      _ = _ := by ring
  · intro h
    refine grimTrigger_isSubgamePerfect _ hδ0 hδ1 (symmetricProfile_isNash n a b k hb hk.le)
      fun i x => ?_
    rw [hdev, hown, nashProfit_eq, hnash]
    by_cases hi : i ∈ C
    · rw [hin i hi]
      have h1 := mul_le_mul_of_nonneg_left (hbest (s / C.card) x.val) (sub_nonneg.2 hδ1.le)
      have h2 := mul_le_mul_of_nonneg_left h hP.le
      have h3 : s / C.card * (b * s) = b * s ^ 2 * (1 / C.card) := by ring
      rw [hD] at h1
      linarith
    · -- An outsider already plays its best reply, and earns more than at the Nash equilibrium.
      rw [hout i hi]
      have h1 := mul_le_mul_of_nonneg_left (hbest s x.val) (sub_nonneg.2 hδ1.le)
      have hle : (((o : ℝ) + 2) / (C.card + o + 1)) ^ 2 ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one hn1).2 (by linarith))
      have h2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hP.le hle) hδ0
      linarith

/-- If the members gain, some discount factor below 1 is enough. -/
theorem cartelDiscount_lt_one {m : ℕ} (hm : 2 ≤ m) (h : (o + 1) ^ 2 < m) :
    cartelDiscount m o < 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h' : ((o : ℝ) + 1) ^ 2 < m := by exact_mod_cast h
  have hpos := mul_pos (show (0 : ℝ) < 4 * m by linarith)
    (mul_pos (show 0 < (m : ℝ) - 1 by linarith) (sub_pos.2 h'))
  have hsq := sq_nonneg (((m : ℝ) - 1) * (m + o + 1))
  rw [cartelDiscount, div_lt_one] <;> linarith

/-- With no outsiders this is the threshold for full collusion under grim trigger. -/
theorem cartelDiscount_zero {m : ℕ} (hm : 2 ≤ m) : cartelDiscount m 0 = criticalDiscount m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (m : ℝ) ^ 2 + 6 * m + 1 ≠ 0 := by positivity
  have hden : (((m : ℝ) + 1) * (m + (0 : ℕ) + 1)) ^ 2 - (2 * m * (((0 : ℕ) : ℝ) + 2)) ^ 2 =
      ((m : ℝ) - 1) ^ 2 * (m ^ 2 + 6 * m + 1) := by
    push_cast
    ring
  rw [cartelDiscount, criticalDiscount, hden, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) h2) h2]
  push_cast
  ring

end Leancollusion

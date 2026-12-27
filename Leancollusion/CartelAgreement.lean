/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.GrimTrigger
public import Leancollusion.RepeatedCollusion
import Mathlib.Tactic

/-!
# Agreements that outsiders respond to

Some firms agree to produce `x` each. The others know this and respond with their best quantity. Any
departure leads to the Nash equilibrium forever. This file finds when that is subgame perfect, for
any `x` below the Nash quantity. Theorems 5, 29 and 30 all follow.

The number of members is `C.card`, and `o` is the number of outsiders, which may be 0.

## Definitions

* `outsiderReply`: an outsider's quantity when each of `m` members produces `x`.
* `agreementProfile`: the members produce `x` and the outsiders respond.

## Theorems

* `agreement_member`: what each member produces.
* `agreement_outsider`: what each outsider produces.
* `outsiderReply_eq`: the response, relative to the Nash quantity.
* `lt_outsiderReply`: the outsiders produce more than at the Nash equilibrium.
* `agreement_total`: total output leaves a margin of `b * outsiderReply`.
* `agreement_deviation`: what a firm earns by departing.
* `agreement_payoff`: what a firm earns by staying.
* `agreement_isSubgamePerfect_iff`: when grim trigger sustains the agreement.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {n o : ℕ} {a b k δ : ℝ} {C : Finset (Fin n)}

/-- The quantity that each of `o` outsiders produces when each of `m` members produces `x`. Given
the others, it is every outsider's best one. -/
noncomputable def outsiderReply (m o : ℕ) (a b k x : ℝ) : {q : ℝ // 0 ≤ q} :=
  ⟨max 0 ((a - k - b * (m * x)) / (b * ((o : ℝ) + 1))), le_max_left _ _⟩

/-- The members of `C` produce `x` each, and the `o` outsiders respond. -/
noncomputable def agreementProfile (C : Finset (Fin n)) (o : ℕ) (a b k : ℝ) (x : {q : ℝ // 0 ≤ q}) :
    Fin n → {q : ℝ // 0 ≤ q} :=
  fun i => if i ∈ C then x else outsiderReply C.card o a b k x

/-- Each member produces `x`. -/
theorem agreement_member (x : {q : ℝ // 0 ≤ q}) {i : Fin n} (hi : i ∈ C) :
    agreementProfile C o a b k x i = x := ite_eq_left hi

/-- Each outsider produces `outsiderReply`. -/
theorem agreement_outsider (x : {q : ℝ // 0 ≤ q}) {i : Fin n} (hi : i ∉ C) :
    agreementProfile C o a b k x i = outsiderReply C.card o a b k x := ite_eq_right hi

/-- If the members produce less than the Nash quantity, the outsiders make up for part of it. -/
theorem outsiderReply_eq {m : ℕ} (hb : 0 < b) (hk : k ≤ a) (ho : m + o = n) {x : ℝ}
    (hx : x ≤ symmetricQuantity n a b k) :
    ((o : ℝ) + 1) * ((outsiderReply m o a b k x).val - symmetricQuantity n a b k) =
      m * (symmetricQuantity n a b k - x) := by
  have hn : (n : ℝ) = m + o := by exact_mod_cast ho.symm
  have hN : b * symmetricQuantity n a b k * ((n : ℝ) + 1) = a - k := by
    unfold symmetricQuantity
    field_simp
  have hN0 := symmetricQuantity_nonneg n a b k hb hk
  have hmx := mul_le_mul_of_nonneg_left hx (mul_nonneg hb.le m.cast_nonneg)
  have ho0 : (0 : ℝ) ≤ o := o.cast_nonneg
  have hbN := mul_nonneg hb.le hN0
  rw [hn] at hN
  have hr : (outsiderReply m o a b k x).val = (a - k - b * (m * x)) / (b * ((o : ℝ) + 1)) :=
    max_eq_right (div_nonneg (by linarith [mul_nonneg hbN ho0]) (by positivity))
  rw [hr]
  field_simp
  linear_combination -hN

/-- The outsiders produce more than at the Nash equilibrium. -/
theorem lt_outsiderReply {m : ℕ} (hb : 0 < b) (hk : k ≤ a) (hm : 0 < m) (ho : m + o = n) {x : ℝ}
    (hx : x < symmetricQuantity n a b k) :
    symmetricQuantity n a b k < (outsiderReply m o a b k x).val := by
  have h := outsiderReply_eq hb hk ho hx.le
  have hpos := mul_pos (show (0 : ℝ) < m by exact_mod_cast hm) (sub_pos.2 hx)
  exact sub_pos.1 (pos_of_mul_pos_right (h ▸ hpos) (by positivity))

/-- The price exceeds the marginal cost by `b` times an outsider's quantity. -/
theorem agreement_total (hb : 0 < b) (hk : k ≤ a) (ho : C.card + o = n) {x : {q : ℝ // 0 ≤ q}}
    (hx : x.val ≤ symmetricQuantity n a b k) :
    a - b * ∑ i, (agreementProfile C o a b k x i).val - k =
      b * (outsiderReply C.card o a b k x).val := by
  have hn : (n : ℝ) = C.card + o := by exact_mod_cast ho.symm
  have hcard : Cᶜ.card = o := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have hN : b * symmetricQuantity n a b k * ((n : ℝ) + 1) = a - k := by
    unfold symmetricQuantity
    field_simp
  have hr := outsiderReply_eq hb hk ho hx
  rw [← Finset.sum_add_sum_compl C,
    Finset.sum_congr rfl fun i hi => congrArg Subtype.val (agreement_member x hi),
    Finset.sum_congr (s₁ := Cᶜ) rfl
      fun i hi => congrArg Subtype.val (agreement_outsider x (Finset.mem_compl.1 hi)),
    Finset.sum_const, Finset.sum_const, hcard, nsmul_eq_mul, nsmul_eq_mul]
  rw [hn] at hN
  linear_combination -hN - b * hr

/-- What a firm earns by producing `y` instead of its part of the agreement. -/
theorem agreement_deviation (hb : 0 < b) (hk : k ≤ a) (ho : C.card + o = n) {x : {q : ℝ // 0 ≤ q}}
    (hx : x.val ≤ symmetricQuantity n a b k) (i : Fin n) (y : {q : ℝ // 0 ≤ q}) :
    (game n a b k).payoff i (Function.update (agreementProfile C o a b k x) i y) =
      y.val * (b * ((outsiderReply C.card o a b k x).val +
        (agreementProfile C o a b k x i).val - y.val)) := by
  rw [game_payoff_update, profit_update]
  linear_combination y.val * agreement_total hb hk ho hx

/-- What a firm earns by keeping to the agreement. -/
theorem agreement_payoff (hb : 0 < b) (hk : k ≤ a) (ho : C.card + o = n) {x : {q : ℝ // 0 ≤ q}}
    (hx : x.val ≤ symmetricQuantity n a b k) (i : Fin n) :
    (game n a b k).payoff i (agreementProfile C o a b k x) =
      (agreementProfile C o a b k x i).val * (b * (outsiderReply C.card o a b k x).val) := by
  have h := agreement_deviation hb hk ho hx i (agreementProfile C o a b k x i)
  rwa [Function.update_eq_self, add_sub_cancel_right] at h

/-- Grim trigger sustains the agreement iff it is not too far below the Nash quantity. -/
theorem agreement_isSubgamePerfect_iff (hb : 0 < b) (hk : k < a) (hC : C.Nonempty)
    (ho : C.card + o = n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {x : {q : ℝ // 0 ≤ q}}
    (hx : x.val < symmetricQuantity n a b k) :
    IsSubgamePerfect (game n a b k) δ
        (grimTrigger (agreementProfile C o a b k x) (symmetricProfile n a b k hb hk.le)) ↔
      (symmetricQuantity n a b k - x.val) *
          ((1 - δ) * ((n : ℝ) + 1) ^ 2 + 4 * δ * C.card * ((o : ℝ) + 1)) ≤
        4 * δ * ((o : ℝ) + 1) * (C.card - o - 1) * symmetricQuantity n a b k := by
  have hn : (n : ℝ) = C.card + o := by exact_mod_cast ho.symm
  have hdev := agreement_deviation (a := a) (k := k) hb hk.le ho hx.le
  have hpay := agreement_payoff (a := a) (k := k) hb hk.le ho hx.le
  have hr := outsiderReply_eq (a := a) (k := k) hb hk.le ho hx.le
  have hlt := lt_outsiderReply (a := a) (k := k) hb hk.le hC.card_pos ho hx
  have hnash : nashProfit n a b k = b * symmetricQuantity n a b k ^ 2 := by
    unfold nashProfit symmetricQuantity
    field_simp
  have hN0 := symmetricQuantity_nonneg n a b k hb hk.le
  set N := symmetricQuantity n a b k
  set r := (outsiderReply C.card o a b k x).val
  have hbest : ∀ y z : ℝ, z * (b * (r + y - z)) ≤ b * ((r + y) / 2) ^ 2 := fun y z => by
    linarith [mul_nonneg hb.le (sq_nonneg (z - (r + y) / 2))]
  -- The slack in a member's incentive constraint is a multiple of the slack in the claim.
  have hiff : (1 - δ) * (b * ((r + x.val) / 2) ^ 2) + δ * (b * N ^ 2) ≤ x.val * (b * r) ↔
      (N - x.val) * ((1 - δ) * ((n : ℝ) + 1) ^ 2 + 4 * δ * C.card * ((o : ℝ) + 1)) ≤
        4 * δ * ((o : ℝ) + 1) * (C.card - o - 1) * N := by
    have hrN : r = N + C.card * (N - x.val) / ((o : ℝ) + 1) := by
      field_simp
      linear_combination hr
    have hfactor : x.val * (b * r) - ((1 - δ) * (b * ((r + x.val) / 2) ^ 2) + δ * (b * N ^ 2)) =
        b * (N - x.val) / (4 * ((o : ℝ) + 1) ^ 2) *
          (4 * δ * ((o : ℝ) + 1) * (C.card - o - 1) * N -
            (N - x.val) * ((1 - δ) * ((n : ℝ) + 1) ^ 2 + 4 * δ * C.card * ((o : ℝ) + 1))) := by
      rw [hrN, hn]
      field_simp
      ring
    rw [← sub_nonneg, hfactor, mul_nonneg_iff_of_pos_left
      (div_pos (mul_pos hb (sub_pos.2 hx)) (by positivity)), sub_nonneg]
  rw [← hiff]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hC
    have hcon := constraint_of_isSubgamePerfect _ hδ0 hδ1 h i
      ⟨(r + x.val) / 2, by linarith [x.property]⟩ fun heq => by
        have := congrArg Subtype.val (congrFun heq i)
        rw [Function.update_self, agreement_member x hi] at this
        change (r + x.val) / 2 = x.val at this
        linarith
    rw [hdev, hpay, agreement_member x hi, nashProfit_eq, hnash] at hcon
    linarith
  · intro h
    refine grimTrigger_isSubgamePerfect _ hδ0 hδ1 (symmetricProfile_isNash n a b k hb hk.le)
      fun i y => ?_
    rw [hdev, hpay, nashProfit_eq, hnash]
    by_cases hi : i ∈ C
    · rw [agreement_member x hi]
      linarith [mul_le_mul_of_nonneg_left (hbest x.val y.val) (sub_nonneg.2 hδ1.le)]
    · -- An outsider already plays its best reply, and earns more than at the Nash equilibrium.
      rw [agreement_outsider x hi]
      have h1 := mul_le_mul_of_nonneg_left (hbest r y.val) (sub_nonneg.2 hδ1.le)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 hlt.le 2) hb.le) hδ0
      linarith

end Leancollusion

/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.OneShot
public import Leancollusion.SmallCartels
import Mathlib.Tactic

/-!
# Theorem 8: longer symmetric punishments do no better

Theorem 7 finds the best one-period punishment. Here the punishment may last any number of periods
and depend on the past in any way, as long as all firms always do the same as each other. If any
such equilibrium shares the monopoly output in every period, then so does a one-period punishment.

The idea is Abreu's. Take the worst value `v` that a firm can face in the equilibrium. Some single
period of overproduction followed by collusion is worth exactly `v`. It is at least as harsh as the
period that starts the worst punishment, so cheating on it pays no better.

So with two to five firms the threshold of Theorem 7 is exact among symmetric strategies. For
strategies that treat firms differently, see `Leancollusion.TargetedDuopoly`.

## Definitions

* `IsStronglySymmetric`: after every history, all firms choose the same quantity.

## Theorems

* `stickAndCarrot_isStronglySymmetric`: the one-period punishments are symmetric in this sense.
* `value_nonneg`: in equilibrium no firm's value is ever negative.
* `value_le_of_isStronglySymmetric`: a bound on a firm's value under symmetric strategies.
* `exists_stick_of_isStronglySymmetric`: a one-period punishment does as well as any symmetric one.
* `symmetric_sustainable_iff`: the exact threshold for two to five firms.

## References

* Dilip Abreu (1986), *Extremal Equilibria of Oligopolistic Supergames*, Journal of Economic Theory
  39(1), 191-225.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- After every history, on or off the path, all firms choose the same quantity. -/
def IsStronglySymmetric (σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i) : Prop :=
  ∀ h i j, σ i h = σ j h

/-- One-period punishments at a common quantity treat all firms alike. -/
theorem stickAndCarrot_isStronglySymmetric (hb : 0 < b) (hk : k ≤ a) (x : {q : ℝ // 0 ≤ q}) :
    IsStronglySymmetric (stickAndCarrot (collusiveProfile n a b k hb hk) (uniformProfile n x)) := by
  intro h i j
  unfold stickAndCarrot prescribed
  split_ifs <;> rfl

/-- A firm can always shut down, so in equilibrium its value is never negative. -/
theorem value_nonneg (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) (i : Fin n) :
    ((0 : ℝ) : EReal) ≤ value (game n a b k) δ σ h i := by
  refine le_trans (le_of_eq ?_) (hσ h i fun _ => ⟨0, le_rfl⟩)
  have hzero : ∀ t, (game n a b k).payoff i
      (play (Function.update σ i fun _ => ⟨0, le_rfl⟩) h t) = 0 := by
    intro t
    change (Function.update σ i (fun _ => ⟨0, le_rfl⟩) i _).val * _ = 0
    rw [Function.update_self, zero_mul]
  have hval := averagePayoff_eq (u := fun t => (game n a b k).payoff i
    (play (Function.update σ i fun _ => ⟨0, le_rfl⟩) h t)) hδ0 hδ1 (hzero 0) fun t => hzero (t + 1)
  rw [mul_zero, mul_zero, add_zero] at hval
  exact hval.symm

/-- Under symmetric strategies, a firm gets at most today's profit and then the collusive profit. -/
theorem value_le_of_isStronglySymmetric (hb : 0 < b) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hsymm : IsStronglySymmetric σ) (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) (i : Fin n) :
    value (game n a b k) δ σ h i ≤
      ((1 - δ) * ((σ i h).val * (a - b * (n * (σ i h).val) - k)) +
        δ * collusiveProfit n a b k : ℝ) := by
  have hpay : ∀ g, (game n a b k).payoff i (fun j => σ j g) =
      (σ i g).val * (a - b * (n * (σ i g).val) - k) := by
    intro g
    rw [← uniform_payoff (σ i g) i]
    exact congrArg _ (funext fun j => hsymm g j i)
  have hmax : ∀ g, (game n a b k).payoff i (fun j => σ j g) ≤ collusiveProfit n a b k := by
    intro g
    rw [hpay, ← sub_nonneg, punishment_loss hb i.pos]
    positivity
  rw [← hpay h]
  refine averagePayoff_le (m := min ((1 - δ) * (game n a b k).payoff i (fun j => σ j h) +
      δ * collusiveProfit n a b k) (collusiveProfit n a b k))
    (w := fun t => if t = 0 then (1 - δ) * (game n a b k).payoff i (fun j => σ j h) +
      δ * collusiveProfit n a b k else collusiveProfit n a b k) hδ0 hδ1 (fun t => ?_) (fun t => ?_)
  · rw [ite_eq_right (Nat.succ_ne_zero t)]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [ite_eq_left rfl]
      exact le_rfl
    · rw [ite_eq_right ht.ne']
      have hle : (game n a b k).payoff i (play σ h t) ≤ collusiveProfit n a b k := hmax _
      linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hδ1.le)]
  · split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- **Theorem 8:** if any symmetric strategies share the monopoly output in every period of a
subgame-perfect equilibrium, then some one-period punishment does too. (Abreu 1986.) -/
theorem exists_stick_of_isStronglySymmetric (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ) (hsymm : IsStronglySymmetric σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) :
    ∃ x : {q : ℝ // 0 ≤ q}, IsSubgamePerfect (game n a b k) δ
      (stickAndCarrot (collusiveProfile n a b k hb hk.le) (uniformProfile n x)) := by
  have hn0 : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ' : 0 < 1 - δ := sub_pos.mpr hδ1
  have hδpos : 0 < δ := by
    refine lt_of_lt_of_le ?_ (leastDiscount_le_of_isSubgamePerfect hb hk hn0 hδ0 hδ1 hσ hplay)
    exact pow_pos (div_pos (by linarith) (by linarith)) 2
  -- `v i` is the worst value that firm `i` can face.
  have hworst : ∀ i, ∃ v : ℝ, (v : EReal) = ⨅ h, value (game n a b k) δ σ h i := by
    intro i
    have hpath : value (game n a b k) δ σ [] i ≤ _ :=
      value_le_of_isStronglySymmetric hb hδ0 hδ1 hsymm [] i
    refine ⟨_, EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _)
      ((iInf_le _ []).trans hpath)) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0)
        (le_iInf fun h => value_nonneg hδ0 hδ1 hσ h i))⟩
  let i : Fin n := ⟨0, hn0⟩
  obtain ⟨v, hv⟩ := hworst i
  have hvle : ∀ h, (v : EReal) ≤ value (game n a b k) δ σ h i := fun h => hv ▸ iInf_le _ h
  have hprofile : ∀ h, (fun j => σ j h) = uniformProfile n (σ i h) :=
    fun h => funext fun j => hsymm h j i
  have hupper : ∀ h, v ≤ (1 - δ) * ((σ i h).val * (a - b * (n * (σ i h).val) - k)) +
      δ * collusiveProfit n a b k := fun h =>
    EReal.coe_le_coe_iff.mp
      ((hvle h).trans (value_le_of_isStronglySymmetric hb hδ0 hδ1 hsymm h i))
  -- Cheating on collusion must not pay when `v` follows.
  have hstart : (fun j => σ j []) = collusiveProfile n a b k hb hk.le := hplay 0
  have hpathval : value (game n a b k) δ σ [] i = (collusiveProfit n a b k : ℝ) := by
    have hval := averagePayoff_eq (u := fun t => (game n a b k).payoff i (play σ [] t)) hδ0 hδ1
      (congrArg _ (hplay 0)) fun t => congrArg _ (hplay (t + 1))
    rw [value, hval, collusiveProfit_eq]
    congr 1
    ring
  have hcoll : ∀ y, (1 - δ) * (game n a b k).payoff i
      (Function.update (collusiveProfile n a b k hb hk.le) i y) + δ * v ≤
        collusiveProfit n a b k := by
    intro y
    have hle := oneShot_le_value _ hδpos hσ hvle [] y
    rw [hstart, hpathval] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hvC : v ≤ collusiveProfit n a b k := by
    have hle := hvle []
    rw [hpathval] at hle
    exact EReal.coe_le_coe_iff.mp hle
  -- `x` is the overproduction that, followed by collusion, is worth exactly `v`.
  set r := √((collusiveProfit n a b k - v) / ((1 - δ) * (n * b))) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : (1 - δ) * (n * b * r ^ 2) = collusiveProfit n a b k - v := by
    rw [hr, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hvC) (by positivity))]
    field_simp
  have hq0 := collusiveQuantity_nonneg n hb hk.le
  set x : {q : ℝ // 0 ≤ q} := ⟨collusiveQuantity n a b k + r, add_nonneg hq0 hr0⟩ with hx
  have hlossx := punishment_loss (a := a) (k := k) hb hn0 x.val
  rw [show x.val - collusiveQuantity n a b k = r from add_sub_cancel_left _ _] at hlossx
  have hxval : (1 - δ) * (x.val * (a - b * (n * x.val) - k)) + δ * collusiveProfit n a b k = v := by
    linear_combination (-(1 - δ)) * hlossx - hr2
  -- Every quantity that the equilibrium ever asks for is at most `x`.
  have hquantity : ∀ h, (σ i h).val ≤ x.val := by
    intro h
    have hloss := punishment_loss (a := a) (k := k) hb hn0 (σ i h).val
    have hsq : n * b * ((σ i h).val - collusiveQuantity n a b k) ^ 2 ≤ n * b * r ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hδ'
      rw [hr2, ← hloss]
      linarith [hupper h]
    have habs := abs_le_of_sq_le_sq (le_of_mul_le_mul_left hsq (by positivity)) hr0
    change _ ≤ collusiveQuantity n a b k + r
    linarith [(abs_le.mp habs).2]
  -- So cheating on `x` pays at most as much as cheating at the start of the worst punishment.
  have hpunish : ∀ y : {q : ℝ // 0 ≤ q},
      (game n a b k).payoff i (Function.update (uniformProfile n x) i y) ≤ v := by
    intro y
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlt : (⨅ h, value (game n a b k) δ σ h i) < ((v + (1 - δ) * ε : ℝ) : EReal) := by
      rw [← hv]
      exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ (mul_pos hδ' hε))
    obtain ⟨h, hh⟩ := iInf_lt_iff.mp hlt
    have hdev := EReal.coe_lt_coe_iff.mp ((oneShot_le_value _ hδpos hσ hvle h y).trans_lt hh)
    rw [hprofile] at hdev
    have hmono : (game n a b k).payoff i (Function.update (uniformProfile n x) i y) ≤
        (game n a b k).payoff i (Function.update (uniformProfile n (σ i h)) i y) := by
      rw [game_payoff_update, game_payoff_update, profit_update, profit_update]
      refine mul_le_mul_of_nonneg_left ?_ y.property
      simp only [uniformProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hle := mul_le_mul_of_nonneg_left (hquantity h)
        (mul_nonneg hb.le (by linarith : (0 : ℝ) ≤ n - 1))
      linarith
    exact hmono.trans (le_of_mul_le_mul_left (by linarith) hδ')
  -- Both constraints hold for firm `i`, and all firms are alike.
  have hstick : ∀ j, stickValue (game n a b k) δ (collusiveProfile n a b k hb hk.le)
      (uniformProfile n x) j = v := by
    intro j
    rw [stickValue, collusiveProfit_eq, uniform_payoff, hxval]
  have halike : ∀ (q y : {q : ℝ // 0 ≤ q}) (j : Fin n),
      (game n a b k).payoff j (Function.update (uniformProfile n q) j y) =
        (game n a b k).payoff i (Function.update (uniformProfile n q) i y) := by
    intro q y j
    rw [game_payoff_update, game_payoff_update, profit_update, profit_update]
    rfl
  refine ⟨x, stickAndCarrot_isSubgamePerfect _ hδ0 hδ1 (fun j y => ?_) (fun j y => ?_)⟩
  · rw [hstick, collusiveProfit_eq]
    exact (halike ⟨_, hq0⟩ y j ▸ hcoll y :)
  · rw [hstick, halike]
    linarith [mul_le_mul_of_nonneg_left (hpunish y) hδ'.le]

/-- With two to five firms, some symmetric subgame-perfect equilibrium shares the monopoly output in
every period iff `(n + 1) ^ 2 / (16 * n) ≤ δ`. -/
theorem symmetric_sustainable_iff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hn5 : n ≤ 5)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧ IsStronglySymmetric σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) ↔ stickDiscount n ≤ δ := by
  rw [← stick_sustainable_iff hb hk hn hn5 hδ0 hδ1]
  exact ⟨fun ⟨_, hσ, hsymm, hplay⟩ =>
      exists_stick_of_isStronglySymmetric hb hk hn hδ0 hδ1 hσ hsymm hplay,
    fun ⟨x, hx⟩ => ⟨_, hx, stickAndCarrot_isStronglySymmetric hb hk.le x,
      play_stickAndCarrot _ _⟩⟩

end Leancollusion

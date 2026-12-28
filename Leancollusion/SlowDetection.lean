/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.SubgamePerfect

/-!
# Theorem 22: slow detection makes collusion harder

Firms react to what their rivals did only `m` periods late. They collude until they react to a
departure, and then play the Nash equilibrium of the stage game forever. A cheater now gains for
`m + 1` periods and not just one. So the threshold of Theorem 4 applies to `δ ^ (m + 1)` in place of
`δ`.

The game itself still has public histories. The delay is in the strategies, which ignore the last
`m` periods, while a firm that departs may use the whole history. Why firms do not react sooner, for
example to their own profits, is not modelled. The result is for Nash equilibria of the repeated
game.

## Definitions

* `delayedTrigger`: grim trigger that ignores the last `m` periods.
* `noticeLag`: how many more periods the rivals will cooperate, counting the current one.
* `delayedBound`: a bound on what a cheater can still get.

## Theorems

* `noticeLag_cons`: how that number changes from one period to the next.
* `play_delayedTrigger`: from the start of the game, the target is played.
* `delayedTrigger_isRepeatedNash`: a sufficient condition in any repeated game.
* `constraint_of_delayedTrigger`: the condition is also necessary.
* `delayedTrigger_isRepeatedNash_iff`: the threshold for the Cournot game.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {ι : Type*} {A : ι → Type*} {δ : ℝ} {m : ℕ}

open Classical in
/-- Play `c` until a departure at least `m` periods old is seen, then play `p` forever. -/
noncomputable def delayedTrigger (m : ℕ) (c p : ∀ i, A i) (i : ι) : RepeatedStrategy A i :=
  fun h => if IsCooperative c (h.drop m) then c i else p i

open Classical in
/-- The number of periods, counting the current one, for which play will still look cooperative to
the others. -/
noncomputable def noticeLag (m : ℕ) (c : ∀ i, A i) (h : History A) : ℕ :=
  ∑ j ∈ Finset.range (m + 1), if IsCooperative c (h.drop j) then 1 else 0

open Classical in
/-- What a player can still get after `h`: `pc` if nobody has departed, and otherwise `d` until the
others notice and `v` from then on. -/
noncomputable def delayedBound (δ : ℝ) (m : ℕ) (c : ∀ i, A i) (pc d v : ℝ) (h : History A) : ℝ :=
  if IsCooperative c h then pc
  else (1 - δ ^ noticeLag m c h) * d + δ ^ noticeLag m c h * v

/-- After a departure, the others are one period closer to noticing. -/
theorem noticeLag_cons {c : ∀ i, A i} {h : History A} {x : ∀ i, A i}
    (hx : ¬ IsCooperative c (x :: h)) :
    noticeLag m c h = noticeLag m c (x :: h) +
      open Classical in if IsCooperative c (h.drop m) then 1 else 0 := by
  classical
  rw [noticeLag, noticeLag, Finset.sum_range_succ, Finset.sum_range_succ', List.drop_zero,
    ite_eq_right hx, Nat.add_zero]
  rfl

/-- From the start of the game, everyone who follows the strategies plays `c`. -/
theorem play_delayedTrigger (c p : ∀ i, A i) (t : ℕ) : play (delayedTrigger m c p) [] t = c := by
  have key : ∀ t, IsCooperative c (historyAfter (delayedTrigger m c p) [] t) := by
    intro t
    induction t with
    | zero => exact isCooperative_nil c
    | succ t ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      funext i
      exact ite_eq_left (isCooperative_drop (Nat.zero_le m) ih)
  funext i
  exact ite_eq_left (isCooperative_drop (Nat.zero_le m) (key t))

open Classical in
/-- Delayed grim trigger is a Nash equilibrium of the repeated game if no player gains from `m + 1`
periods of at most `d i` followed by at most `v i` forever. -/
theorem delayedTrigger_isRepeatedNash [DecidableEq ι] (G : StrategicGame ι A ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {c p : ∀ i, A i} {d v : ι → ℝ} (hvd : ∀ i, v i ≤ d i)
    (hd : ∀ i x, G.payoff i (Function.update c i x) ≤ d i)
    (hp : ∀ i x, G.payoff i (Function.update p i x) ≤ v i)
    (hc : ∀ i, (1 - δ ^ (m + 1)) * d i + δ ^ (m + 1) * v i ≤ G.payoff i c) :
    IsRepeatedNash G δ (delayedTrigger m c p) := by
  refine isRepeatedNash_iff.2 fun i τ => ?_
  rw [value_eq_of_play_eq hδ0 hδ1 (play_delayedTrigger c p)]
  set σ := Function.update (delayedTrigger m c p) i τ with hσ
  have hδ' : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hstart : delayedBound δ m c (G.payoff i c) (d i) (v i) (historyAfter σ [] 0) =
      G.payoff i c := ite_eq_left (isCooperative_nil c)
  rw [← hstart]
  refine averagePayoff_le (m := min (G.payoff i c) (v i))
    (w := fun t => delayedBound δ m c (G.payoff i c) (d i) (v i) (historyAfter σ [] t))
    hδ0 hδ1 (fun t => ?_) (fun t => ?_)
  · set h := historyAfter σ [] t
    have hplay : play σ [] t =
        Function.update (if IsCooperative c (h.drop m) then c else p) i (τ h) := by
      funext j
      change Function.update (delayedTrigger m c p) i τ j h = _
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, delayedTrigger]
        split_ifs <;> rfl
    have hpay : G.payoff i (play σ [] t) ≤ if IsCooperative c (h.drop m) then d i else v i := by
      rw [hplay]
      split_ifs
      · exact hd i _
      · exact hp i _
    change (1 - δ) * G.payoff i (play σ [] t) +
      δ * delayedBound δ m c _ _ _ (play σ [] t :: h) ≤ delayedBound δ m c _ _ _ h
    have hpay := mul_le_mul_of_nonneg_left hpay hδ'
    by_cases hcoop : IsCooperative c h
    · have hdrop := isCooperative_drop (Nat.zero_le m) hcoop
      by_cases heq : play σ [] t = c
      · have hnew : IsCooperative c (c :: h) := List.forall_mem_cons.mpr ⟨rfl, hcoop⟩
        rw [heq, delayedBound, delayedBound, ite_eq_left hcoop, ite_eq_left hnew]
        linarith
      · have hnew : ¬ IsCooperative c (play σ [] t :: h) := fun h' =>
          heq (List.forall_mem_cons.mp h').1
        have hlag : noticeLag m c h = m + 1 := by
          rw [noticeLag, Finset.sum_congr rfl fun j _ =>
            ite_eq_left (isCooperative_drop (Nat.zero_le j) hcoop), Finset.sum_const,
            Finset.card_range, smul_eq_mul, mul_one]
        have hcons := noticeLag_cons (m := m) hnew
        rw [hlag, ite_eq_left hdrop] at hcons
        rw [ite_eq_left hdrop] at hpay
        rw [delayedBound, delayedBound, ite_eq_left hcoop, ite_eq_right hnew,
          show noticeLag m c (play σ [] t :: h) = m by omega]
        have hci := hc i
        rw [pow_succ] at hci
        linarith
    · have hnew : ¬ IsCooperative c (play σ [] t :: h) := fun h' =>
        hcoop (List.forall_mem_cons.mp h').2
      have hcons := noticeLag_cons (m := m) hnew
      rw [delayedBound, delayedBound, ite_eq_right hcoop, ite_eq_right hnew]
      by_cases hdrop : IsCooperative c (h.drop m)
      · rw [ite_eq_left hdrop] at hcons hpay
        rw [hcons, pow_succ]
        linarith
      · rw [ite_eq_right hdrop] at hcons hpay
        have hlag : noticeLag m c h = 0 := Finset.sum_eq_zero fun j hj =>
          ite_eq_right fun hj' => hdrop
            (isCooperative_drop (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hj')
        rw [show noticeLag m c (play σ [] t :: h) = 0 by omega, hlag, pow_zero]
        linarith
  · unfold delayedBound
    split_ifs
    · exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      have hpow : δ ^ noticeLag m c (historyAfter σ [] t) ≤ 1 := pow_le_one₀ hδ0 hδ1.le
      linarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr (hvd i))]

/-- If delayed grim trigger is a Nash equilibrium of the repeated game, no departure pays when it
lasts until it is noticed. -/
theorem constraint_of_delayedTrigger [DecidableEq ι] (G : StrategicGame ι A ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {c p : ∀ i, A i} (hσ : IsRepeatedNash G δ (delayedTrigger m c p))
    (i : ι) (x : A i) (hx : Function.update c i x ≠ c) :
    (1 - δ ^ (m + 1)) * G.payoff i (Function.update c i x) + δ ^ (m + 1) * G.payoff i p ≤
      G.payoff i c := by
  classical
  -- Play `x` until the others notice, and then join the punishment.
  set τ : RepeatedStrategy A i := fun h => if h.length < m + 1 then x else p i with hτ
  set σ := Function.update (delayedTrigger m c p) i τ with hσ'
  have hplay : ∀ t, play σ [] t = Function.update
      (if IsCooperative c ((historyAfter σ [] t).drop m) then c else p) i
        (if t < m + 1 then x else p i) := by
    intro t
    funext j
    change Function.update (delayedTrigger m c p) i τ j _ = _
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self, hτ]
      simp only [length_historyAfter, List.length_nil, Nat.zero_add]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, delayedTrigger]
      split_ifs <;> rfl
  have hearly : ∀ t < m + 1, play σ [] t = Function.update c i x := by
    intro t ht
    have hnil : (historyAfter σ [] t).drop m = [] := by
      rw [List.drop_eq_nil_iff, length_historyAfter, List.length_nil]
      omega
    rw [hplay, hnil, ite_eq_left (isCooperative_nil c), ite_eq_left ht]
  have hbad : ∀ s t, ¬ IsCooperative c ((historyAfter σ [] (s + 1 + t)).drop t) := by
    intro s t
    induction t with
    | zero =>
      induction s with
      | zero =>
        intro h
        refine hx ?_
        rw [← hearly 0 (Nat.succ_pos m)]
        exact h _ List.mem_cons_self
      | succ s ih => exact fun h => ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    | succ t ih => exact ih
  have hlate : ∀ t, play σ [] (m + 1 + t) = p := by
    intro t
    have hdrop := hbad t m
    rw [show t + 1 + m = m + 1 + t by omega] at hdrop
    rw [hplay, ite_eq_right hdrop, ite_eq_right (by omega), Function.update_eq_self]
  have hle := isRepeatedNash_iff.1 hσ i τ
  rw [value_eq_of_play_eq hδ0 hδ1 (play_delayedTrigger c p), value,
    averagePayoff_eq_of_switch hδ0 hδ1 (fun t ht => congrArg (G.payoff i) (hearly t ht))
      (fun t => congrArg (G.payoff i) (hlate t))] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- **Theorem 22:** if departures are noticed `m` periods late, grim trigger with Nash reversion
sustains the monopoly output in a Nash equilibrium of the repeated game iff `δ ^ (m + 1)` is at
least the critical discount factor. -/
theorem delayedTrigger_isRepeatedNash_iff {n : ℕ} {a b k : ℝ} (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsRepeatedNash (game n a b k) δ (delayedTrigger m (collusiveProfile n a b k hb hk.le)
      (symmetricProfile n a b k hb hk.le)) ↔ criticalDiscount n ≤ δ ^ (m + 1) := by
  have hord := payoff_ordering hb hk hn
  rw [← criticalDiscount_eq hb hk hn, ← incentiveConstraint_iff (hord.1.trans hord.2)]
  constructor
  · intro h
    let i : Fin n := ⟨0, by omega⟩
    have hbest := deviationProfit_eq hb hk.le i
    have hcon := constraint_of_delayedTrigger _ hδ0 hδ1 h i _ fun heq => by
      rw [heq, collusiveProfit_eq] at hbest
      exact hord.2.ne hbest
    rwa [hbest, nashProfit_eq, collusiveProfit_eq] at hcon
  · intro h
    refine delayedTrigger_isRepeatedNash _ hδ0 hδ1 (d := fun _ => deviationProfit n a b k)
      (v := fun _ => nashProfit n a b k) (fun _ => (hord.1.trans hord.2).le)
      (fun i x => deviation_le hb hk.le i x) (fun i x => ?_) (fun i => ?_)
    · rw [← nashProfit_eq hb hk.le i]
      exact (StrategicGame.isNash_iff _ _).1 (symmetricProfile_isNash n a b k hb hk.le) i x
    · rw [collusiveProfit_eq]
      exact h

end Leancollusion

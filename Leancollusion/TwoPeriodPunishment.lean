/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PunishmentPath
import Mathlib.Tactic

/-!
# Two-period punishments that single out the cheater

After a firm cheats on collusion, it produces `l₀` and then `l₁`, while every other firm produces
`h₀` and then `h₁`. After that everyone returns to collusion. This is a punishment path, so whether
it works comes down to five inequalities in numbers.

## Theorems

* `best_reply_le`: a quadratic bound on the profit from any departure.
* `twoPeriod_sustainable`: the five inequalities are enough to sustain the monopoly output.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- When a firm's rivals produce `s`, no quantity `y` earns it more than its best reply does. -/
theorem best_reply_le (s y : ℝ) : y * (1 - s - y) ≤ (1 - s) ^ 2 / 4 := by
  linarith [sq_nonneg (1 - s - 2 * y)]

/-- The punishment sustains the monopoly output if cheating does not pay on collusion, and does not
pay the cheater or any other firm in either period of the punishment. When a punishment starts, `vl`
is the cheater's value and `vh` that of the others. One period later they are `wl` and `wh`. -/
theorem twoPeriod_sustainable (hb : 0 < b) (hk : k ≤ a) (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {l₀ h₀ l₁ h₁ vl vh wl wh : ℝ} (hl₀0 : 0 ≤ l₀) (hh₀0 : 0 ≤ h₀) (hl₁0 : 0 ≤ l₁) (hh₁0 : 0 ≤ h₁)
    (hwl : wl = (1 - δ) * (l₁ * (1 - l₁ - (n - 1) * h₁)) + δ * (1 / (4 * n)))
    (hwh : wh = (1 - δ) * (h₁ * (1 - l₁ - (n - 1) * h₁)) + δ * (1 / (4 * n)))
    (hvl : vl = (1 - δ) * (l₀ * (1 - l₀ - (n - 1) * h₀)) + δ * wl)
    (hvh : vh = (1 - δ) * (h₀ * (1 - l₀ - (n - 1) * h₀)) + δ * wh)
    (hc : (1 - δ) * ((n + 1) ^ 2 / (16 * n ^ 2)) + δ * vl ≤ 1 / (4 * n))
    (hl₀ : (1 - δ) * ((1 - (n - 1) * h₀) ^ 2 / 4) + δ * vl ≤ vl)
    (hh₀ : (1 - δ) * ((1 - ((n - 2) * h₀ + l₀)) ^ 2 / 4) + δ * vl ≤ vh)
    (hl₁ : (1 - δ) * ((1 - (n - 1) * h₁) ^ 2 / 4) + δ * vl ≤ wl)
    (hh₁ : (1 - δ) * ((1 - ((n - 2) * h₁ + l₁)) ^ 2 / 4) + δ * vl ≤ wh) :
    ∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk := by
  have hδ' : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdev : ∀ {s w : ℝ}, (1 - δ) * ((1 - s) ^ 2 / 4) + δ * vl ≤ w → ∀ y, 0 ≤ y →
      (1 - δ) * (y * (1 - s - y)) + δ * vl ≤ w := fun h y _ =>
    (add_le_add_left (mul_le_mul_of_nonneg_left (best_reply_le _ y) hδ') _).trans h
  have hcollude : ∀ s : ℝ, s = (n - 1) / (2 * n) →
      (1 - δ) * ((1 - s) ^ 2 / 4) + δ * vl ≤ 1 / (4 * n) := by
    intro s hs
    refine le_trans (le_of_eq ?_) hc
    rw [hs]
    field_simp
    ring
  have hflat : 1 / (4 * (n : ℝ)) = (1 - δ) * (1 / (2 * n) * (1 - 1 / (2 * n) -
      (n - 1) * (1 / (2 * n)))) + δ * (1 / (4 * n)) := by
    field_simp
    ring
  let P : PunishmentPath n δ vl := {
    l := fun | 0 => l₀ | 1 => l₁ | _ + 2 => 1 / (2 * n)
    h := fun | 0 => h₀ | 1 => h₁ | _ + 2 => 1 / (2 * n)
    A := fun | 0 => vl | 1 => wl | _ + 2 => 1 / (4 * n)
    B := fun | 0 => vh | 1 => wh | _ + 2 => 1 / (4 * n)
    l_nonneg := by rintro (_ | _ | t) <;> first | assumption | positivity
    h_nonneg := by rintro (_ | _ | t) <;> first | assumption | positivity
    A_eq := by rintro (_ | _ | t) <;> assumption
    B_eq := by rintro (_ | _ | t) <;> assumption
    A_dev := by
      rintro (_ | _ | t)
      · exact hdev hl₀
      · exact hdev hl₁
      · exact hdev (hcollude _ (by ring))
    B_dev := by
      rintro (_ | _ | t)
      · exact hdev hh₀
      · exact hdev hh₁
      · exact hdev (hcollude _ (by ring)) }
  have h1 := abs_nonneg vl
  have h2 := abs_nonneg vh
  have h3 := abs_nonneg wl
  have h4 := abs_nonneg wh
  have h5 := abs_nonneg (1 / (4 * (n : ℝ)))
  refine ⟨_, path_isSubgamePerfect hb hk hδ0 hδ1 P rfl
    (M := |vl| + |vh| + |wl| + |wh| + |1 / (4 * (n : ℝ))|) ?_ ?_ hc, play_simpleStrategy _⟩
  · rintro (_ | _ | t)
    · change |vl| ≤ _
      linarith
    · change |wl| ≤ _
      linarith
    · change |1 / (4 * (n : ℝ))| ≤ _
      linarith
  · rintro (_ | _ | t)
    · change |vh| ≤ _
      linarith
    · change |wh| ≤ _
      linarith
    · change |1 / (4 * (n : ℝ))| ≤ _
      linarith

end Leancollusion

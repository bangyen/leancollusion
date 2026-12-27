/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PunishmentPath
import Mathlib.Tactic

/-!
# Three-period punishments that single out the cheater

After a firm cheats on collusion, it produces `l₀`, `l₁` and `l₂` in turn, while every other firm
produces `h₀`, `h₁` and `h₂`. After that everyone returns to collusion. This is a punishment path,
so whether it works comes down to seven inequalities in numbers. A shorter punishment is the case
where the last quantities are the collusive ones.

## Theorems

* `threePeriod_sustainable`: the seven inequalities are enough to sustain the monopoly output.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- When a firm's rivals produce `s`, no quantity `y` earns it more than its best reply does. -/
private theorem best_reply_le (s y : ℝ) : y * (1 - s - y) ≤ (1 - s) ^ 2 / 4 := by
  linarith [sq_nonneg (1 - s - 2 * y)]

/-- The punishment sustains the monopoly output if cheating does not pay on collusion, and does not
pay the cheater or any other firm in any period of the punishment. In period `t` of the punishment
`vₜ` is the cheater's value and `wₜ` that of the others. -/
theorem threePeriod_sustainable (hb : 0 < b) (hk : k ≤ a) (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {l₀ h₀ l₁ h₁ l₂ h₂ v₀ w₀ v₁ w₁ v₂ w₂ : ℝ} (hl₀ : 0 ≤ l₀) (hh₀ : 0 ≤ h₀) (hl₁ : 0 ≤ l₁)
    (hh₁ : 0 ≤ h₁) (hl₂ : 0 ≤ l₂) (hh₂ : 0 ≤ h₂)
    (hv₂ : v₂ = (1 - δ) * (l₂ * (1 - l₂ - (n - 1) * h₂)) + δ * (1 / (4 * n)))
    (hw₂ : w₂ = (1 - δ) * (h₂ * (1 - l₂ - (n - 1) * h₂)) + δ * (1 / (4 * n)))
    (hv₁ : v₁ = (1 - δ) * (l₁ * (1 - l₁ - (n - 1) * h₁)) + δ * v₂)
    (hw₁ : w₁ = (1 - δ) * (h₁ * (1 - l₁ - (n - 1) * h₁)) + δ * w₂)
    (hv₀ : v₀ = (1 - δ) * (l₀ * (1 - l₀ - (n - 1) * h₀)) + δ * v₁)
    (hw₀ : w₀ = (1 - δ) * (h₀ * (1 - l₀ - (n - 1) * h₀)) + δ * w₁)
    (hc : (1 - δ) * ((n + 1) ^ 2 / (16 * n ^ 2)) + δ * v₀ ≤ 1 / (4 * n))
    (hd₀ : (1 - δ) * ((1 - (n - 1) * h₀) ^ 2 / 4) + δ * v₀ ≤ v₀)
    (he₀ : (1 - δ) * ((1 - ((n - 2) * h₀ + l₀)) ^ 2 / 4) + δ * v₀ ≤ w₀)
    (hd₁ : (1 - δ) * ((1 - (n - 1) * h₁) ^ 2 / 4) + δ * v₀ ≤ v₁)
    (he₁ : (1 - δ) * ((1 - ((n - 2) * h₁ + l₁)) ^ 2 / 4) + δ * v₀ ≤ w₁)
    (hd₂ : (1 - δ) * ((1 - (n - 1) * h₂) ^ 2 / 4) + δ * v₀ ≤ v₂)
    (he₂ : (1 - δ) * ((1 - ((n - 2) * h₂ + l₂)) ^ 2 / 4) + δ * v₀ ≤ w₂) :
    ∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk := by
  have hδ' : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdev : ∀ {s w : ℝ}, (1 - δ) * ((1 - s) ^ 2 / 4) + δ * v₀ ≤ w → ∀ y, 0 ≤ y →
      (1 - δ) * (y * (1 - s - y)) + δ * v₀ ≤ w := fun h y _ =>
    (add_le_add_left (mul_le_mul_of_nonneg_left (best_reply_le _ y) hδ') _).trans h
  have hcollude : ∀ s : ℝ, s = (n - 1) / (2 * n) →
      (1 - δ) * ((1 - s) ^ 2 / 4) + δ * v₀ ≤ 1 / (4 * n) := by
    intro s hs
    refine le_trans (le_of_eq ?_) hc
    rw [hs]
    field_simp
    ring
  have hflat : 1 / (4 * (n : ℝ)) = (1 - δ) * (1 / (2 * n) * (1 - 1 / (2 * n) -
      (n - 1) * (1 / (2 * n)))) + δ * (1 / (4 * n)) := by
    field_simp
    ring
  -- The values take finitely many values, so they are bounded.
  have hbound : ∀ f : ℕ → ℝ, (∀ t, f (t + 3) = 1 / (4 * n)) →
      ∀ t, |f t| ≤ |f 0| + |f 1| + |f 2| + |1 / (4 * (n : ℝ))| := by
    intro f hf
    have h0 := abs_nonneg (f 0)
    have h1 := abs_nonneg (f 1)
    have h2 := abs_nonneg (f 2)
    have h3 := abs_nonneg (1 / (4 * (n : ℝ)))
    rintro (_ | _ | _ | t)
    · linarith
    · change |f 1| ≤ _
      linarith
    · change |f 2| ≤ _
      linarith
    · rw [hf]
      linarith
  let P : PunishmentPath n δ v₀ := {
    l := fun | 0 => l₀ | 1 => l₁ | 2 => l₂ | _ + 3 => 1 / (2 * n)
    h := fun | 0 => h₀ | 1 => h₁ | 2 => h₂ | _ + 3 => 1 / (2 * n)
    A := fun | 0 => v₀ | 1 => v₁ | 2 => v₂ | _ + 3 => 1 / (4 * n)
    B := fun | 0 => w₀ | 1 => w₁ | 2 => w₂ | _ + 3 => 1 / (4 * n)
    l_nonneg := by rintro (_ | _ | _ | t) <;> first | assumption | positivity
    h_nonneg := by rintro (_ | _ | _ | t) <;> first | assumption | positivity
    A_eq := by rintro (_ | _ | _ | t) <;> assumption
    B_eq := by rintro (_ | _ | _ | t) <;> assumption
    A_dev := by
      rintro (_ | _ | _ | t)
      · exact hdev hd₀
      · exact hdev hd₁
      · exact hdev hd₂
      · exact hdev (hcollude _ (by ring))
    B_dev := by
      rintro (_ | _ | _ | t)
      · exact hdev he₀
      · exact hdev he₁
      · exact hdev he₂
      · exact hdev (hcollude _ (by ring))
    bounded := by
      have hA := hbound (fun | 0 => v₀ | 1 => v₁ | 2 => v₂ | _ + 3 => 1 / (4 * n)) fun _ => rfl
      have hB := hbound (fun | 0 => w₀ | 1 => w₁ | 2 => w₂ | _ + 3 => 1 / (4 * n)) fun _ => rfl
      exact ⟨_, fun t => ⟨(hA t).trans (le_max_left _ _), (hB t).trans (le_max_right _ _)⟩⟩ }
  exact ⟨_, path_isSubgamePerfect hb hk hδ0 hδ1 P rfl hc, play_simpleStrategy _⟩

end Leancollusion

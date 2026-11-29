import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2
import Mathlib

/-!
# The ceiling of `x` is at most `2x - 1` for `x ≥ 2`

`Nat.ceil_lt_add_one` gives `⌈x⌉₊ < x + 1` for `0 ≤ x`, so `⌈x⌉₊ + 1 < x + 2 ≤ 2x` once
`2 ≤ x`. Elementary real arithmetic, no number theory needed.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2.H1 := by
  intro x hx
  have h0 : (0 : ℝ) ≤ x := by linarith
  have h1 : ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 := Nat.ceil_lt_add_one h0
  have h2 : (((⌈x⌉₊ + 1 : ℕ) : ℝ)) = ((⌈x⌉₊ : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [h2]
  linarith

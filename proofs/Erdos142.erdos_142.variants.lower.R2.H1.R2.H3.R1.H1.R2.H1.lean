import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2

/-!
# A crude ceiling bound

For `x ≥ 2` we have `⌈x⌉₊ + 1 ≤ 2 * x`, since `⌈x⌉₊ < x + 1` and `x + 2 ≤ 2 * x`.

Credit: @JordiPosthumus
-/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2.H1 := by
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have h1 : ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have h2 : ((⌈x⌉₊ : ℕ) : ℝ) + 1 ≤ 2 * x := by linarith
  calc (((⌈x⌉₊ + 1 : ℕ) : ℝ)) = ((⌈x⌉₊ : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ 2 * x := h2

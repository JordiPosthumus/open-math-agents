import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Shifting the carry condition by one base-`p` digit

For `2 * i < p`, the condition `p ^ (j + 1) ≤ 2 * (p * r + i)` (a carry `j + 1` digits up) is
equivalent to `p ^ j ≤ 2 * r`. Forward: if `2 * r + 1 ≤ p ^ j` then multiplying by `p > 0`
gives `p * (2 * r) + p ≤ p ^ (j + 1) ≤ 2 * (p * r) + 2 * i`, so `p ≤ 2 * i`, contradicting
`2 * i < p`. Backward: multiply `p ^ j ≤ 2 * r` by `p` and note `2 * (p * r) ≤ 2 * (p * r + i)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p i r j h2i
  have hp : 0 < p := by omega
  constructor
  · intro h
    by_contra hcon
    have hlt : 2 * r < p ^ j := Nat.lt_of_not_le hcon
    have h1 : 2 * r + 1 ≤ p ^ j := hlt
    have h3 : p * (2 * r + 1) ≤ p * p ^ j := Nat.mul_le_mul_left p h1
    have h5 : p * (2 * r) + p ≤ p * (2 * r) + 2 * i := by
      calc p * (2 * r) + p = p * (2 * r + 1) := by ring
        _ ≤ p * p ^ j := h3
        _ = p ^ (j + 1) := by rw [pow_succ']
        _ ≤ 2 * (p * r + i) := h
        _ = p * (2 * r) + 2 * i := by ring
    have h6 : p ≤ 2 * i := Nat.le_of_add_le_add_left h5
    omega
  · intro h
    calc p ^ (j + 1) = p * p ^ j := by rw [pow_succ']
      _ ≤ p * (2 * r) := Nat.mul_le_mul_left p h
      _ = 2 * (p * r) := by ring
      _ ≤ 2 * (p * r + i) := by omega

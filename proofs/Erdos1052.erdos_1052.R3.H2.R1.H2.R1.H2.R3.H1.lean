import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
Step `Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H1`: `1 + p ^ e` and `p ^ e` are coprime.
The gcd of `1 + p ^ e` and `p ^ e` equals the gcd of `1` and `p ^ e`.

Credit: @JordiPosthumus
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3.H1 := by
  intro p e
  show Nat.gcd (1 + p ^ e) (p ^ e) = 1
  rw [Nat.gcd_add_self_left, Nat.gcd_one_left]

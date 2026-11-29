import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R1

/-!
# H1: consecutive integers are coprime

`1 + p ^ e` and `p ^ e` are consecutive, so their gcd is one.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R1.H1 := by
  intro p e
  rw [Nat.coprime_comm, Nat.coprime_add_self_right]
  exact Nat.coprime_one_right _

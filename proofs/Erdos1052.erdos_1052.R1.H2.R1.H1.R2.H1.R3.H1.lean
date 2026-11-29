import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3

/-! Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H1: the elementary coprime fact feeding the reduction. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3.H1 := by
  intro p e
  rw [add_comm]
  exact Nat.coprime_self_add_left.mp (by simp)

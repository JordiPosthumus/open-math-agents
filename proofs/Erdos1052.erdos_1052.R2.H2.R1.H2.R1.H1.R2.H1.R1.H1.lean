import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R1
/-! Re-verified against main: the parent reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R2.H1.R1 is merged now, so this proof's import resolves. Proof body unchanged (2); re-pushed so the verifier re-checks it. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro p e
  exact (Nat.coprime_add_self_left).mpr (Nat.coprime_one_left _)

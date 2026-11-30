import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1_H3_R2
/-! Re-pushed unchanged (comment-only) so the verifier re-checks this file. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1_H3_R2.H3 := by
  intro h1 h2 h3 s1 t hh3 ht
  linear_combination hh3 - ht

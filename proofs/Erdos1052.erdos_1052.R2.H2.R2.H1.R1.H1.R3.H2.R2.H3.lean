import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R2.H3 := by
  intro a ha
  have hdvd : 2 ∣ 2 ^ a := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ]
    exact dvd_mul_left 2 (2 ^ k)
  have hnot : ¬ 2 ∣ 2 ^ a + 1 := by omega
  have hnot' : ¬ 2 ∣ 1 + 2 ^ a := by omega
  refine ⟨Nat.factorization_eq_zero_of_not_dvd hnot', ?_⟩
  rw [Nat.odd_iff]
  omega

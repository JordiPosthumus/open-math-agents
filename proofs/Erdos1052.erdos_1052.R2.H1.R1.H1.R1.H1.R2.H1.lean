import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2

lemma two_pow_two_mul_mod_three : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1
  | 0 => by norm_num
  | k + 1 => by
      have h : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [h, pow_add, Nat.mul_mod, two_pow_two_mul_mod_three k]
      norm_num

lemma two_pow_two_mul_add_one_mod_three : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2
  | 0 => by norm_num
  | k + 1 => by
      have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [h, pow_add, Nat.mul_mod, two_pow_two_mul_add_one_mod_three k]
      norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2.H1 := by
  intro p e
  constructor
  · rintro ⟨hp2, he⟩
    obtain ⟨k, hk⟩ := he
    have hmod : p ^ e % 3 = 2 := by
      rw [Nat.pow_mod, hp2, hk, two_pow_two_mul_add_one_mod_three]
    omega
  · rintro (hp1 | ⟨hp2, he⟩)
    · have hmod : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp1, one_pow]
        norm_num
      omega
    · obtain ⟨k, hk⟩ := he
      have hmod : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp2, hk, ← two_mul, two_pow_two_mul_mod_three]
      omega

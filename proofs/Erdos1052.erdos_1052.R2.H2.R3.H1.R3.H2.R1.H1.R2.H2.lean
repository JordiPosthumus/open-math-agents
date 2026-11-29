import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R2
import Mathlib

/-! Step `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R2.H1.R2.H2`: the mod-3 behaviour of
`1 + p ^ e`.  If `p ≡ 2 (mod 3)` and `e` is odd then `p ^ e ≡ 2`, so `1 + p ^ e ≡ 0`;
if `p ≡ 1 (mod 3)`, or `p ≡ 2` and `e` is even, then `p ^ e ≡ 1`, so `1 + p ^ e ≡ 2 ≠ 0`.
Everything happens in `ZMod 3`, where `2 ^ 2 = 1`. -/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R2.H2 := by
  intro p e
  constructor
  · rintro ⟨hp2, he⟩
    obtain ⟨k, rfl⟩ := he
    have hp : (p : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod p 3, hp2]
      decide
    have hpow : (p : ZMod 3) ^ (2 * k + 1) = 2 := by
      rw [hp, pow_succ, pow_mul]
      have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
      rw [h2, one_pow, one_mul]
    have h : ((1 + p ^ (2 * k + 1) : ℕ) : ZMod 3) = 0 := by
      push_cast
      rw [hpow]
      decide
    exact (ZMod.natCast_eq_zero_iff _ 3).mp h
  · rintro (hp1 | ⟨hp2, he⟩)
    · intro hdvd
      have hp : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod p 3, hp1]
        decide
      have h0 : ((1 + p ^ e : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
      push_cast at h0
      rw [hp, one_pow] at h0
      exact absurd h0 (by decide)
    · obtain ⟨k, rfl⟩ := he
      intro hdvd
      have hp : (p : ZMod 3) = 2 := by
        rw [← ZMod.natCast_mod p 3, hp2]
        decide
      have hsq : (p : ZMod 3) ^ 2 = 1 := by rw [hp]; decide
      have hpow : (p : ZMod 3) ^ (k + k) = 1 := by
        rw [show k + k = 2 * k by ring, pow_mul, hsq, one_pow]
      have h0 : ((1 + p ^ (k + k) : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
      push_cast at h0
      rw [hpow] at h0
      exact absurd h0 (by decide)

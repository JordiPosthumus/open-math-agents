import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1
import Mathlib

/-!
Step `Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H1`: for a finite set `P` of odd primes the number
of elements of `P` is at most the total exponent of `2` in the numbers `1 + p ^ (e p)`, since every
such number is even.

Credit: @JordiPosthumus
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1.H1 := by
  intro P e hP
  have h1 : ∀ p ∈ P, 1 ≤ (1 + p ^ e p).factorization 2 := by
    intro p hp
    have hpp : p.Prime := (hP p hp).1
    have hp2 : p ≠ 2 := (hP p hp).2
    have hodd : Odd (p ^ e p) := (hpp.odd_of_ne_two hp2).pow
    obtain ⟨t, ht⟩ : ∃ t, p ^ e p = 2 * t + 1 := hodd
    have hdvd : 2 ∣ 1 + p ^ e p := ⟨t + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hdvd
  calc P.card = ∑ _p ∈ P, 1 := by simp
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 2 := Finset.sum_le_sum h1

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1_H3_R3

/-!
# H2: three-adic counting bound

Each prime `p` in `P` with `p % 3 = 2` and `e p` odd contributes a factor `3` to `1 + p ^ (e p)`,
so the number of such primes is at most the three-adic valuation of the product.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1_H3_R3.H2 := by
  intro P e
  set S := P.filter (fun p => p % 3 = 2 ∧ Odd (e p)) with hS
  have hthree : ∀ p ∈ S, 3 ∣ 1 + p ^ e p := by
    intro p hp
    simp only [hS, Finset.mem_filter] at hp
    have hp2 : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
    have htwo : (2 : ZMod 3) ^ 2 = 1 := by decide
    have hodd : ∀ e : ℕ, Odd e → (2 : ZMod 3) ^ e = 2 := by
      intro e he
      obtain ⟨k, hk⟩ := he
      subst hk
      rw [pow_succ, pow_mul, htwo, one_pow, one_mul]
    rw [← ZMod.natCast_eq_zero_iff]
    have hpe : (p : ZMod 3) ^ e p = 2 := by
      rw [hp2, hp.2.1]
      exact hodd _ hp.2.2
    push_cast
    rw [hpe]
    decide
  have hsub : (∏ p ∈ S, 3) ∣ ∏ p ∈ S, (1 + p ^ e p) :=
    Finset.prod_dvd_prod_of_dvd _ _ hthree
  rw [Finset.prod_const] at hsub
  have hmono : (∏ p ∈ S, (1 + p ^ e p)) ∣ ∏ p ∈ P, (1 + p ^ e p) := by
    have hsubset : S ⊆ P := by intro p hp; rw [hS] at hp; exact (Finset.mem_filter.mp hp).1
    exact Finset.prod_dvd_prod_of_subset S P (fun p => 1 + p ^ e p) hsubset
  have hdvd : 3 ^ S.card ∣ ∏ p ∈ P, (1 + p ^ e p) := dvd_trans hsub hmono
  have hpos : 0 < ∏ p ∈ P, (1 + p ^ e p) := Finset.prod_pos (fun p _ => by positivity)
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (Nat.pos_iff_ne_zero.mp hpos)).mp hdvd

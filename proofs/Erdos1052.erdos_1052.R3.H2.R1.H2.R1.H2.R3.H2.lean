import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
Step `Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H2`: if `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`
then `n` has at most `v_2(n) + 1` odd prime factors. Every factor `1 + p ^ e` with `p` an odd prime is
even, so `2 ^ k` divides the product over the `k` odd prime factors, and that product divides `2 * n`.

Credit: @JordiPosthumus
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3.H2 := by
  intro n hn hprod
  have hn0 : n ≠ 0 := by omega
  set S : Finset ℕ := n.primeFactors.erase 2 with hSdef
  have hSsub : S ⊆ n.primeFactors := Finset.erase_subset 2 n.primeFactors
  -- each factor indexed by `S` is even
  have heven : ∀ p ∈ S, 2 ∣ (1 + p ^ n.factorization p) := by
    intro p hp
    have hpmem : p ∈ n.primeFactors := hSsub hp
    have hpne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hpmem).1
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hpne).pow
    obtain ⟨t, ht⟩ : ∃ t, p ^ n.factorization p = 2 * t + 1 := hodd
    exact ⟨t + 1, by omega⟩
  -- `2 ^ |S|` divides the product over `S`
  have hpow : ∀ (s : Finset ℕ), (∀ p ∈ s, 2 ∣ (1 + p ^ n.factorization p)) →
      2 ^ s.card ∣ ∏ p ∈ s, (1 + p ^ n.factorization p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro h
      obtain ⟨u, hu⟩ := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
      obtain ⟨v, hv⟩ := h a (Finset.mem_insert_self a s)
      refine ⟨v * u, ?_⟩
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, hu, hv]
      ring
  have hdvdS : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := hpow S heven
  -- the product over `S` divides the full product `2 * n`
  have hdvdT : (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    exact Finset.prod_dvd_prod_of_subset S n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hSsub
  have hdvd : 2 ^ S.card ∣ 2 * n := by
    rw [← hprod]
    exact hdvdS.trans hdvdT
  have hfac : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    have h2 : (2 : ℕ) ≠ 0 := by norm_num
    rw [Nat.factorization_mul h2 hn0, Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.add_comm]
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd
  rw [hfac] at hle
  exact hle

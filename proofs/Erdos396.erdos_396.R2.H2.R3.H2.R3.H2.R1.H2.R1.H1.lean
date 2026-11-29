import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1

/-!
# A carry implies divisibility of the central binomial coefficient

If some base-`p` carry position `j ≥ 1` satisfies `p ^ j ≤ 2 * (n % p ^ j)`, then `p ∣ C(2n, n)`:
Kummer's theorem (`padicValNat_choose'`) identifies the `p`-adic valuation of `C(2n,n)` with the
number of such carry positions, and the hypothesis makes that number positive.

Credit: @JordiPosthumus
-/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1.H1 := by
  intro p n hp h
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, hj1, hj⟩ := h
  have hcond : p ^ j ≤ n % p ^ j + n % p ^ j := by omega
  have hjlog : j ≤ Nat.log p (2 * n) := by
    refine Nat.le_log_of_pow_le hp.one_lt ?_
    calc p ^ j ≤ 2 * (n % p ^ j) := hj
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))
  have hjmem : j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1) := by
    simp only [Finset.mem_Ico]
    exact ⟨hj1, Nat.lt_succ_of_le hjlog⟩
  have hlt : Nat.log p (n + n) < Nat.log p (2 * n) + 1 := by
    rw [show n + n = 2 * n from by omega]
    exact Nat.lt_succ_self _
  have hK := padicValNat_choose' (p := p) (n := n) (k := n) (b := Nat.log p (2 * n) + 1) hlt
  have hcard : 0 < ({i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1) | p ^ i ≤ n % p ^ i + n % p ^ i} : Finset ℕ).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjmem, hcond⟩⟩
  have hfac : (Nat.centralBinom n).factorization p
      = ({i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1) | p ^ i ≤ n % p ^ i + n % p ^ i} : Finset ℕ).card := by
    rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose]
    have h2 : (2 * n).choose n = (n + n).choose n := by
      rw [show n + n = 2 * n from by omega]
    rw [h2, hK]
  have hpos : 1 ≤ (Nat.centralBinom n).factorization p := by
    rw [hfac]
    omega
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mpr hpos

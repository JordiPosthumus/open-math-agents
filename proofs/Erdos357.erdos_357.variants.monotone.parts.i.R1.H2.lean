import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Kummer's single-carry criterion for the central binomial coefficient

Step `Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R1.H1`. By Kummer's theorem in the form
`padicValNat_choose'`, the `p`-adic valuation of `C(2n, n) = (n + n).choose n` is the number of
positions `1 ≤ i ≤ log p (2n)` with `p ^ i ≤ 2 * (n % p ^ i)`, i.e. the number of carries when
adding `n` to itself in base `p`. So a single carry position forces `p ∣ C(2n, n)`.

Credit: @JordiPosthumus
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1.H1 := by
  intro p n hp h
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, hj1, hjle⟩ := h
  have hle2n : p ^ j ≤ 2 * n :=
    le_trans hjle (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  have hjlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle2n
  have hk := padicValNat_choose' (p := p) (n := n) (k := n) (b := Nat.log p (2 * n) + 1)
    (by rw [show n + n = 2 * n from by omega]; exact Nat.lt_succ_self _)
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hj1, by omega⟩, by omega⟩
  have hpos : 0 < padicValNat p ((n + n).choose n) := by
    rw [hk, Finset.card_pos]
    exact ⟨j, hmem⟩
  have hne : padicValNat p (Nat.centralBinom n) ≠ 0 := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * n = n + n from by omega]
    exact Nat.pos_iff_ne_zero.mp hpos
  by_contra hnd
  exact hne (padicValNat.eq_zero_of_not_dvd hnd)

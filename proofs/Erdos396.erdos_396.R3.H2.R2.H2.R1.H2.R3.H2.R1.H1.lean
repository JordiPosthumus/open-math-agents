import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1
import Mathlib

/-!
Step `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R1.H1`: if `p ^ a ∣ n + 1` then every `1 ≤ j ≤ a`
satisfies `p ^ j ∣ n + 1`, hence `n % p ^ j = p ^ j - 1` and adding `n` to itself carries out of
position `j`. So the carry positions `1 ≤ j ≤ log p (2n)` number at least `a`.

Credit: @JordiPosthumus
-/

namespace ProofAcard

/-- If `q ∣ n + 1` then `n % q = q - 1`. -/
theorem mod_of_dvd_succ {q n : ℕ} (h : q ∣ n + 1) : n % q = q - 1 := by
  obtain ⟨c, hc⟩ := h
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have hc0 : 1 ≤ c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have hn : n = (q - 1) + q * (c - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_add, Nat.mul_one] at hc
    omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end ProofAcard

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro p a n hp hn hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hsub : Icc 1 a ⊆ (Icc 1 (Nat.log p (2 * n))).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [mem_Icc] at hj
    have hjpow : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    have hmod := ProofAcard.mod_of_dvd_succ hjpow
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hjpow
    have hlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
    have hpj2 : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.one_le hj.1
    rw [mem_filter, mem_Icc, hmod]
    exact ⟨⟨hj.1, hlog⟩, by omega⟩
  simpa using card_le_card hsub

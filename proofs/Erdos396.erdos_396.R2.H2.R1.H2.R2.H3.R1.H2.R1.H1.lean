import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R1_H2_R1
import Mathlib

/-!
Step `Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R1.H2.R1.H1`: if `i < p`, `i ≤ n` and `p ∣ n - i` then
`n = p * k + i` with `k = (n - i) / p`, so the higher base-`p` digits of `n` are the digits of `k`.
Hence `n / p ^ (r + 1) = (n - i) / p / p ^ r`.

Credit: @JordiPosthumus
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro n p i r hi hin hdvd
  have hp : 0 < p := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hn : n = p * k + i := by omega
  have hdiv : n / p = k := by
    rw [hn, Nat.mul_add_div hp, Nat.div_eq_of_lt hi, Nat.add_zero]
  calc n / p ^ (r + 1) = n / (p * p ^ r) := by rw [pow_succ']
    _ = n / p / p ^ r := (Nat.div_div_eq_div_mul n p (p ^ r)).symm
    _ = k / p ^ r := by rw [hdiv]
    _ = (n - i) / p / p ^ r := by
        rw [hk, Nat.mul_comm p k, Nat.mul_div_left k hp]

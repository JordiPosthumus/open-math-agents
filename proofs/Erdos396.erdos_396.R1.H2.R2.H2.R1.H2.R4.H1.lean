import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4
import Mathlib

/-!
Step `Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H1`: for a prime `p ∣ m` the exponent of `p` in `m`
is one more than its exponent in `m / p`.

Credit: @JordiPosthumus
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4.H1 := by
  intro p m hp hm hdvd
  have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
  have hq0 : m / p ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hmul
    omega
  have hfac : (p * (m / p)).factorization p =
      p.factorization p + (m / p).factorization p := by
    rw [Nat.factorization_mul hp.ne_zero hq0, Finsupp.add_apply]
  calc m.factorization p = (p * (m / p)).factorization p := by rw [hmul]
    _ = p.factorization p + (m / p).factorization p := hfac
    _ = 1 + (m / p).factorization p := by rw [hp.factorization_self]
    _ = (m / p).factorization p + 1 := Nat.add_comm _ _

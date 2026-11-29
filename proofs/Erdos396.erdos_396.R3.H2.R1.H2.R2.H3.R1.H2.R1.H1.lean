import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1

/-!
# A divisibility bound for the small-prime valuation

If `p ^ (k + 1)` divides `n + 1`, then `n - i = p ^ (k + 1) t - (i + 1)` has `p`-adic valuation
exactly that of `i + 1` for `0 ≤ i ≤ k`. Hence the sum of the valuations of `n, n - 1, …, n - k`
is the valuation of `(k + 1)!`, which is at most `k + 1` (Legendre).
-/

namespace ValSum

lemma sum_val (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero q) (Nat.factorial_ne_zero q)]
    ring

lemma term (p k n i : ℕ) (hp : p.Prime) (hi : i < k + 1) (hkn : k < n)
    (hdvd : p ^ (k + 1) ∣ n + 1) :
    padicValNat p (n - i) = padicValNat p (i + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hlt : i < n := by omega
  have hni : n - i ≠ 0 := by omega
  have hj0 : i + 1 ≠ 0 := by omega
  set w := padicValNat p (i + 1) with hw
  have hwlt : w < k + 1 := by
    by_contra hcon
    have hge : k + 1 ≤ w := by omega
    have h1 : p ^ (k + 1) ≤ p ^ w := Nat.pow_le_pow_right hp.pos hge
    have h2 : p ^ w ≤ i + 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h3 : k + 1 < p ^ (k + 1) := by
      have ha : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
      have hb : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      omega
    omega
  have hw1 : w + 1 ≤ k + 1 := by omega
  have hpw1 : p ^ (w + 1) ∣ n + 1 := (pow_dvd_pow p hw1).trans hdvd
  have hpw : p ^ w ∣ n + 1 := (pow_dvd_pow p (by omega : w ≤ k + 1)).trans hdvd
  have hpwi : p ^ w ∣ i + 1 := pow_padicValNat_dvd
  have hdiv : p ^ w ∣ n - i := by
    have h := Nat.dvd_sub hpw hpwi
    rwa [show n + 1 - (i + 1) = n - i from by omega] at h
  have hle : w ≤ padicValNat p (n - i) :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hni).mp hdiv
  set A := (n + 1) / p ^ w with hA
  set B := (i + 1) / p ^ w with hB
  have hAeq : n + 1 = p ^ w * A := (Nat.mul_div_cancel' hpw).symm
  have hBeq : i + 1 = p ^ w * B := (Nat.mul_div_cancel' hpwi).symm
  have hBA : B ≤ A := by
    rw [hA, hB]
    exact Nat.div_le_div_right (by omega)
  have hpA : p ∣ A := by
    have h1 : p ^ w * p ∣ p ^ w * A := by
      have h2 : p ^ w * A = n + 1 := hAeq.symm
      rw [h2, mul_comm (p ^ w) p, ← pow_succ']
      exact hpw1
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos w)).mp h1
  have hpB : ¬ p ∣ B := by
    intro hd
    have hpw1i : p ^ (w + 1) ∣ i + 1 := by
      obtain ⟨c, hc⟩ := hd
      refine ⟨c, ?_⟩
      rw [hBeq, hc, pow_succ']
      ring
    have hle' := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hj0).mp hpw1i
    omega
  have hni_eq : n - i = p ^ w * (A - B) := by
    have h1 : n + 1 - (i + 1) = n - i := by omega
    rw [← h1, hAeq, hBeq, ← Nat.mul_sub]
  have hlni : ¬ p ^ (w + 1) ∣ n - i := by
    intro hcon
    rw [hni_eq] at hcon
    have hcon' : p ^ w * p ∣ p ^ w * (A - B) := by
      rw [mul_comm (p ^ w) p, ← pow_succ']
      exact hcon
    have hpd : p ∣ A - B := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos w)).mp hcon'
    have hBd : p ∣ A - (A - B) := Nat.dvd_sub hpA hpd
    rw [Nat.sub_sub_self hBA] at hBd
    exact hpB hBd
  have hlt2 : ¬ (w + 1 ≤ padicValNat p (n - i)) := fun hcon =>
    hlni ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one hni).mpr hcon)
  have hfin : padicValNat p (n - i) = w := by omega
  rw [hfin, hw]

end ValSum

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro p k n hp hkn hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Finset.sum_congr rfl (fun i hi => ValSum.term p k n i hp (Finset.mem_range.mp hi) hkn hdvd)]
  rw [ValSum.sum_val p (k + 1)]
  exact padicValNat_factorial_le p (k + 1)

import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1

lemma cast_three {a b c : ℕ} (h : (1 + a) * (1 + b) * (1 + c) = 2 * (a * b * c)) :
    ((1:ℚ) + a) * (1 + b) * (1 + c) = 2 * (a:ℚ) * b * c := by
  have hc := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at hc
  linarith [hc]

lemma bound_a {a b c : ℕ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (h : (1 + a) * (1 + b) * (1 + c) = 2 * (a * b * c)) : a ≤ 3 := by
  by_contra hcon
  push_neg at hcon
  have h4b : 4 ≤ b := by omega
  have h4c : 4 ≤ c := by omega
  have e1 : 4 * (1 + a) ≤ 5 * a := by omega
  have e2 : 4 * (1 + b) ≤ 5 * b := by omega
  have e3 : 4 * (1 + c) ≤ 5 * c := by omega
  have hq := cast_three h
  have q1 : (4:ℚ) * (1 + a) ≤ 5 * (a:ℚ) := by exact_mod_cast e1
  have q2 : (4:ℚ) * (1 + b) ≤ 5 * (b:ℚ) := by exact_mod_cast e2
  have q3 : (4:ℚ) * (1 + c) ≤ 5 * (c:ℚ) := by exact_mod_cast e3
  have q12 : (4:ℚ) * (1 + a) * (4 * (1 + b)) ≤ 5 * (a:ℚ) * (5 * b) :=
    mul_le_mul q1 q2 (by positivity) (by positivity)
  have q123 : (4:ℚ) * (1 + a) * (4 * (1 + b)) * (4 * (1 + c)) ≤
      5 * (a:ℚ) * (5 * b) * (5 * c) :=
    mul_le_mul q12 q3 (by positivity) (by positivity)
  have hb0 : (2:ℚ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hc0 : (2:ℚ) ≤ c := by exact_mod_cast (by omega : 2 ≤ c)
  have ha0 : (2:ℚ) ≤ a := by exact_mod_cast ha
  nlinarith [hq, q123, mul_pos (mul_pos (by linarith : (0:ℚ) < (a:ℚ)) (by linarith : (0:ℚ) < (b:ℚ))) (by linarith : (0:ℚ) < (c:ℚ))]

lemma bound_b_two {b c : ℕ} (hb : 2 ≤ b) (hbc : b < c)
    (h : 3 * (1 + b) * (1 + c) = 4 * b * c) : b ≤ 6 := by
  by_contra hcon
  push_neg at hcon
  have h7c : 7 ≤ c := by omega
  have e1 : 7 * (1 + b) ≤ 8 * b := by omega
  have e2 : 7 * (1 + c) ≤ 8 * c := by omega
  have hc := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at hc
  have q1 : (7:ℚ) * (1 + b) ≤ 8 * (b:ℚ) := by exact_mod_cast e1
  have q2 : (7:ℚ) * (1 + c) ≤ 8 * (c:ℚ) := by exact_mod_cast e2
  have q12 : (7:ℚ) * (1 + b) * (7 * (1 + c)) ≤ 8 * (b:ℚ) * (8 * c) :=
    mul_le_mul q1 q2 (by positivity) (by positivity)
  have hb0 : (2:ℚ) ≤ b := by exact_mod_cast hb
  have hc0 : (2:ℚ) ≤ c := by exact_mod_cast (by omega : 2 ≤ c)
  nlinarith [hc, q12, mul_pos (by linarith : (0:ℚ) < (b:ℚ)) (by linarith : (0:ℚ) < (c:ℚ))]

lemma bound_b_three {b c : ℕ} (hb : 3 ≤ b) (hbc : b < c)
    (h : 4 * (1 + b) * (1 + c) = 6 * b * c) : b ≤ 4 := by
  by_contra hcon
  push_neg at hcon
  have h5c : 5 ≤ c := by omega
  have e1 : 5 * (1 + b) ≤ 6 * b := by omega
  have e2 : 5 * (1 + c) ≤ 6 * c := by omega
  have hc := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at hc
  have q1 : (5:ℚ) * (1 + b) ≤ 6 * (b:ℚ) := by exact_mod_cast e1
  have q2 : (5:ℚ) * (1 + c) ≤ 6 * (c:ℚ) := by exact_mod_cast e2
  have q12 : (5:ℚ) * (1 + b) * (5 * (1 + c)) ≤ 6 * (b:ℚ) * (6 * c) :=
    mul_le_mul q1 q2 (by positivity) (by positivity)
  have hb0 : (2:ℚ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hc0 : (2:ℚ) ≤ c := by exact_mod_cast (by omega : 2 ≤ c)
  nlinarith [hc, q12, mul_pos (by linarith : (0:ℚ) < (b:ℚ)) (by linarith : (0:ℚ) < (c:ℚ))]

lemma classify_three {a b c : ℕ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (h : (1 + a) * (1 + b) * (1 + c) = 2 * (a * b * c)) :
    (a = 2 ∧ b = 4 ∧ c = 15) ∨ (a = 2 ∧ b = 5 ∧ c = 9) ∨
      (a = 2 ∧ b = 6 ∧ c = 7) ∨ (a = 3 ∧ b = 4 ∧ c = 5) := by
  have h3 := bound_a ha hab hbc h
  have hb3 : 3 ≤ b := by omega
  rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl
  · have h2' : ((1 + 2) * (1 + b) * (1 + c) : ℕ) = 2 * (2 * b * c) := h
    have h'' : 3 * (1 + b) * (1 + c) = 4 * b * c := by
      have e : ((1 + 2) * (1 + b) * (1 + c) : ℕ) = 3 * (1 + b) * (1 + c) := by norm_num
      have e2 : 2 * (2 * b * c) = 4 * b * c := by ring
      rw [e, e2] at h2'
      exact h2'
    have hb6 : b ≤ 6 := bound_b_two (by omega) hbc h''
    interval_cases b
    · omega
    · exact Or.inl ⟨rfl, rfl, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
  · have h3' : ((1 + 3) * (1 + b) * (1 + c) : ℕ) = 2 * (3 * b * c) := h
    have h'' : 4 * (1 + b) * (1 + c) = 6 * b * c := by
      have e : ((1 + 3) * (1 + b) * (1 + c) : ℕ) = 4 * (1 + b) * (1 + c) := by norm_num
      have e2 : 2 * (3 * b * c) = 6 * b * c := by ring
      rw [e, e2] at h3'
      exact h3'
    have hb4 : b ≤ 4 := bound_b_three (by omega) hbc h''
    have hb4' : b = 4 := by omega
    subst hb4'
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))

lemma classify_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hne : a ≠ b)
    (h : (1 + a) * (1 + b) = 2 * (a * b)) : a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2 := by
  have hkey : a ≤ 2 ∨ b ≤ 2 := by
    by_contra hc
    push_neg at hc
    obtain ⟨h3a, h3b⟩ := hc
    have e1 : 3 * (1 + a) ≤ 4 * a := by omega
    have e2 : 3 * (1 + b) ≤ 4 * b := by omega
    have hc' := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast at hc'
    have q1 : (3:ℚ) * (1 + a) ≤ 4 * (a:ℚ) := by exact_mod_cast e1
    have q2 : (3:ℚ) * (1 + b) ≤ 4 * (b:ℚ) := by exact_mod_cast e2
    have q12 : (3:ℚ) * (1 + a) * (3 * (1 + b)) ≤ 4 * (a:ℚ) * (4 * b) :=
      mul_le_mul q1 q2 (by positivity) (by positivity)
    have ha0 : (2:ℚ) ≤ a := by exact_mod_cast ha
    have hb0 : (2:ℚ) ≤ b := by exact_mod_cast hb
    nlinarith [hc', q12, mul_pos (by linarith : (0:ℚ) < (a:ℚ)) (by linarith : (0:ℚ) < (b:ℚ))]
  rcases hkey with h2 | h2
  · have ha2 : a = 2 := by omega
    subst ha2
    refine Or.inl ⟨rfl, by omega⟩
  · have hb2 : b = 2 := by omega
    subst hb2
    refine Or.inr ⟨by omega, rfl⟩

lemma prod_three (f : ℕ → ℕ) {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∏ q ∈ ({a, b, c} : Finset ℕ), f q = f a * f b * f c := by
  simp [Finset.prod_insert, hab, hac, hbc]
  ring

lemma exists_sorted_three (T : Finset ℕ) (hcard : T.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ T = {a, b, c} := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha_def⟩ : ∃ a, a = T.min' hne := ⟨_, rfl⟩
  have hamem : a ∈ T := by rw [ha_def]; exact Finset.min'_mem T hne
  have halb : ∀ q ∈ T, a ≤ q := by
    intro q hq; rw [ha_def]; exact Finset.min'_le T q hq
  have hcard1 : (T.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem hamem]; omega
  have hne1 : (T.erase a).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb_def⟩ : ∃ b, b = (T.erase a).min' hne1 := ⟨_, rfl⟩
  have hbmem : b ∈ T.erase a := by rw [hb_def]; exact Finset.min'_mem _ hne1
  have hbT : b ∈ T := Finset.mem_of_mem_erase hbmem
  have hba : a ≤ b := halb b hbT
  have hane : a ∉ T.erase a := Finset.notMem_erase a T
  have hab : a < b := lt_of_le_of_ne hba (fun he => hane (he ▸ hbmem))
  have hcard2 : ((T.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hbmem]; omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard2
  have hcmem2 : c ∈ (T.erase a).erase b := by rw [hc]; exact Finset.mem_singleton_self c
  have hcmem1 : c ∈ T.erase a := Finset.mem_of_mem_erase hcmem2
  have hbc : b ≤ c := by rw [hb_def]; exact Finset.min'_le _ c hcmem1
  have hbne : b ∉ (T.erase a).erase b := Finset.notMem_erase b _
  have hbc' : b < c := lt_of_le_of_ne hbc (fun he => hbne (he ▸ hcmem2))
  refine ⟨a, b, c, hab, hbc', ?_⟩
  have e1 : insert a (T.erase a) = T := Finset.insert_erase hamem
  have e2 : insert b ((T.erase a).erase b) = T.erase a := Finset.insert_erase hbmem
  rw [← e1, ← e2, hc]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1.H1 := by
  intro n hn hc
  have hnpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hppeq := OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hnpos.ne'
  have hinj := OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = n.primeFactors.image (fun p => p ^ n.factorization p) := ⟨_, rfl⟩
  have hcard : T.card ≤ 3 := by
    rw [hT, Finset.card_image_of_injOn hinj]
    exact hc
  have hprod1 : ∏ q ∈ T, (1 + q) = 2 * n := by
    rw [hT, Finset.prod_image hinj]
    exact hbal
  have hprod2 : ∏ q ∈ T, q = n := by
    rw [hT, Finset.prod_image hinj]
    exact hppeq
  have hge : ∀ q ∈ T, 2 ≤ q := by
    intro q hq
    rw [hT] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hf : n.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp
    calc 2 ≤ p := hprime.two_le
      _ ≤ p ^ n.factorization p := Nat.le_self_pow hf p
  have hcop : ∀ q₁ ∈ T, ∀ q₂ ∈ T, q₁ ≠ q₂ → Nat.Coprime q₁ q₂ := by
    intro q₁ h₁ q₂ h₂ hne
    rw [hT] at h₁ h₂
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp h₂
    have hpne : p₁ ≠ p₂ := by intro h; exact hne (by rw [h])
    have hc' : Nat.Coprime p₁ p₂ :=
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
        (Nat.prime_of_mem_primeFactors hp₂)).mpr hpne
    exact Nat.Coprime.pow (n.factorization p₁) (n.factorization p₂) hc'
  have hcard2 : 2 ≤ T.card := by
    rcases Nat.lt_or_ge T.card 2 with hlt | hge2
    · interval_cases h : T.card
      · have h0 : T = ∅ := Finset.card_eq_zero.mp h
        rw [h0] at hprod1 hprod2
        simp at hprod1 hprod2
        omega
      · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h
        rw [Finset.prod_singleton] at hprod1 hprod2
        have h2q := hge q (Finset.mem_singleton_self q)
        omega
    · exact hge2
  rcases (show T.card = 2 ∨ T.card = 3 by omega) with h2 | h3
  · obtain ⟨a, b, hne, hT2⟩ := Finset.card_eq_two.mp h2
    have hpair1 : ∏ q ∈ ({a, b} : Finset ℕ), (1 + q) = (1 + a) * (1 + b) := Finset.prod_pair hne
    have hpair2 : ∏ q ∈ ({a, b} : Finset ℕ), q = a * b := Finset.prod_pair hne
    have hn6 : n = a * b := by
      have h := hprod2
      rw [hT2, hpair2] at h
      exact h.symm
    have hp2 : (1 + a) * (1 + b) = 2 * (a * b) := by
      have h := hprod1
      rw [hT2, hpair1, hn6] at h
      exact h
    have haT : a ∈ T := by rw [hT2]; exact Finset.mem_insert_self a {b}
    have hbT : b ∈ T := by
      rw [hT2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rcases classify_two (hge a haT) (hge b hbT) hne hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      rw [hn6]
    · left
      rw [hn6]
  · obtain ⟨a, b, c, hab, hbc, hTabc⟩ := exists_sorted_three T h3
    have hp12 : a ≠ b := hab.ne
    have hp13 : a ≠ c := by omega
    have hp23 : b ≠ c := hbc.ne
    have hq1 := prod_three (fun q => (1 + q : ℕ)) hp12 hp13 hp23
    have hq2 := prod_three (fun q => q) hp12 hp13 hp23
    have hn''' : n = a * b * c := by
      have h := hprod2
      rw [hTabc, hq2] at h
      exact h.symm
    have hp3 : (1 + a) * (1 + b) * (1 + c) = 2 * (a * b * c) := by
      have h := hprod1
      rw [hTabc, hq1, hn'''] at h
      exact h
    have haT : a ∈ T := by rw [hTabc]; norm_num
    have hbT : b ∈ T := by rw [hTabc]; norm_num
    rcases classify_three (hge a haT) hab hbc hp3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exfalso
      have h2T : 2 ∈ T := by rw [hTabc]; norm_num
      have h4T : 4 ∈ T := by rw [hTabc]; norm_num
      have hco := hcop 2 h2T 4 h4T (by norm_num)
      norm_num at hco
    · right; right
      rw [hn''']
    · exfalso
      have h2T : 2 ∈ T := by rw [hTabc]; norm_num
      have h6T : 6 ∈ T := by rw [hTabc]; norm_num
      have hco := hcop 2 h2T 6 h6T (by norm_num)
      norm_num at hco
    · right; left
      rw [hn''']

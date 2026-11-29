import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2

open EuclideanGeometry
open scoped Classical

private lemma span_pair_eq_of_mem {p q x y : ℝ²}
    (hx : x ∈ line[ℝ, p, q]) (hy : y ∈ line[ℝ, p, q]) (hxy : x ≠ y) :
    line[ℝ, x, y] = line[ℝ, p, q] := by
  have hdirpq : (line[ℝ, p, q]).direction = ℝ ∙ (q -ᵥ p) := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
  have hdirxy : (line[ℝ, x, y]).direction = ℝ ∙ (y -ᵥ x) := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
  have hmem : y -ᵥ x ∈ ℝ ∙ (q -ᵥ p) := by
    rw [← hdirpq]
    exact AffineSubspace.vsub_mem_direction hy hx
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hxy (vsub_eq_zero_iff_eq.mp hc.symm).symm
  have hspan : ℝ ∙ (y -ᵥ x) = ℝ ∙ (q -ᵥ p) := by
    conv_lhs => rw [← hc]
    exact Submodule.span_singleton_smul_eq (Ne.isUnit hc0) (q -ᵥ p)
  have hdle : (line[ℝ, x, y]).direction = (line[ℝ, p, q]).direction := by
    rw [hdirxy, hdirpq, hspan]
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdle
    ⟨x, left_mem_affineSpan_pair ℝ x y⟩ ?_
  rw [affineSpan_le]
  intro z hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2.H1 := by
  intro S X Y Z hXS hYS hZS B hB
  have wit : ∀ L ∈ B, ∃ x y z : ℝ², x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
      line[ℝ, x, y] = L ∧ x ∈ L ∧ y ∈ L ∧ z ∈ L := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩ := hB L hL
    exact ⟨x, y, z, hXS hx, hYS hy, hZS hz, hxy, hzx, hzy, hLxy,
      hLxy.symm ▸ left_mem_affineSpan_pair ℝ x y,
      hLxy.symm ▸ right_mem_affineSpan_pair ℝ x y, hzL⟩
  have key : ∀ L ∈ B, ∀ L' ∈ B, ∀ a b : ℝ², a ∈ S → b ∈ S →
      a ∈ L → b ∈ L → a ∈ L' → b ∈ L' → a ≠ b → L = L' := by
    intro L hL L' hL' a b haS hbS haL hbL haL' hbL' hab
    obtain ⟨x, y, z, -, -, -, hxy, hzx, hzy, hLxy, hxL, hyL, -⟩ := wit L hL
    obtain ⟨x', y', z', -, -, -, hxy', hzx', hzy', hLxy', hxL', hyL', -⟩ := wit L' hL'
    have ha : a ∈ line[ℝ, x, y] := hLxy.symm ▸ haL
    have hb : b ∈ line[ℝ, x, y] := hLxy.symm ▸ hbL
    have ha' : a ∈ line[ℝ, x', y'] := hLxy'.symm ▸ haL'
    have hb' : b ∈ line[ℝ, x', y'] := hLxy'.symm ▸ hbL'
    have e1 : line[ℝ, a, b] = line[ℝ, x, y] := span_pair_eq_of_mem ha hb hab
    have e2 : line[ℝ, a, b] = line[ℝ, x', y'] := span_pair_eq_of_mem ha' hb' hab
    rw [← hLxy, ← hLxy', ← e1, ← e2]
  have h3pt : ∀ L ∈ B, 3 ≤ (S.filter (fun q => q ∈ L)).card := by
    intro L hL
    obtain ⟨x, y, z, hxS, hyS, hzS, hxy, hzx, hzy, hLxy, hxL, hyL, hzL⟩ := wit L hL
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun q => q ∈ L) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hxS, hxL⟩
      · exact Finset.mem_filter.mpr ⟨hyS, hyL⟩
      · exact Finset.mem_filter.mpr ⟨hzS, hzL⟩
    have hc : ({x, y, z} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hzx]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hzy]), Finset.card_singleton]
    rw [← hc]
    exact Finset.card_le_card hsub
  have hsubS : ∀ (p : ℝ²), p ∈ S → (S.erase p).card = S.card - 1 := fun p hp =>
    Finset.card_erase_of_mem hp
  have part1 : ∀ p ∈ S, 2 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
    intro p hp
    have hdisj : ((B.filter (fun L => p ∈ L)) : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => (S.filter (fun q => q ∈ L)).erase p) := by
      intro L hL L' hL' hne
      have hLf : L ∈ B.filter (fun L => p ∈ L) := hL
      have hLf' : L' ∈ B.filter (fun L => p ∈ L) := hL'
      simp only [Finset.mem_filter] at hLf hLf'
      show Disjoint ((S.filter (fun q => q ∈ L)).erase p) ((S.filter (fun q => q ∈ L')).erase p)
      rw [Finset.disjoint_left]
      intro q hq hq'
      simp only [Finset.mem_erase, Finset.mem_filter] at hq hq'
      obtain ⟨hqp, hqS, hqL⟩ := hq
      obtain ⟨-, -, hqL'⟩ := hq'
      exact hne (key L hLf.1 L' hLf'.1 p q hp hqS hLf.2 hqL hLf'.2 hqL' (Ne.symm hqp))
    have h2 : ∀ L ∈ B.filter (fun L => p ∈ L), 2 ≤ ((S.filter (fun q => q ∈ L)).erase p).card := by
      intro L hL
      have hLf : L ∈ B.filter (fun L => p ∈ L) := hL
      simp only [Finset.mem_filter] at hLf
      have hpL : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hLf.2⟩
      rw [Finset.card_erase_of_mem hpL]
      have := h3pt L hLf.1
      omega
    have h1 : ((B.filter (fun L => p ∈ L)).biUnion
        (fun L => (S.filter (fun q => q ∈ L)).erase p)).card
        = ∑ L ∈ B.filter (fun L => p ∈ L), ((S.filter (fun q => q ∈ L)).erase p).card :=
      Finset.card_biUnion hdisj
    have h3 : ((B.filter (fun L => p ∈ L)).biUnion
        (fun L => (S.filter (fun q => q ∈ L)).erase p)).card ≤ (S.erase p).card := by
      refine Finset.card_le_card ?_
      intro q hq
      simp only [Finset.mem_biUnion] at hq
      obtain ⟨L, hL, hq⟩ := hq
      obtain ⟨hqp, hq2⟩ := Finset.mem_erase.mp hq
      obtain ⟨hqS, -⟩ := Finset.mem_filter.mp hq2
      exact Finset.mem_erase.mpr ⟨hqp, hqS⟩
    calc 2 * (B.filter (fun L => p ∈ L)).card = ∑ L ∈ B.filter (fun L => p ∈ L), 2 := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ L ∈ B.filter (fun L => p ∈ L), ((S.filter (fun q => q ∈ L)).erase p).card :=
          Finset.sum_le_sum h2
      _ = ((B.filter (fun L => p ∈ L)).biUnion
          (fun L => (S.filter (fun q => q ∈ L)).erase p)).card := h1.symm
      _ ≤ (S.erase p).card := h3
      _ = S.card - 1 := hsubS p hp
  refine ⟨part1, ?_⟩
  have hdisj2 : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (S.filter (fun q => q ∈ L)).offDiag) := by
    intro L hL L' hL' hne
    show Disjoint ((S.filter (fun q => q ∈ L)).offDiag) ((S.filter (fun q => q ∈ L')).offDiag)
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hu hu'
    simp only [Finset.mem_offDiag, Finset.mem_filter] at hu hu'
    obtain ⟨⟨haS, haL⟩, ⟨hbS, hbL⟩, hab⟩ := hu
    obtain ⟨⟨-, haL'⟩, ⟨-, hbL'⟩, -⟩ := hu'
    exact hne (key L hL L' hL' a b haS hbS haL hbL haL' hbL' hab)
  have h6 : ∀ L ∈ B, 6 ≤ ((S.filter (fun q => q ∈ L)).offDiag).card := by
    intro L hL
    have hn : 3 ≤ (S.filter (fun q => q ∈ L)).card := h3pt L hL
    have hN : (S.filter (fun q => q ∈ L)).card * (S.filter (fun q => q ∈ L)).card
        - (S.filter (fun q => q ∈ L)).card
        = (S.filter (fun q => q ∈ L)).card * ((S.filter (fun q => q ∈ L)).card - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [Finset.offDiag_card, hN]
    calc 6 = 3 * 2 := by norm_num
      _ ≤ (S.filter (fun q => q ∈ L)).card * ((S.filter (fun q => q ∈ L)).card - 1) :=
          Nat.mul_le_mul hn (by omega)
  have h7 : (B.biUnion (fun L => (S.filter (fun q => q ∈ L)).offDiag)).card ≤ S.offDiag.card := by
    refine Finset.card_le_card ?_
    intro u hu
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter] at hu ⊢
    obtain ⟨L, hL, hu1, hu2, hu3⟩ := hu
    exact ⟨hu1.1, hu2.1, hu3⟩
  have h8 : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  calc 6 * B.card = ∑ L ∈ B, 6 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ L ∈ B, ((S.filter (fun q => q ∈ L)).offDiag).card := Finset.sum_le_sum h6
    _ = (B.biUnion (fun L => (S.filter (fun q => q ∈ L)).offDiag)).card :=
        (Finset.card_biUnion hdisj2).symm
    _ ≤ S.offDiag.card := h7
    _ = S.card * (S.card - 1) := h8

import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2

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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2.H1 := by
  intro S A hA
  have hline : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hmem : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := hA L hL
    simp only [linesWithPointsFor] at hmem
    have heq : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (↑L ∩ (S : Set ℝ²)) := by
      ext x
      simp [Finset.mem_filter, and_comm]
    rw [← Set.ncard_coe_finset (S.filter (fun p => p ∈ L)), heq, hmem.2]
  have rep : ∀ M ∈ A, ∃ p q : ℝ², p ≠ q ∧ line[ℝ, p, q] = M := by
    intro M hM
    have hmem : M ∈ linesWithPointsFor 4 (S : Set ℝ²) := hA M hM
    simp only [linesWithPointsFor] at hmem
    obtain ⟨p, -, q, -, hpq, hpqL⟩ := hmem.1
    exact ⟨p, q, hpq, hpqL⟩
  have hcard : ∀ L ∈ A, ((S.filter (fun p => p ∈ L)).offDiag).card = 12 := by
    intro L hL
    rw [Finset.offDiag_card, hline L hL]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L =>
      (S.filter (fun p => p ∈ L)).offDiag) := by
    intro L hL L' hL' hne
    show Disjoint ((S.filter (fun p => p ∈ L)).offDiag) ((S.filter (fun p => p ∈ L')).offDiag)
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hu hu'
    simp only [Finset.mem_offDiag, Finset.mem_filter] at hu hu'
    obtain ⟨⟨hxS, hxL⟩, ⟨hyS, hyL⟩, hxy⟩ := hu
    obtain ⟨⟨hxS', hxL'⟩, ⟨hyS', hyL'⟩, -⟩ := hu'
    obtain ⟨p, q, hpq, hpqL⟩ := rep L hL
    obtain ⟨p', q', hpq', hpqL'⟩ := rep L' hL'
    rw [← hpqL] at hxL hyL
    rw [← hpqL'] at hxL' hyL'
    have e1 : line[ℝ, x, y] = L := by
      rw [← hpqL]
      exact span_pair_eq_of_mem hxL hyL hxy
    have e2 : line[ℝ, x, y] = L' := by
      rw [← hpqL']
      exact span_pair_eq_of_mem hxL' hyL' hxy
    exact hne (e1.symm.trans e2)
  have h1 : (A.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag)).card
      = ∑ L ∈ A, ((S.filter (fun p => p ∈ L)).offDiag).card := Finset.card_biUnion hdisj
  have h2 : ∑ L ∈ A, ((S.filter (fun p => p ∈ L)).offDiag).card = 12 * A.card := by
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have h3 : (A.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag)).card ≤ S.offDiag.card := by
    refine Finset.card_le_card ?_
    intro u hu
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter] at hu ⊢
    obtain ⟨L, hL, hu1, hu2, hne⟩ := hu
    exact ⟨hu1.1, hu2.1, hne⟩
  rw [Finset.offDiag_card] at h3
  calc 12 * A.card = (A.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag)).card := by
        rw [h1, h2]
    _ ≤ S.card * S.card - S.card := h3

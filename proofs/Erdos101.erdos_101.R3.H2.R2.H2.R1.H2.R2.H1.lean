import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2

open scoped EuclideanGeometry

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2.H1 := by
  intro S A hA
  classical
  have hcard : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := fun L hL =>
    OMA.R_Erdos101_erdos_101_R3_H2_R2.four_card (hA L hL)
  have hpair : ∀ L ∈ A, ∀ L' ∈ A, ∀ p q : ℝ²,
      (p, q) ∈ (S.filter (fun p => p ∈ L)).offDiag →
      (p, q) ∈ (S.filter (fun p => p ∈ L')).offDiag → L = L' := by
    intro L hL L' hL' p q h1 h2
    rw [Finset.mem_offDiag] at h1 h2
    obtain ⟨hp1, hq1, hne⟩ := h1
    obtain ⟨hp2, hq2, -⟩ := h2
    have hpL : p ∈ L := (Finset.mem_filter.mp hp1).2
    have hqL : q ∈ L := (Finset.mem_filter.mp hq1).2
    have hpL' : p ∈ L' := (Finset.mem_filter.mp hp2).2
    have hqL' : q ∈ L' := (Finset.mem_filter.mp hq2).2
    obtain ⟨⟨a, ha, b, hb, hab, hEq⟩, -⟩ := hA L hL
    obtain ⟨⟨a', ha', b', hb', hab', hEq'⟩, -⟩ := hA L' hL'
    have hpab : p ∈ affineSpan ℝ ({a, b} : Set ℝ²) := by rw [hEq]; exact hpL
    have hqab : q ∈ affineSpan ℝ ({a, b} : Set ℝ²) := by rw [hEq]; exact hqL
    have hpab' : p ∈ affineSpan ℝ ({a', b'} : Set ℝ²) := by rw [hEq']; exact hpL'
    have hqab' : q ∈ affineSpan ℝ ({a', b'} : Set ℝ²) := by rw [hEq']; exact hqL'
    have h1' : affineSpan ℝ ({p, q} : Set ℝ²) = L := by
      rw [← hEq]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpab hqab hne
    have h2' : affineSpan ℝ ({p, q} : Set ℝ²) = L' := by
      rw [← hEq']
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpab' hqab' hne
    rw [← h1', h2']
  have hbunion := Finset.card_biUnion (s := A)
    (t := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun p => p ∈ L)).offDiag) (by
      intro L hL L' hL' hne
      refine Finset.disjoint_left.mpr ?_
      intro x hx hx'
      exact hne (hpair L hL L' hL' x.1 x.2 hx hx'))
  have hmem : ∀ L ∈ A, ((S.filter (fun p => p ∈ L)).offDiag).card = 12 := by
    intro L hL
    rw [Finset.offDiag_card, hcard L hL]
  have hsum : ∑ L ∈ A, ((S.filter (fun p => p ∈ L)).offDiag).card = 12 * A.card := by
    rw [Finset.sum_congr rfl hmem, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have hsub : A.biUnion (fun L : AffineSubspace ℝ ℝ² =>
      (S.filter (fun p => p ∈ L)).offDiag) ⊆ S.offDiag := by
    intro x hx
    obtain ⟨L, hL, hxL⟩ := Finset.mem_biUnion.mp hx
    exact Finset.offDiag_mono (Finset.filter_subset _ _) hxL
  have hle := Finset.card_le_card hsub
  rw [hbunion, hsum, Finset.offDiag_card] at hle
  exact hle

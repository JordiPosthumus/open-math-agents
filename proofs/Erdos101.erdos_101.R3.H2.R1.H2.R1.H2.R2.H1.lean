import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2
import Mathlib

open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro S A hA
  have hline : ∀ L ∈ A, ∃ p ∈ (S : Set ℝ²), ∃ q ∈ (S : Set ℝ²),
      ∃ (_ : p ≠ q), affineSpan ℝ ({p, q} : Set ℝ²) = L := by
    intro L hL
    have h := hA L hL
    simp only [linesWithPointsFor, Set.mem_ofPred_eq] at h
    exact h.1
  have h4 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have h := hA L hL
    simp only [linesWithPointsFor, Set.mem_ofPred_eq] at h
    have hcoe : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
        (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p
      simp [and_comm]
    rw [← Set.ncard_coe_finset (S.filter (fun p => p ∈ L)), hcoe]
    exact h.2
  have hPcard : ∀ L ∈ A, 12 ≤ ((S.filter fun p => p ∈ L).offDiag).card := by
    intro L hL
    rw [Finset.offDiag_card, h4 L hL]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (S.filter fun p => p ∈ L).offDiag) := by
    intro L hL L' hL' hLL
    show Disjoint ((S.filter fun p => p ∈ L).offDiag) ((S.filter fun p => p ∈ L').offDiag)
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [Finset.mem_offDiag] at hz hz'
    simp only [Finset.mem_filter] at hz hz'
    obtain ⟨hp, hpS, hq, hqS, hpq, hspan⟩ := hline L hL
    obtain ⟨hp', hpS', hq', hqS', hpq', hspan'⟩ := hline L' hL'
    have e1 : affineSpan ℝ ({z.1, z.2} : Set ℝ²) = L := by
      rw [← hspan]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        (by show z.1 ∈ line[ℝ, hp, hq]; rw [hspan]; exact hz.1.2)
        (by show z.2 ∈ line[ℝ, hp, hq]; rw [hspan]; exact hz.2.1.2) hz.2.2
    have e2 : affineSpan ℝ ({z.1, z.2} : Set ℝ²) = L' := by
      rw [← hspan']
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        (by show z.1 ∈ line[ℝ, hp', hq']; rw [hspan']; exact hz'.1.2)
        (by show z.2 ∈ line[ℝ, hp', hq']; rw [hspan']; exact hz'.2.1.2) hz.2.2
    exact hLL (e1.symm.trans e2)
  have hsub : A.biUnion (fun L => (S.filter fun p => p ∈ L).offDiag) ⊆ S.offDiag := by
    intro z hz
    obtain ⟨L, hL, hzL⟩ := Finset.mem_biUnion.mp hz
    rw [Finset.mem_offDiag] at hzL ⊢
    simp only [Finset.mem_filter] at hzL
    exact ⟨hzL.1.1, hzL.2.1.1, hzL.2.2⟩
  calc 12 * A.card = ∑ L ∈ A, 12 := by simp [Finset.sum_const, mul_comm]
    _ ≤ ∑ L ∈ A, ((S.filter fun p => p ∈ L).offDiag).card := Finset.sum_le_sum hPcard
    _ = (A.biUnion (fun L => (S.filter fun p => p ∈ L).offDiag)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := Finset.offDiag_card (s := S)

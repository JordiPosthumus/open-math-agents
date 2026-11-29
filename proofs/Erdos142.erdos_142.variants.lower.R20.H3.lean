import OMAReductions.R_Erdos142_erdos_142_variants_lower_R20
import Mathlib

/-!
# A set free of two-term progressions has at most one element

`Erdos142.r 2 N` is the largest size of a subset of `{1, ..., N}` containing no
non-trivial arithmetic progression of length two. Any two distinct elements `x < y`
of such a set form the two-term progression `{x, y}` (with difference `y - x ≠ 0`),
so a two-term-free subset of `Finset.Icc 1 N` has at most one element and the
supremum of their cardinalities is at most one. This is step `H3` of reduction
`Erdos142.erdos_142.variants.lower.R20` (the elementary length-two regime of the
little-o bound).
-/

-- Credit: @JordiPosthumus

open Erdos142

lemma empty_two_free : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree 2 := by
  intro t ht hAP
  have ht' : t = ∅ := Set.eq_empty_of_subset_empty (by simpa using ht)
  subst ht'
  exact (Set.not_isAPOfLength_empty (by decide) hAP).elim

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R20.H3 := by
  intro N
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, by simp, empty_two_free, Finset.card_empty⟩
  · rintro m ⟨S, -, hfree, rfl⟩
    by_contra! hc
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hc
    have noPair {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : False := by
      have hs : ({x, y} : Set ℕ) ⊆ (S : Set ℕ) :=
        Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩
      exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hfree _ hs (Nat.isAPOfLength_pair hxy))
    exact (lt_or_gt_of_ne hne).elim (noPair ha hb) (noPair hb ha)

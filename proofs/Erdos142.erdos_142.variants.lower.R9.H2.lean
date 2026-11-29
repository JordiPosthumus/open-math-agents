import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9

/-!
Monotonicity of the extremal size of a `k`-term-progression-free subset of `{1, ..., N}` in the
interval length `N`: a progression-free subset of `{1, ..., M}` is a progression-free subset of
`{1, ..., N}` whenever `M <= N`, so the supremum of the admissible cardinalities grows with `N`.

Credit: @JordiPosthumus
-/

namespace Erdos142R9Mono

/-- The empty finset is free of `k`-term progressions for every `k`. -/
lemma free_empty (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  have h0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
  have hc := hAP.card
  rw [h0] at hc
  simp at hc
  have hk : k = 0 := by exact_mod_cast hc.symm
  rw [hk]
  simp

/-- Every admissible cardinality for `{1, ..., N}` is at most `r k N`. -/
lemma card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N := by
  rw [Erdos142.r, Set.IsAPOfLengthFree.maxCard]
  refine le_csSup ⟨N, ?_⟩ ⟨S, hS, hf, rfl⟩
  rintro b ⟨T, hT, -, rfl⟩
  have h1 : T.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hT
  have h2 : (Finset.Icc 1 N).card = N := Nat.card_Icc 1 N
  omega

/-- `r k` is monotone in the interval length. -/
lemma mono (k M N : ℕ) (hMN : M ≤ N) : Erdos142.r k M ≤ Erdos142.r k N := by
  rw [Erdos142.r, Set.IsAPOfLengthFree.maxCard]
  apply csSup_le
  · exact ⟨0, ∅, by simp, free_empty k, by simp⟩
  · rintro c ⟨S, hS, hf, rfl⟩
    exact card_le_maxCard (S := S) (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

end Erdos142R9Mono

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9.H2 := by
  intro k hk
  exact fun M N hMN => Erdos142R9Mono.mono k M N hMN

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R6
import Mathlib

/-!
# A linear map into `A × A`: counting pairs with both sums in `A`

The filtered set of pairs `(x, y)` with `x + y ∈ A` and `x + 2y ∈ A` maps into `A × A` by
`(x, y) ↦ (x + y, x + 2y)`. That map is injective, since `x = 2(x + y) - (x + 2y)` and
`y = (x + 2y) - (x + y)`. So `Finset.card_le_card_of_injOn` bounds the count by
`(A ×ˢ A).card = A.card ^ 2`. Pigeonhole counting, nothing else.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R6.H2 := by
  intro N A
  have hmap : Set.MapsTo (fun p : ℕ × ℕ => (p.1 + p.2, p.1 + 2 * p.2))
      ↑((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)) ↑(A ×ˢ A) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨hx.2.1, hx.2.2⟩
  have hinj : ∀ a ∈ (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A),
      ∀ b ∈ (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A),
      (a.1 + a.2, a.1 + 2 * a.2) = (b.1 + b.2, b.1 + 2 * b.2) → a = b := by
    intro a _ b _ hab
    have h1 : a.1 + a.2 = b.1 + b.2 := congrArg Prod.fst hab
    have h2 : a.1 + 2 * a.2 = b.1 + 2 * b.2 := congrArg Prod.snd hab
    have h3 : a.2 = b.2 := by omega
    have h4 : a.1 = b.1 := by omega
    exact Prod.ext h4 h3
  calc ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card
      ≤ (A ×ˢ A).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = A.card ^ 2 := by rw [Finset.card_product, sq]

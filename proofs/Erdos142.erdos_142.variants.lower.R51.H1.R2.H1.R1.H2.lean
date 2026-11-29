import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1.H2 := by
  intro S q hq c
  obtain ⟨t₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q))
    (fun t => (S.filter (fun x => c x = t)).card) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  refine ⟨t₀, ?_⟩
  have hsum : S.card = ∑ t : Fin q, (S.filter (fun x => c x = t)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (s := S) (f := c)
      (t := (Finset.univ : Finset (Fin q))) (fun x _ => Finset.mem_univ (c x))
  have hle : ∑ t : Fin q, (S.filter (fun x => c x = t)).card
      ≤ q * (S.filter (fun x => c x = t₀)).card := by
    calc ∑ t : Fin q, (S.filter (fun x => c x = t)).card
        ≤ ∑ _t : Fin q, (S.filter (fun x => c x = t₀)).card :=
          Finset.sum_le_sum (fun t _ => hmax t (Finset.mem_univ t))
      _ = q * (S.filter (fun x => c x = t₀)).card := by
          simp [Finset.sum_const, Finset.card_univ]
  omega

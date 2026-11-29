import OMAStatements.S_mo_217396

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217396.main) := by
  intro h
  have hconv : ConvexOn ℝ (Set.Icc (-1 : Fin 2 → ℝ) 1) (fun v : Fin 2 → ℝ => (v 0 + v 1) ^ 2) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg ((x 0 + x 1) - (y 0 + y 1)), mul_nonneg ha hb]
  have hx : ∀ i : Fin 2, (![(-1 : ℝ), 1] : Fin 2 → ℝ) i = 1 ∨ (![(-1 : ℝ), 1] : Fin 2 → ℝ) i = -1 := by
    intro i
    fin_cases i <;> simp
  have hy : ∀ i : Fin 2, (![(1 : ℝ), -1] : Fin 2 → ℝ) i = 1 ∨ (![(1 : ℝ), -1] : Fin 2 → ℝ) i = -1 := by
    intro i
    fin_cases i <;> simp
  have hv := h 2 (fun v : Fin 2 → ℝ => (v 0 + v 1) ^ 2) hconv ![(-1 : ℝ), 1] ![(1 : ℝ), -1] hx hy
  simp [Pi.sup_apply, Pi.inf_apply] at hv
  norm_num at hv

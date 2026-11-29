import OMAStatements.S_mo_359217

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359217.main) := by
  intro h
  have h3 := h 3 (by norm_num)
  have hN : OMA.S_mo_359217.N 3 = 2 := by decide +kernel
  have hf : OMA.S_mo_359217.formula 3 = 3 := by decide +kernel
  omega

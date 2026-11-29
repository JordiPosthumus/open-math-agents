import OMAStatements.S_oeis_a378419

-- Problem: https://lefttosolve.com/p/oeis-a378419
-- Upstream: formal-conjectures statements/oeis-a378419.lean:0 (declaration OMA.S_oeis_a378419.main)
-- Credit: @JordiPosthumus (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a378419.main := by
  intro n hn
  have h : ¬ n ∈ Finset.Icc 1 21 := by
    simp only [Finset.mem_Icc]
    omega
  simp [OMA.S_oeis_a378419.a, h]

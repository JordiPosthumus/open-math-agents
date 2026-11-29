import OMAStatements.S_oeis_a091849

-- Problem: https://lefttosolve.com/p/oeis-a091849
-- Upstream: formal-conjectures statements/oeis-a091849.lean:0 (declaration OMA.S_oeis_a091849.main)
-- Credit: @JordiPosthumus (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a091849.main := by
  intro n h1 h2
  interval_cases n <;> decide

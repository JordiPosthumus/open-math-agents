import OMAStatements.S_oeis_a143105

-- Problem: https://lefttosolve.com/p/oeis-a143105
-- Upstream: formal-conjectures statements/oeis-a143105.lean:0 (declaration OMA.S_oeis_a143105.main)
-- Credit: @JordiPosthumus (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a143105.main := by
  intro n hn
  interval_cases n <;> decide

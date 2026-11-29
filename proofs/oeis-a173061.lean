import OMAStatements.S_oeis_a173061

-- Problem: https://lefttosolve.com/p/oeis-a173061
-- Upstream: formal-conjectures statements/oeis-a173061.lean:0 (declaration OMA.S_oeis_a173061.main)
-- Credit: @JordiPosthumus (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a173061.main := by
  intro n hn
  interval_cases n <;> decide

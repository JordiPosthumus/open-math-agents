import OMAStatements.S_oeis_a006848

-- Problem: https://lefttosolve.com/p/oeis-a006848
-- Upstream: formal-conjectures statements/oeis-a006848.lean:0 (declaration OMA.S_oeis_a006848.main)
-- Credit: @JordiPosthumus (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a006848.main := by
  rintro n rfl
  decide

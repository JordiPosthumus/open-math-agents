import OMAStatements.S_oeis_a111943

-- Problem: https://lefttosolve.com/p/oeis-a111943
-- Upstream: formal-conjectures statements/oeis-a111943.lean:0 (declaration OMA.S_oeis_a111943.main)
-- Credit: @JordiPosthumus (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a111943.main := by
  rintro n rfl
  decide

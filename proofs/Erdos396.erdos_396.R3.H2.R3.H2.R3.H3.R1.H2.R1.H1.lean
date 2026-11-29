import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1
import Mathlib

/-!
# Downward closure in `k` of the Erdős 396 valuation criterion

Step `Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H1`. If at every prime `p` the total
valuation of `n, n - 1, ..., n - k` is at most `v_p(C(2n, n))`, then the same holds for every
`k' ≤ k`: the sum over `range (k' + 1)` is a sub-sum of the sum over `range (k + 1)` and all
terms are non-negative, while the right-hand side does not depend on `k`.

Credit: @JordiPosthumus
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1.H1 := by
  intro k k' n hkk h p hp
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (h p hp)
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  · intro i _ _
    exact Nat.zero_le _

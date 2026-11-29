import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1
import Mathlib

/-!
Step `Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2.R1.H2`: each line of `A` is a four-point line for
`S`, i.e. it carries exactly four points of `S`, so the total number of incidences between `S` and
`A`, counted line by line, is `4 * A.card`.

Credit: @JordiPosthumus
-/

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1.H2 := by
  intro S A hA
  have h4 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hlt : (↑L ∩ (S : Set ℝ²)).ncard = 4 := (hA L hL).2
    have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
        (↑L ∩ (S : Set ℝ²)) := by
      ext p
      simp only [Finset.mem_filter, Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe]
      exact and_comm
    rw [← hset] at hlt
    rw [Set.ncard_eq_toFinset_card _ (Finset.finite_toSet _)] at hlt
    simpa using hlt
  calc ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card = ∑ _L ∈ A, 4 :=
        Finset.sum_congr rfl h4
    _ = 4 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

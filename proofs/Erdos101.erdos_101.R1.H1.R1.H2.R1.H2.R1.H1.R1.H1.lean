import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Subcritical interpolation by rank-nullity

For a finite planar set `V` with `V.card < finrank ℝ (Dual ℝ (restrictTotalDegree (Fin 2) ℝ e))`
the evaluation map `P ↦ (p ↦ eval p P)` into `↥V → ℝ` cannot be injective, because the dual
space of `restrictTotalDegree (Fin 2) ℝ e` has the same finite dimension as the space itself
while `finrank ℝ (↥V → ℝ) = V.card`. A nonzero kernel element is the required polynomial.

Credit: @JordiPosthumus
-/

namespace ProofB2
open MvPolynomial EuclideanGeometry
open scoped Classical

lemma subcritical_interpolation (e : ℕ) (V : Finset ℝ²)
    (hcard : V.card < Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ)) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
      ∀ p ∈ V, eval (fun i => p i) G = 0 := by
  classical
  let Φ : ↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] (↥V → ℝ) :=
    { toFun := fun P p => eval (fun i => ((p : ↥V) : ℝ²) i) (P : MvPolynomial (Fin 2) ℝ)
      map_add' := by
        intro P Q
        funext p
        simp
      map_smul' := by
        intro c P
        funext p
        simp }
  have hdual : Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ)
      = Module.finrank ℝ ↥(restrictTotalDegree (Fin 2) ℝ e) := Subspace.dual_finrank_eq
  have htarget : Module.finrank ℝ (↥V → ℝ) = V.card := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  have hnotinj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [htarget, ← hdual] at hle
    omega
  have hker : LinearMap.ker Φ ≠ ⊥ := fun h => hnotinj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨(P : MvPolynomial (Fin 2) ℝ), ?_, ?_, ?_⟩
  · intro h
    exact hP0 (Subtype.ext h)
  · exact (mem_restrictTotalDegree _ _ _).mp P.property
  · intro p hp
    have h := congrFun (LinearMap.mem_ker.mp hP) (⟨p, hp⟩ : ↥V)
    exact h

end ProofB2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  ProofB2.subcritical_interpolation

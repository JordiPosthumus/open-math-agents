import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2

/-! Step `Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R2.H2`: univariate Bezout restriction along a line. -/

open MvPolynomial Polynomial
open scoped Polynomial

namespace OMA

lemma oma_eval_aeval_of_eval_eq (F : MvPolynomial (Fin 2) ℝ) (f : Fin 2 → ℝ[X]) (g : Fin 2 → ℝ)
    (t : ℝ) (h : ∀ i, Polynomial.eval t (f i) = g i) :
    Polynomial.eval t (MvPolynomial.aeval f F) = MvPolynomial.eval g F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => rw [map_add, Polynomial.eval_add, ha, hb, MvPolynomial.eval_add]
  | mul_X a n ha =>
      rw [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, h n, MvPolynomial.eval_mul,
        MvPolynomial.eval_X, ha]

lemma oma_line_eval (F : MvPolynomial (Fin 2) ℝ) (p v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Polynomial.eval t
        (MvPolynomial.aeval (fun i => Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) F)
      = MvPolynomial.eval (fun i => p i + t * v i) F := by
  refine oma_eval_aeval_of_eval_eq F _ _ t (fun i => ?_)
  simp
  ring

lemma oma_natDegree_line_le (F : MvPolynomial (Fin 2) ℝ) (p v : EuclideanSpace ℝ (Fin 2)) :
    (MvPolynomial.aeval (fun i => Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) F).natDegree
      ≤ F.totalDegree := by
  set f : Fin 2 → ℝ[X] := fun i => Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X with hf
  have hfdeg : ∀ i, (f i).natDegree ≤ 1 := by
    intro i
    have h1 : (Polynomial.C (p i)).natDegree ≤ 1 := by rw [Polynomial.natDegree_C]; omega
    have h2 : (Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X, Polynomial.natDegree_C]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  have key : ∀ m ∈ F.support,
      (MvPolynomial.aeval f (MvPolynomial.monomial m (MvPolynomial.coeff m F))).natDegree
        ≤ F.totalDegree := by
    intro m hm
    by_cases hc : MvPolynomial.coeff m F = 0
    · simp [hc]
    · rw [MvPolynomial.aeval_monomial]
      change (Polynomial.C (MvPolynomial.coeff m F) * (m.prod fun i k => f i ^ k)).natDegree
        ≤ F.totalDegree
      rw [Polynomial.natDegree_C_mul hc]
      rw [Finsupp.prod_fintype _ _ (by intro i; simp)]
      refine (Polynomial.natDegree_prod_le Finset.univ (fun i : Fin 2 => f i ^ m i)).trans ?_
      have step : ∀ i : Fin 2, (f i ^ m i).natDegree ≤ m i := by
        intro i
        refine (Polynomial.natDegree_pow_le).trans ?_
        simpa using Nat.mul_le_mul_left (m i) (hfdeg i)
      calc ∑ i : Fin 2, (f i ^ m i).natDegree ≤ ∑ i : Fin 2, m i := Finset.sum_le_sum fun i _ => step i
        _ = m.sum (fun i k => k) := by rw [Finsupp.sum_fintype (h := by intro i; simp)]
        _ ≤ F.totalDegree := MvPolynomial.le_totalDegree hm
  conv_lhs =>
    rw [MvPolynomial.as_sum F]
    rw [map_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le F.support
    (fun m => MvPolynomial.aeval f (MvPolynomial.monomial m (MvPolynomial.coeff m F))) key

end OMA

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro d F hF p v t0 ht R
  set f : Fin 2 → ℝ[X] := fun i => Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X with hf
  set P : ℝ[X] := MvPolynomial.aeval f F with hP
  have hev : ∀ t : ℝ, Polynomial.eval t P = MvPolynomial.eval (fun i => p i + t * v i) F := by
    intro t
    rw [hP]
    simpa [hf] using OMA.oma_line_eval F p v t
  have hne : P ≠ 0 := by
    intro h
    have h1 := hev t0
    rw [h] at h1
    simp at h1
    exact ht h1.symm
  have hsub : (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p i + t * v i) F = 0)).val
      ⊆ P.roots := by
    intro t ht'
    rw [Finset.mem_val, Finset.mem_filter] at ht'
    rw [Polynomial.mem_roots hne]
    show Polynomial.eval t P = 0
    rw [hev t]
    exact ht'.2
  calc (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p i + t * v i) F = 0)).card
      ≤ P.natDegree := Polynomial.card_le_degree_of_subset_roots hsub
    _ ≤ F.totalDegree := by rw [hP]; simpa [hf] using OMA.oma_natDegree_line_le F p v
    _ ≤ d := hF

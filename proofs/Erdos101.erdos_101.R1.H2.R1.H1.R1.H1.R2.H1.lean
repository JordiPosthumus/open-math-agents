import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2

/-!
# First-coordinate fibre cap and cubic Cauchy-Schwarz cherry energy

We prove `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2.H1`: line injectivity caps every
first-coordinate fibre of `T` at `|S|`, and Cauchy-Schwarz turns the density bound
`δ |S|² ≤ #T` into the cubic energy bound `δ² |S|³ ≤ ∑ x, (#fibre x)²`.
-/

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro δ hδ S T hinj hT
  constructor
  · intro x
    have hmaps : Set.MapsTo (fun e : S × S × S => e.2.1)
        ↑(T.filter (fun e => e.1 = x)) ↑(Finset.univ : Finset S) := by
      intro e _
      simp
    have hinj' : Set.InjOn (fun e : S × S × S => e.2.1)
        ↑(T.filter (fun e => e.1 = x)) := by
      intro e he e' he' heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at he he'
      obtain ⟨heT, he1⟩ := he
      obtain ⟨he'T, he'1⟩ := he'
      apply hinj heT he'T
      show line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)]
      have h1 : (e.1 : ℝ²) = (e'.1 : ℝ²) := by rw [he1, he'1]
      have h2 : (e.2.1 : ℝ²) = (e'.2.1 : ℝ²) := by simpa using congrArg Subtype.val heq
      rw [h1, h2]
    have hcard := Finset.card_le_card_of_injOn (fun e : S × S × S => e.2.1) hmaps hinj'
    simpa using hcard
  · set f : S → ℝ := fun y => ((T.filter (fun e => e.1 = y)).card : ℝ) with hfdef
    have hpart : (T.card : ℝ) = ∑ y : S, f y := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := T)
        (f := fun e : S × S × S => e.1) (t := (Finset.univ : Finset S)) (fun a _ => by simp)
      rw [hfib]
      push_cast
      simp [f]
    have hcs : (∑ y : S, f y) ^ 2 ≤ (S.card : ℝ) * ∑ y : S, (f y) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S)) (f := f)
      simpa [Finset.card_univ, Fintype.card_coe] using h
    have hA : δ * (S.card : ℝ) ^ 2 ≤ ∑ y : S, f y := by
      rw [← hpart]
      exact hT
    rcases Nat.eq_zero_or_pos S.card with hc | hc
    · have hc0 : (S.card : ℝ) = 0 := by exact_mod_cast hc
      rw [hc0]
      have hnn : (0 : ℝ) ≤ ∑ y : S, (f y) ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
      have hzero : δ ^ 2 * (0 : ℝ) ^ 3 = 0 := by norm_num
      rw [hzero]
      exact hnn
    · have hcpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hc
      have hsq : (δ * (S.card : ℝ) ^ 2) ^ 2 ≤ (∑ y : S, f y) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA 2
      have hkey : δ ^ 2 * (S.card : ℝ) ^ 4 ≤ (S.card : ℝ) * ∑ y : S, (f y) ^ 2 := by
        calc δ ^ 2 * (S.card : ℝ) ^ 4 = (δ * (S.card : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ (∑ y : S, f y) ^ 2 := hsq
          _ ≤ (S.card : ℝ) * ∑ y : S, (f y) ^ 2 := hcs
      have hmul : δ ^ 2 * (S.card : ℝ) ^ 3 * (S.card : ℝ)
          ≤ (∑ y : S, (f y) ^ 2) * (S.card : ℝ) := by
        calc δ ^ 2 * (S.card : ℝ) ^ 3 * (S.card : ℝ) = δ ^ 2 * (S.card : ℝ) ^ 4 := by ring
          _ ≤ (S.card : ℝ) * ∑ y : S, (f y) ^ 2 := hkey
          _ = (∑ y : S, (f y) ^ 2) * (S.card : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hcpos

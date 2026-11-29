import FormalConjectures.Millennium.BSD

-- Reduction WeierstrassCurve.Affine.NumberField.strongBSD.R1 of the Birch and Swinnerton-Dyer (BSD)
-- Conjecture -- strong BSD over an arbitrary number field K.
-- Each H becomes its own step once this file is accepted; proving all of them closes the problem.
--
-- `StrongBSD E` (BSD.lean line 84) is, by definition, the conjunction inside an existential over a
-- meromorphic continuation L of the L-function of
--   HasMeromorphicContinuation E L
--   && meromorphicOrderAt L 1 = finrank Z E.Point
--   && Finite E.tateShafarevich
--   && meromorphicTrailingCoeffAt L 1 = bsdQuotient E.
-- The four hypotheses below are exactly the four conjuncts, one per hypothesis. Each is an
-- independently meaningful statement and none mentions the target, `main`, or another H:
--   H1 existence of the meromorphic continuation. Over a general number field this is NOT known -- it is the Hasse--Weil conjecture, the honest place to cut (modularity:
--      Wiles--Taylor, Breuil--Conrad--Diamond--Taylor).
--   H2 finiteness of the Tate--Shafarevich group. Open.
--   H3 the order of vanishing at s = 1 is the algebraic rank. This is the content of WEAK BSD.
--   H4 the leading coefficient is the BSD quotient. This is the content of STRONG BSD:
--      L^(r)(E,1)/r! = #Sha * Omega * R * prod c_p / (#E_tor)^2.
-- H3 and H4 are quantified over EVERY meromorphic continuation. They are therefore not
-- convention-dependent and do not smuggle in existence -- that is H1's job; by
-- HasseWeil.HasMeromorphicContinuation.unique any two continuations agree, so both are statements
-- about the L-function itself. `main` assembles the four conjuncts and is pure logic.
--

namespace OMA.R_WeierstrassCurve_Affine_NumberField_strongBSD_R1

open WeierstrassCurve.Affine

/-- The L-function of `E` admits a meromorphic continuation to `ℂ`. -/
def H1 : Prop :=
  ∀ {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Finiteness of the Tate--Shafarevich group. -/
def H2 : Prop :=
  ∀ {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic], Finite E.tateShafarevich

/-- Weak BSD: the order of vanishing of `L` at `s = 1` is the algebraic rank. -/
def H3 : Prop :=
  ∀ {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

/-- Strong BSD: the leading coefficient of `L` at `s = 1` is the BSD quotient. -/
def H4 : Prop :=
  ∀ {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
      meromorphicTrailingCoeffAt L 1 = NumberField.bsdQuotient E

universe u

theorem main : H1.{u} → H2.{u} → H3.{u} → H4.{u} →
    type_of% @WeierstrassCurve.Affine.NumberField.strongBSD.{u} := by
  intro h1 h2 h3 h4
  refine fun {K : Type u} [Field K] [NumberField K] [DecidableEq K]
      (E : WeierstrassCurve.Affine K) [E.IsElliptic] => ?_
  obtain ⟨L, hL⟩ := h1 E
  exact ⟨L, hL, h3 E L hL, h2 E, h4 E L hL⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_strongBSD_R1

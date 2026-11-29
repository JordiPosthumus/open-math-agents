import FormalConjectures.Millennium.BSD

-- Reduction WeierstrassCurve.Affine.NumberField.strongBSD.R1 of the Birch and Swinnerton-Dyer
-- (BSD) Conjecture -- strong BSD over an arbitrary number field K.
-- Each H becomes its own step once this file is accepted; proving all of them closes the problem.
--
-- `StrongBSD E` (BSD.lean line 84) is by definition the conjunction, inside an existential over a
-- meromorphic continuation L of the L-function, of
--   HasMeromorphicContinuation E L
--   && meromorphicOrderAt L 1 = finrank Z E.Point
--   && Finite E.tateShafarevich
--   && meromorphicTrailingCoeffAt L 1 = bsdQuotient E.
-- Each conjunct is independently meaningful, so we split it one hypothesis per conjunct,
-- plus Mordell-Weil:
--   H1 Mordell-Weil over number fields: a KNOWN theorem, and needed, because Point.regulator E
--      (hence bsdQuotient E) is gated on finiteness of E.Point modulo torsion.
--   H2 existence of the meromorphic continuation: over a general number field this is NOT known --
--      it is exactly the Hasse-Weil conjecture, so this is the honest place to cut.
--   H3 finiteness of the Tate-Shafarevich group: open.
--   H4 analytic rank equals algebraic rank: the content of WEAK BSD.
--   H5 the leading coefficient equals the BSD quotient: the content of STRONG BSD,
--      L^(r)(E/K,1)/r! = #Sha * Omega * R * prod c_v / (sqrt|Delta_K| * #E(K)_tor^2).
-- H4 and H5 are quantified over EVERY meromorphic continuation, so they are not
-- convention-dependent and do not smuggle in existence (that is H2's job); by
-- HasseWeil.HasMeromorphicContinuation.unique any two continuations agree.
--

namespace OMA.R_WeierstrassCurve_Affine_NumberField_strongBSD_R1

open WeierstrassCurve.Affine

/-- Mordell--Weil over number fields. -/
def H1 : Prop :=
  ∀ {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Hasse--Weil: the L-function admits a meromorphic continuation. -/
def H2 : Prop :=
  ∀ {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Finiteness of the Tate--Shafarevich group. -/
def H3 : Prop :=
  ∀ {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Finite E.tateShafarevich

/-- Weak BSD: the order of vanishing of `L` at `s = 1` is the algebraic rank. -/
def H4 : Prop :=
  ∀ {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L →
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

/-- Strong BSD: the leading coefficient of `L` at `s = 1` is the BSD quotient. -/
def H5 : Prop :=
  ∀ {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
      HasseWeil.HasMeromorphicContinuation E L →
        meromorphicTrailingCoeffAt L 1 = NumberField.bsdQuotient E

theorem main : H1 → H2 → H3 → H4 → H5 →
    type_of% @WeierstrassCurve.Affine.NumberField.strongBSD := by
  intro h1 h2 h3 h4 h5 E hE
  haveI := hE
  obtain ⟨L, hL⟩ := h2 E
  exact ⟨L, hL, h4 E L hL, h3 E, h5 E L hL⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_strongBSD_R1

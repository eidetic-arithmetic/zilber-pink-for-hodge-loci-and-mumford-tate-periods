import Mathlib.Tactic
import ZilberPinkHodgePeriods.GradedLieLevel
import ZilberPinkHodgePeriods.HodgeOptimaAndUniformity
import ZilberPinkHodgePeriods.CuspNormAndMultiplicity

/-!
# Explicit External and Classical Hypotheses

Following the repository release model, no custom `axiom` declarations appear
anywhere in this library. Both OpenAI's December 11, 2026 preprint
(*Effective Zilber–Pink for mixed Shimura varieties*, Theorem 7.6 and
Proposition 8.1) and classical analytic-geometric theorems not yet in Mathlib
(definable Chow / Bakker–Brunebarbe–Tsimerman, Griffiths transversality,
Baldi–Klingler–Ullmo Theorem 3.9, Khelifa Theorem 1.4) are passed as explicit
typed `Prop` fields inside structures.
-/

namespace ZilberPinkHodgePeriods

/-- Abstract descent and finiteness bridge for a path-geometric (PG) variation of
mixed Hodge structure over `ℚ̄`, capturing the external input of OpenAI (Dec. 11, 2026),
Theorem 7.6 (finite-precision comparison) and Proposition 8.1 (individual algebraic
optimum bound), together with definable Chow / local deflation. -/
structure HodgeDescentContext (α : Type*) [PartialOrder α] where
  /-- Dimension, generic Mumford–Tate flag-orbit dimension, and generic period rank. -/
  H : HodgeInvariants α
  /-- Ambient smooth quasi-projective base `S`. -/
  ambient : α
  /-- Predicate `IsAlgebraic A`: `A` is defined over `ℚ̄`. -/
  IsAlgebraic : α → Prop
  /-- Predicate `IsSpecial A`: `A` is maximal in `S` for its generic Mumford–Tate group. -/
  IsSpecial : α → Prop
  /-- Predicate `SameGroup A B`: `A` and `B` have the same generic Mumford–Tate group. -/
  SameGroup : α → α → Prop
  /-- Strict dimension monotonicity under inclusion and ambient bound. -/
  dim_strictMono : ∀ A B, A < B → H.dim A < H.dim B
  dim_le_ambient : ∀ A, A ≤ ambient → H.dim A ≤ H.dim ambient
  /-- Upper semicontinuity of local period fiber dimension `ν = dim - r`. -/
  fiberDim_antitone : ∀ X Z Y,
    HodgeInvariants.IsOptimal H.partialDefect X Z → Z < Y → Y ≤ X → H.fiberDim Y ≤ H.fiberDim Z
  /-- Special subvarieties minimize `Δ` against all enlargements (`hodge.tex` Lemma `min`). -/
  special_min_delta : ∀ Z W, IsSpecial Z → Z ≤ W → H.delta Z ≤ H.delta W
  /-- Non-special subvarieties admit a strict enlargement with the same generic group. -/
  nonspecial_enlarge : ∀ Y, ¬ IsSpecial Y →
    ∃ W, Y < W ∧ H.orbitDim W = H.orbitDim Y ∧ H.dim Y < H.dim W
  /-- Enlarging with the same generic group preserves `d` and does not decrease `r`. -/
  sameGroup_invariants : ∀ Z W, Z < W → SameGroup Z W →
    H.orbitDim W = H.orbitDim Z ∧ H.periodRank Z ≤ H.periodRank W
  /-- **External input (OpenAI Dec. 11, 2026, Thm. 7.6(ii) + invariant-locus tangency):**
  For any complex `Δ`-optimum `Z` of an algebraic input `X`, the base residue low locus
  `Y` satisfies `Z ≤ Y ≤ X`, is defined over `ℚ̄` (`IsAlgebraic Y`), and obeys the
  frame-space orbit-dimension inequality `dim Z + d(Y) ≤ dim Y + d(Z)`. -/
  residue_low_locus_of_optimum : ∀ X Z,
    IsAlgebraic X → HodgeInvariants.IsOptimal H.delta X Z →
    ∃ Y, Z ≤ Y ∧ Y ≤ X ∧ IsAlgebraic Y ∧
      H.dim Z + H.orbitDim Y ≤ H.dim Y + H.orbitDim Z
  /-- **External input (OpenAI Dec. 11, 2026, Prop. 8.1 + Northcott):**
  An algebraic input `X` has only finitely many algebraic `Δ`-optima. -/
  finite_algebraic_deltaOptima : ∀ X,
    IsAlgebraic X → Set.Finite {Z : α | HodgeInvariants.IsOptimal H.delta X Z ∧ IsAlgebraic Z}

/-- Abstract pointwise period comparison context (`pointwise.tex`), capturing the
external input of OpenAI (Dec. 11, 2026), Theorem 7.6(i)–(ii) at a single complex
point `p = (x, c(x), w)` on the comparison graph `Γ`. -/
structure PointwiseComparisonContext where
  /-- Dimension `dim D` of `D = Loc_{ℚ̄}(p)`. -/
  dimD : ℕ
  /-- Dimension `dim M_X` of the generic Mumford–Tate group on `X = Loc_{ℚ̄}(x)`. -/
  dimMX : ℕ
  /-- Local dimension `s = dim_p(D ∩ Γ)` of the smooth fiber germ `D ∩ Γ` at `p`. -/
  fiberDim : ℕ
  /-- Rank `r = rank(Ω_p|_{T_p D})` of the logarithmic discrepancy form at `p`. -/
  discrepancyRank : ℕ
  /-- Constant-rank theorem on the smooth germ `D ∩ Γ`: `dim D = r + s`. -/
  constant_rank_split : dimD = discrepancyRank + fiberDim
  /-- **External input (OpenAI Dec. 11, 2026, Thm. 7.6(ii) + invariant-locus Lemma `whole`):**
  The discrepancy form `Ω` on `T_p D` has image `Lie(M_X)_ℂ`, hence rank `dim M_X`. -/
  discrepancy_rank_eq_MT : discrepancyRank = dimMX

/-- Abstract polynomial mixed Zilber–Pink context (`polynomial.tex`), packaging
the external polynomial-scale comparison input (OpenAI Dec. 11, 2026, Thm. 7.6)
together with the unconditional cusp degree sum (Proposition `gather`). -/
structure PolyMixedZPContext where
  /-- Input complexity parameter `B ≥ 2`. -/
  B : ℝ
  hB : 2 ≤ B
  /-- Ambient fixed-dimension parameters `C₁, C₂, e₁, e₂`. -/
  C_norm : ℝ
  C_deg : ℝ
  e_norm : ℕ
  r_rank : ℕ
  hC_norm : 0 ≤ C_norm
  hC_deg : 0 ≤ C_deg
  /-- Sum of degrees of distinct special closures with norm bound `L`. -/
  specialClosureDegSum : ℝ → ℝ
  /-- Unconditional cusp degree bound (`polynomial.tex` Cor. `specialdeg`):
  `∑ deg S_A ≤ C_deg * (1 + L)^r`. -/
  cusp_deg_bound : ∀ L : ℝ, 0 ≤ L →
    specialClosureDegSum L ≤ C_deg * (1 + L) ^ r_rank
  /-- Polynomial detecting-list norm bound from OpenAI Thm. 7.6(i) (`polynomial.tex` Prop. 3.1(1)). -/
  detecting_norm_bound : ∃ L : ℝ, 0 ≤ L ∧ L ≤ C_norm * B ^ e_norm

end ZilberPinkHodgePeriods

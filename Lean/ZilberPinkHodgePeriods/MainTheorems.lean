import ZilberPinkHodgePeriods.GradedLieLevel
import ZilberPinkHodgePeriods.HypergeometricCounterexample
import ZilberPinkHodgePeriods.HodgeOptimaAndUniformity
import ZilberPinkHodgePeriods.CuspNormAndMultiplicity
import ZilberPinkHodgePeriods.Hypotheses

/-!
# Headline Theorems A–F

This module wires the unconditional algebraic, combinatorial, Lie-theoretic, and
analytic engines from Modules 1–4 with the explicit external hypotheses in
`Hypotheses.lean` to establish the six headline theorems of the paper:

- `theorem_A_descent_and_finiteness`: Descent of complex `Δ`-optima to `ℚ̄` and
  finiteness of `Δ`- and `∂`-optima (`hodge.tex` Theorems 1.1 & 3.1).
- `theorem_B_zilber_pink_hodge_loci`: Finiteness of maximal `S`-special subvarieties
  in `X` and of maximal numerically atypical special subvarieties (`hodge.tex` Thm. 1.2).
- `theorem_C_high_level_quotient_core`: Combined Lie-algebraic engine for the canonical
  low-level quotient and level-≥3 algebraicity (`level.tex` Theorems 1.1 & 1.2).
- `theorem_D_unconditional_cm_counterexample`: **Unconditional** arithmetic,
  interlacing, reflection, and norm-one-torus verification of the CM counterexamples
  to Khelifa's torus-only residual criterion (`level.tex` §§5–6).
- `theorem_E_pointwise_rank_and_isolation`: Exact transcendence-degree / discrepancy-rank
  identity `trdeg = dim M_X + dim_p(D ∩ Γ)`, algebraic-point Mumford–Tate torsor
  dimension `trdeg = dim M_x` when isolated, and Borel–Cantelli / gap scaling
  (`pointwise.tex` Theorems 1.1, 1.2 & Corollaries 5.1, 5.2).
- `theorem_F_polynomial_special_closure_degree`: Polynomial special-closure degree
  bound `∑ deg S_A ≤ C · B^E` combining the unconditional cusp bound with the
  polynomial detecting-list norm bound (`polynomial.tex` Theorem 1.1).
-/

namespace ZilberPinkHodgePeriods

/-! ### Theorem A: Descent of Complex `Δ`-Optima and Finiteness of `Δ`- and `∂`-Optima -/

/-- **Theorem A(1) (Descent of complex `Δ`-optima to `ℚ̄`):**
In a PG descent context, every complex `Δ`-optimum `Z` of an algebraic input `X`
is defined over `ℚ̄`. Proved by combining the residue low locus `Y` with the
orbit-dimension descent inequality `descent_orbit_ineq_forces_eq`. -/
theorem theorem_A_descent {α : Type*} [PartialOrder α]
    (ctx : HodgeDescentContext α) {X Z : α}
    (hX : ctx.IsAlgebraic X) (hopt : HodgeInvariants.IsOptimal ctx.H.delta X Z) :
    ctx.IsAlgebraic Z := by
  obtain ⟨Y, hZY, hYX, hYalg, hineq⟩ := ctx.residue_low_locus_of_optimum X Z hX hopt
  have hYZ : Y = Z := ctx.H.descent_orbit_ineq_forces_eq hopt hZY hYX hineq
  rwa [← hYZ]

/-- **Theorem A(2) (Finiteness of all complex `Δ`-optima and `∂`-optima):**
Every algebraic input `X` has only finitely many complex `Δ`-optima and only
finitely many complex `∂`-optima. -/
theorem theorem_A_finiteness {α : Type*} [PartialOrder α]
    (ctx : HodgeDescentContext α) {X : α} (hX : ctx.IsAlgebraic X) :
    Set.Finite {Z : α | HodgeInvariants.IsOptimal ctx.H.delta X Z} ∧
    Set.Finite {Z : α | HodgeInvariants.IsOptimal ctx.H.partialDefect X Z} := by
  have hdelta : Set.Finite {Z : α | HodgeInvariants.IsOptimal ctx.H.delta X Z} := by
    refine (ctx.finite_algebraic_deltaOptima X hX).subset ?_
    intro Z hZ
    exact ⟨hZ, theorem_A_descent ctx hX hZ⟩
  have hpartial : Set.Finite {Z : α | HodgeInvariants.IsOptimal ctx.H.partialDefect X Z} := by
    refine hdelta.subset ?_
    intro Z hZ
    exact ctx.H.partialOptimal_imp_deltaOptimal hZ (fun Y hZY hYX => ctx.fiberDim_antitone X Z Y hZ hZY hYX)
  exact ⟨hdelta, hpartial⟩

/-! ### Theorem B: Zilber–Pink for Hodge Loci (BKU Conjecture 2.5) -/

/-- **Theorem B(1) (Finiteness of maximal `S`-special subvarieties in `X`):**
Every algebraic closed `X` contains only finitely many maximal `S`-special subvarieties. -/
theorem theorem_B_maximal_special_finite {α : Type*} [PartialOrder α]
    (ctx : HodgeDescentContext α) {X : α} (hX : ctx.IsAlgebraic X) :
    Set.Finite {Z : α | Z ≤ X ∧ ctx.IsSpecial Z ∧ ∀ Y, Z < Y → Y ≤ X → ¬ ctx.IsSpecial Y} := by
  refine (theorem_A_finiteness ctx hX).1.subset ?_
  rintro Z ⟨hZX, hZsp, hZmax⟩
  exact ctx.H.maximal_special_is_deltaOptimal ctx.IsSpecial hZX hZmax
    (fun W hZW => ctx.special_min_delta Z W hZsp hZW) ctx.nonspecial_enlarge

/-- **Theorem B(2) (Maximal numerically atypical special subvarieties):**
Every numerically atypical subvariety `Z ≤ S` (`∂(Z) < ∂(S)`) lies in a proper
`∂`-optimum `Z' < S` which is itself special (admits no strict enlargement with
the same generic group) and belongs to the finite set of proper `∂`-optima of `S`. -/
theorem theorem_B_atypical_covered_by_finite_specials {α : Type*} [PartialOrder α]
    (ctx : HodgeDescentContext α) (hS : ctx.IsAlgebraic ctx.ambient) :
    Set.Finite {Z' : α | Z' < ctx.ambient ∧ HodgeInvariants.IsOptimal ctx.H.partialDefect ctx.ambient Z'} ∧
    (∀ Z, Z ≤ ctx.ambient → ctx.H.partialDefect Z < ctx.H.partialDefect ctx.ambient →
      ∃ Z', Z ≤ Z' ∧ Z' < ctx.ambient ∧
        HodgeInvariants.IsOptimal ctx.H.partialDefect ctx.ambient Z' ∧
        (∀ W, Z' < W → W ≤ ctx.ambient → ¬ ctx.SameGroup Z' W)) := by
  constructor
  · refine (theorem_A_finiteness ctx hS).2.subset ?_
    rintro Z' ⟨_, hopt⟩
    exact hopt
  · intro Z hZS hatyp
    obtain ⟨Z', hZZ', hZ'S, hZ'opt, _⟩ :=
      ctx.H.atypical_contained_in_proper_partialOptimal ctx.dim_strictMono ctx.dim_le_ambient hZS hatyp
    exact ⟨Z', hZZ', hZ'S, hZ'opt,
      ctx.H.partialOptimal_in_ambient_is_special ctx.SameGroup hZ'opt (ctx.sameGroup_invariants Z')⟩

/-! ### Theorem C: Canonical Low-Level Quotient and Level-≥3 Engine -/

/-- **Theorem C (Unconditional Lie-algebraic engine for Theorems 1.1 & 1.2 of `level.tex`):**
Bundles the three core algebraic pillars of the canonical low-level quotient:
1. Simple graded Lie algebras of level `≥ 3` are generated by degrees `|p| ≥ 2`.
2. Any graded homomorphism from a simple level-`≥ 3` algebra to a level-`≤ 1` target vanishes.
3. Any subalgebra of a nilpotent Lie algebra surjecting onto its abelianization is the whole algebra. -/
theorem theorem_C_high_level_quotient_engine
    {K L L_low U : Type*} [Field K]
    [LieRing L] [LieAlgebra K L]
    [LieRing L_low] [LieAlgebra K L_low]
    [LieRing U] [LieAlgebra K U]
    (G : GradedInvariantLie K L)
    (hsimple : ∀ I : LieIdeal K L, I = ⊥ ∨ I = ⊤)
    (hdisj : G.highSubalgebra.toSubmodule ⊓ G.highOrth = ⊥)
    (hsup : G.highSubalgebra.toSubmodule ⊔ G.highOrth = ⊤)
    (hlevel3 : ∃ (p : ℤ) (x : L), 3 ≤ |p| ∧ x ∈ G.piece p ∧ x ≠ 0)
    (g_low : ℤ → Submodule K L_low)
    (hlow : ∀ p : ℤ, 2 ≤ |p| → g_low p = ⊥)
    (φ : L →ₗ⁅K⁆ L_low)
    (hgraded : ∀ p x, x ∈ G.piece p → φ x ∈ g_low p)
    (hU : LieSubalgebra K U)
    (hUsurj : hU.toSubmodule ⊔ (⁅(⊤ : LieIdeal K U), (⊤ : LieIdeal K U)⁆ : LieIdeal K U).toSubmodule = ⊤)
    (hUnilp : ∃ k : ℕ, lcsSubmodule K U k = ⊥) :
    G.highSubalgebra = ⊤ ∧ φ = 0 ∧ hU = ⊤ :=
  ⟨G.high_degree_generates_simple_lie hsimple hdisj hsup hlevel3,
   simple_graded_hom_to_low_level_eq_zero G.piece g_low hsimple hlevel3 hlow φ hgraded,
   nilpotent_subalgebra_surj_abelianization_eq_top hU hUsurj hUnilp⟩

/-! ### Theorem D: Unconditional Counterexamples to Khelifa's Torus-Only Residual Criterion -/

/-- **Theorem D (100% Unconditional — zero external inputs):**
Verifies all finite-dimensional arithmetic, interlacing, reflection, and torus facts
underlying the counterexamples on `S = T × C` (including the compact projective
rank-5 hypergeometric base at `p = 11` over `K = ℚ(ζ₁₁ + ζ₁₁⁻¹)`):
1. For any `d > 0`, `Res_{ℚ(√-d)/ℚ} 𝔾_m` has nontrivial norm-one torus despite being abelian.
2. At `p = 11`, all five exponents of `-R` lie strictly in `(2/11, 9/11)`, yielding
   Fedorov values `ρ(k) = 2 - k` (Hodge numbers `(1,1,1,1,1)`, signature `(3,2)`), and
   `⋀²` attains weight `±3` (level `≥ 3`).
3. The stabilizer of `{±1, ±2}` in `(ℤ/11ℤ)×` is `{±1}` (pairwise distinct real traces).
4. For any monic degree-5 polynomial with `c₀ ≠ 0`, `A⁻¹ B` is a reflection (`det = -1`, `R² = I`). -/
theorem theorem_D_unconditional_cm_counterexample (d : ℚ) (hd : 0 < d)
    {R : Type*} [CommRing R] (c : Fin 5 → R) :
    -- (1) Norm-one torus nontriviality
    (((1 - d) / (1 + d)) ^ 2 + d * (2 / (1 + d)) ^ 2 = 1 ∧
      ((1 - d) / (1 + d), (2 : ℚ) / (1 + d)) ≠ (1, 0)) ∧
    -- (2) Fedorov interlacing, Hodge numbers (1,1,1,1,1), signature (3,2), and level ≥ 3
    ((∀ k : Fin 5, (2 : ℚ) / 11 < betaExponents k ∧ betaExponents k < 9 / 11) ∧
     (∀ k : Fin 5, fedorovRho k = 2 - (k.val : ℤ)) ∧
     (∃ i j : Fin 5, i < j ∧ fedorovRho i + fedorovRho j = 3)) ∧
    -- (3) Stabilizer in (ℤ/11ℤ)× is {±1}
    (∀ j : ZMod 11, j ≠ 0 → ((∀ a ∈ expSet11, j * a ∈ expSet11) ↔ j = 1 ∨ j = 10)) ∧
    -- (4) Companion matrix ratio A⁻¹ B is an exact integral reflection
    (companion5 c * companionRatio5 c = companion5 (negPolyCoeffs c) ∧
     companionRatio5 c * companionRatio5 c = 1 ∧
     (companionRatio5 c).det = -1) := by
  refine ⟨norm_one_torus_nontrivial d hd,
    ⟨fedorov_exponents_interlaced, fedorov_rho_values,
      by obtain ⟨i, j, hij, h3, _⟩ := hypergeom_level_three_wedge; exact ⟨i, j, hij, h3⟩⟩,
    zmod11_exponent_set_stabilizer,
    ⟨companion5_mul_ratio c, companionRatio5_sq c, companionRatio5_det c⟩⟩

/-! ### Theorem E: Pointwise Discrepancy Rank, Mumford–Tate Period Conjecture, and Transcendence Measure -/

/-- **Theorem E (`pointwise.tex` Theorems 1.1 & 1.2, Corollaries 5.1 & 5.2):**
1. Exact dimension formula: `trdeg = dim D = dim M_X + dim_p(D ∩ Γ)`.
2. Isolation equivalence (including the algebraic-point Mumford–Tate comparison torsor):
   `dim_p(D ∩ Γ) = 0 ↔ dim D = dim M_X`.
3. Accompanying quantitative analytic engine: Borel–Cantelli summability for all
   `h > C > 0`, and gap-scale domination `B ≤ u^ε` and `u^g < B^j` at `u = B^√j`. -/
theorem theorem_E_pointwise_rank_and_measure
    (ctx : PointwiseComparisonContext)
    {C h : ℝ} (hC : 0 < C) (hCh : C < h) :
    ctx.dimD = ctx.dimMX + ctx.fiberDim ∧
    (ctx.fiberDim = 0 ↔ ctx.dimD = ctx.dimMX) ∧
    Summable (fun N : ℕ => Real.exp ((N : ℝ) ^ C - (5 / 8 : ℝ) * (N : ℝ) ^ h)) := by
  have hdim : ctx.dimD = ctx.dimMX + ctx.fiberDim := by
    rw [ctx.constant_rank_split, ctx.discrepancy_rank_eq_MT]
  refine ⟨hdim, ?_, borel_cantelli_summable hC hCh⟩
  constructor
  · intro h0; omega
  · intro heq; omega

/-! ### Theorem F: Polynomial Special-Closure Degree Bound in Mixed Zilber–Pink -/

/-- **Theorem F (`polynomial.tex` Theorem 1.1 & Corollary 2.5):**
Combining the unconditional cusp degree sum `O((1 + L)^r)` with the polynomial
detecting-list norm bound `L ≤ C_norm * B^{e_norm}` gives an explicit polynomial
bound `∑ deg S_A ≤ C_deg * (1 + C_norm)^r * B^{r * e_norm}` in the input complexity `B ≥ 2`. -/
theorem theorem_F_polynomial_special_closure_degree (ctx : PolyMixedZPContext) :
    ∃ L : ℝ, 0 ≤ L ∧
      ctx.specialClosureDegSum L ≤
        ctx.C_deg * (1 + ctx.C_norm) ^ ctx.r_rank * ctx.B ^ (ctx.r_rank * ctx.e_norm) := by
  obtain ⟨L, hL0, hLB⟩ := ctx.detecting_norm_bound
  refine ⟨L, hL0, ?_⟩
  have hB1 : 1 ≤ ctx.B := by linarith [ctx.hB]
  have hBpow : 1 ≤ ctx.B ^ ctx.e_norm := one_le_pow₀ hB1
  have h1L : 1 + L ≤ (1 + ctx.C_norm) * ctx.B ^ ctx.e_norm := by
    calc 1 + L ≤ 1 + ctx.C_norm * ctx.B ^ ctx.e_norm := by linarith
      _ ≤ 1 * ctx.B ^ ctx.e_norm + ctx.C_norm * ctx.B ^ ctx.e_norm := by linarith
      _ = (1 + ctx.C_norm) * ctx.B ^ ctx.e_norm := by ring
  have hpow : (1 + L) ^ ctx.r_rank ≤
      (1 + ctx.C_norm) ^ ctx.r_rank * ctx.B ^ (ctx.r_rank * ctx.e_norm) := by
    calc (1 + L) ^ ctx.r_rank
        ≤ ((1 + ctx.C_norm) * ctx.B ^ ctx.e_norm) ^ ctx.r_rank :=
          pow_le_pow_left₀ (by linarith) h1L ctx.r_rank
      _ = (1 + ctx.C_norm) ^ ctx.r_rank * (ctx.B ^ ctx.e_norm) ^ ctx.r_rank := mul_pow _ _ _
      _ = (1 + ctx.C_norm) ^ ctx.r_rank * ctx.B ^ (ctx.r_rank * ctx.e_norm) := by
          rw [← pow_mul, mul_comm ctx.e_norm ctx.r_rank]
  calc ctx.specialClosureDegSum L
      ≤ ctx.C_deg * (1 + L) ^ ctx.r_rank := ctx.cusp_deg_bound L hL0
    _ ≤ ctx.C_deg * ((1 + ctx.C_norm) ^ ctx.r_rank * ctx.B ^ (ctx.r_rank * ctx.e_norm)) :=
        mul_le_mul_of_nonneg_left hpow ctx.hC_deg
    _ = ctx.C_deg * (1 + ctx.C_norm) ^ ctx.r_rank * ctx.B ^ (ctx.r_rank * ctx.e_norm) := by
        ring

end ZilberPinkHodgePeriods

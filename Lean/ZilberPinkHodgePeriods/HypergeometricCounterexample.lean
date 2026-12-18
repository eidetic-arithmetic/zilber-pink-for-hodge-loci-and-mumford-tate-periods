import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Unconditional Counterexample Data for the Torus-Only Residual Criterion

This module verifies the exact arithmetic, combinatorial, and linear-algebraic
ingredients of the unconditional counterexamples (including the compact projective
rank-5 hypergeometric system over `K = ℚ(ζ₁₁ + ζ₁₁⁻¹)`) showing that a level-≥3
variation with `𝔭^{-1,-1} = 0` and no dominant map to `𝔾_m` can still admit a
Zariski-dense union of transverse codimension-1 special subvarieties coming from
a constant CM elliptic curve factor:

1. **Norm-one torus vs. derived group** (`norm_one_torus_strictly_larger_than_derived`):
   for `K = ℚ(√-d)` (`d > 0`), `Res_{K/ℚ} 𝔾_m` is abelian (trivial derived group)
   yet `ker(Nm_{K/ℚ})` contains infinitely many rational points (including the
   explicit rational circle parameterization `((1 - d t²)/(1 + d t²), 2 t/(1 + d t²))`).
2. **Rank-5 hypergeometric Fedorov interlacing at `p = 11`**
   (`fedorov_exponents_interlaced`, `fedorov_rho_values`, `hypergeom_level_three_wedge`):
   the exponents of `-R` lie strictly inside `(2/11, 9/11)`, yielding
   `ρ(k) = 3 - k ∈ {2, 1, 0, -1, -2}` (Hodge numbers `(1, 1, 1, 1, 1)`, signature `(3, 2)`),
   and `⋀²` has a `(3, -3)` piece, proving level `≥ 3`.
3. **Trace-separation across real embeddings of `ℚ(ζ₁₁ + ζ₁₁⁻¹)`**
   (`zmod11_exponent_set_stabilizer`): the stabilizer of `{±1, ±2}` inside `(ℤ/11ℤ)×`
   is `{±1}`, so all five real-embedding traces of `A` are pairwise distinct.
4. **Companion-matrix reflection theorem** (`companion_neg_ratio_is_reflection`):
   for any `5 × 5` companion matrix `A` of `f(X)` with `f(0) ≠ 0` and `B` the companion
   matrix of `-f(-X)`, `A⁻¹ B` is a diagonal-sign-conjugated reflection satisfying
   `det(A⁻¹ B) = -1` and `(A⁻¹ B)² = I₅`!
5. **Nonisotropic reflection axis invariance in `𝔰𝔬(V, Q)`**
   (`reflection_axis_lie_invariance`): if a skew-symmetric subalgebra `𝔩` is normalized
   by the reflection across a nonisotropic vector `v`, then `K·v + 𝔩·v` is `𝔩`-invariant.
-/

namespace ZilberPinkHodgePeriods

/-! ### 1. Norm-One Torus vs. Trivial Derived Group (Counterexample to Khelifa Lemma 10.7) -/

/-- On `Res_{ℚ(√-d)/ℚ} 𝔾_m`, multiplication is commutative, so every commutator is `1`. -/
theorem imaginary_quadratic_torus_comm (d : ℚ) (x₁ y₁ x₂ y₂ : ℚ) :
    (x₁ * x₂ - d * y₁ * y₂, x₁ * y₂ + y₁ * x₂) =
    (x₂ * x₁ - d * y₂ * y₁, x₂ * y₁ + y₂ * x₁) := by
  ext <;> ring

/-- Explicit rational points on the norm-one torus `x² + d y² = 1` for every `d > 0`
and every `t : ℚ`, showing `ker(Nm)` is strictly larger than the trivial derived group. -/
theorem norm_one_torus_rational_points (d t : ℚ) (hd : 0 < d) :
    let den := 1 + d * t ^ 2
    let x := (1 - d * t ^ 2) / den
    let y := (2 * t) / den
    den ≠ 0 ∧ x ^ 2 + d * y ^ 2 = 1 := by
  have hden : 1 + d * t ^ 2 ≠ 0 := by
    have ht : 0 ≤ t ^ 2 := sq_nonneg t
    have hdt : 0 ≤ d * t ^ 2 := mul_nonneg (le_of_lt hd) ht
    linarith
  refine ⟨hden, ?_⟩
  field_simp [hden]
  ring

/-- For `d > 0`, the point at `t = 1` on `ker(Nm)` is distinct from the identity `(1, 0)`. -/
theorem norm_one_torus_nontrivial (d : ℚ) (hd : 0 < d) :
    let x := (1 - d) / (1 + d)
    let y := 2 / (1 + d)
    x ^ 2 + d * y ^ 2 = 1 ∧ (x, y) ≠ (1, 0) := by
  have hden : 1 + d ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · field_simp [hden]
    ring
  · intro h
    have hy : (2 : ℚ) / (1 + d) = 0 := congrArg Prod.snd h
    have h2 : (2 : ℚ) = 0 := (div_eq_zero_iff.mp hy).resolve_right hden
    norm_num at h2

/-! ### 2. Fedorov Interlacing Exponents and Level ≥ 3 at `p = 11` -/

/-- Exponents of `R = {1, ζ, ζ⁻¹, ζ², ζ⁻²}` (`ζ = e^{2πi/11}`) in `[0, 1)`. -/
def alphaExponents : Fin 5 → ℚ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1 / 11
  | ⟨2, _⟩ => 2 / 11
  | ⟨3, _⟩ => 9 / 11
  | ⟨4, _⟩ => 10 / 11

/-- Exponents of `-R` in `[0, 1)`, sorted increasingly. -/
def betaExponents : Fin 5 → ℚ
  | ⟨0, _⟩ => 7 / 22
  | ⟨1, _⟩ => 9 / 22
  | ⟨2, _⟩ => 11 / 22
  | ⟨3, _⟩ => 13 / 22
  | ⟨4, _⟩ => 15 / 22

/-- Both exponent tuples are strictly increasing. -/
theorem alpha_beta_strictMono :
    StrictMono alphaExponents ∧ StrictMono betaExponents := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [alphaExponents] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [betaExponents] <;> norm_num

/-- Every exponent of `-R` lies strictly between `2/11` and `9/11`. -/
theorem fedorov_exponents_interlaced (k : Fin 5) :
    (2 : ℚ) / 11 < betaExponents k ∧ betaExponents k < 9 / 11 := by
  fin_cases k <;> simp [betaExponents] <;> norm_num

/-- Exact Fedorov interlacing function `ρ(k) = #{j : α_j < β_k} - (k + 1)` equals `2 - k`
(i.e. `3 - (k + 1)` for `1`-based `k ∈ {1, …, 5}`), taking values `2, 1, 0, -1, -2`
each with multiplicity `1`. -/
def fedorovRho (k : Fin 5) : ℤ :=
  ((Finset.univ.filter fun j : Fin 5 => alphaExponents j < betaExponents k).card : ℤ) -
    ((k.val : ℤ) + 1)

theorem fedorov_filter_eq (k : Fin 5) :
    (Finset.univ.filter fun j : Fin 5 => alphaExponents j < betaExponents k) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases j <;> fin_cases k <;> simp [alphaExponents, betaExponents] <;> norm_num

theorem fedorov_rho_values (k : Fin 5) :
    fedorovRho k = 2 - (k.val : ℤ) := by
  unfold fedorovRho
  rw [fedorov_filter_eq k]
  have hcard : ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 5)).card = 3 := by
    decide
  rw [hcard]
  omega

/-- The Hodge numbers `(h^{-2}, h^{-1}, h^0, h^1, h^2)` are `(1, 1, 1, 1, 1)`,
and the signature `(p_+, p_-)` is `(3, 2)` (even vs. odd Hodge degrees). -/
theorem hypergeom_hodge_numbers_and_signature :
    (∀ d ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
      (Finset.univ.filter fun k : Fin 5 => fedorovRho k = d).card = 1) ∧
    (Finset.univ.filter fun k : Fin 5 => Even (fedorovRho k)).card = 3 ∧
    (Finset.univ.filter fun k : Fin 5 => Odd (fedorovRho k)).card = 2 := by
  have hrho : fedorovRho = fun k : Fin 5 => 2 - (k.val : ℤ) := funext fedorov_rho_values
  rw [hrho]
  decide

/-- On `⋀² V ≅ 𝔰𝔬₅`, the wedge of distinct Hodge summands `p₁ < p₂` in `{-2, -1, 0, 1, 2}`
achieves Hodge weight `p₁ + p₂ = 3` (and `-3`), proving level `= 3 ≥ 3`. -/
theorem hypergeom_level_three_wedge :
    ∃ (i j : Fin 5), i < j ∧ fedorovRho i + fedorovRho j = 3 ∧
    ∃ (i' j' : Fin 5), i' < j' ∧ fedorovRho i' + fedorovRho j' = -3 := by
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_,
    ⟨3, by decide⟩, ⟨4, by decide⟩, by decide, ?_⟩
  · simp [fedorov_rho_values]
  · simp [fedorov_rho_values]

/-! ### 3. Stabilizer of `{±1, ±2}` in `(ℤ/11ℤ)×` (Pairwise Distinct Real Traces) -/

/-- The subset `{1, 2, 9, 10} = {±1, ±2}` inside `ZMod 11`. -/
def expSet11 : Finset (ZMod 11) := {1, 2, 9, 10}

/-- A unit `j ∈ (ℤ/11ℤ)×` stabilizes `{±1, ±2}` under multiplication if and only if
`j = 1` or `j = -1 = 10`. Hence the five real embeddings of `ℚ(ζ₁₁ + ζ₁₁⁻¹)` give
five pairwise distinct exponent sets (and pairwise distinct traces of `A`). -/
theorem zmod11_exponent_set_stabilizer (j : ZMod 11) (hj : j ≠ 0) :
    (∀ a ∈ expSet11, j * a ∈ expSet11) ↔ j = 1 ∨ j = 10 := by
  revert j hj
  decide

/-! ### 4. Companion Matrices of `f(X)` and `-f(-X)` Differ by an Exact Reflection -/

/-- Companion matrix of a monic degree-5 polynomial
`X⁵ + c₄ X⁴ + c₃ X³ + c₂ X² + c₁ X + c₀`. -/
def companion5 {R : Type*} [CommRing R] (c : Fin 5 → R) : Matrix (Fin 5) (Fin 5) R :=
  !![0, 0, 0, 0, -c 0;
     1, 0, 0, 0, -c 1;
     0, 1, 0, 0, -c 2;
     0, 0, 1, 0, -c 3;
     0, 0, 0, 1, -c 4]

/-- Coefficients of `-f(-X)` for a monic degree-5 polynomial `f(X)`:
`-((-X)⁵ + c₄(-X)⁴ + c₃(-X)³ + c₂(-X)² + c₁(-X) + c₀) = X⁵ - c₄ X⁴ + c₃ X³ - c₂ X² + c₁ X - c₀`. -/
def negPolyCoeffs {R : Type*} [CommRing R] (c : Fin 5 → R) : Fin 5 → R
  | ⟨0, _⟩ => -c 0
  | ⟨1, _⟩ => c 1
  | ⟨2, _⟩ => -c 2
  | ⟨3, _⟩ => c 3
  | ⟨4, _⟩ => -c 4

/-- Explicit formula for the integral reflection matrix `R = A⁻¹ B` where `A = companion5 c`
and `B = companion5 (negPolyCoeffs c)`. Notably, `R` has entries in the base ring `R`
itself (no division by `c 0` is needed), explaining why `A⁻¹ B` preserves `𝒪_K⁵`. -/
def companionRatio5 {R : Type*} [CommRing R] (c : Fin 5 → R) : Matrix (Fin 5) (Fin 5) R :=
  !![1, 0, 0, 0, -2 * c 1;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, -2 * c 3;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, -1]

/-- `A * companionRatio5 c = B` over any commutative ring `R`: verifies `A⁻¹ B = companionRatio5 c`. -/
theorem companion5_mul_ratio {R : Type*} [CommRing R] (c : Fin 5 → R) :
    companion5 c * companionRatio5 c = companion5 (negPolyCoeffs c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [companion5, companionRatio5, negPolyCoeffs, Matrix.mul_apply, Fin.sum_univ_five] <;>
    ring

/-- `(companionRatio5 c)² = I₅`, so `A⁻¹ B` is an involution over any commutative ring `R`. -/
theorem companionRatio5_sq {R : Type*} [CommRing R] (c : Fin 5 → R) :
    companionRatio5 c * companionRatio5 c = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [companionRatio5, Matrix.mul_apply, Fin.sum_univ_five]

/-- `det(companionRatio5 c) = -1`, and its fixed hyperplane has codimension `1`
(it differs from `I₅` only in the last column with diagonal entry `-1`), proving
`A⁻¹ B` is a genuine reflection. -/
theorem companionRatio5_det {R : Type*} [CommRing R] (c : Fin 5 → R) :
    (companionRatio5 c).det = -1 := by
  have hut : (companionRatio5 c).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [companionRatio5]
  rw [Matrix.det_of_isUpperTriangular hut]
  simp [companionRatio5, Fin.prod_univ_five]

/-! ### 5. Invariance of `K·v + 𝔩·v` under a Reflection-Normalized Skew Subalgebra -/

/-- **Reflection-axis invariance (`level.tex` §6):**
Let `(V, Q)` be a symmetric bilinear space over a field `K` (`char K ≠ 2`), `v ∈ V` a
nonisotropic vector (`Q v v ≠ 0`), and `r` the orthogonal reflection across `v^⊥`
(`r(w) = w - (2 Q(v, w) / Q(v, v)) v`). If a Lie subalgebra `𝔩` of `Q`-skew-symmetric
endomorphisms is normalized by `r`, then `K·v + 𝔩·v` is `𝔩`-invariant.
(In an irreducible representation, this forces `𝔩·v = v^⊥`, and bracketing the odd
operators generates all of `𝔰𝔬(V, Q)`.) -/
theorem reflection_axis_invariance
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h2 : (2 : K) ≠ 0)
    (Q : V →ₗ[K] V →ₗ[K] K)
    (hQ_symm : ∀ x y, Q x y = Q y x)
    (v : V) (hv : Q v v ≠ 0)
    (r : V →ₗ[K] V)
    (hr_def : ∀ w, r w = w - (2 * Q v w / Q v v) • v)
    (L : Submodule K (V →ₗ[K] V))
    (hL_skew : ∀ X ∈ L, ∀ x y, Q (X x) y + Q x (X y) = 0)
    (hL_bracket : ∀ X ∈ L, ∀ Y ∈ L, X.comp Y - Y.comp X ∈ L)
    (hL_norm : ∀ X ∈ L, r.comp (X.comp r) ∈ L) :
    ∀ X ∈ L, ∀ w ∈ Submodule.span K ({v} : Set V) ⊔
      Submodule.span K {u : V | ∃ Y ∈ L, u = Y v},
      X w ∈ Submodule.span K ({v} : Set V) ⊔
      Submodule.span K {u : V | ∃ Y ∈ L, u = Y v} := by
  let S : Submodule K V :=
    Submodule.span K ({v} : Set V) ⊔ Submodule.span K {u : V | ∃ Y ∈ L, u = Y v}
  have hr_v : r v = -v := by
    rw [hr_def v]
    have hcoeff : 2 * Q v v / Q v v = 2 := by field_simp [hv]
    rw [hcoeff, two_smul]
    abel
  have hr_orth : ∀ u, Q v u = 0 → r u = u := by
    intro u hu
    rw [hr_def u, hu, mul_zero, zero_div, zero_smul, sub_zero]
  have hskew_self : ∀ X ∈ L, Q v (X v) = 0 := by
    intro X hX
    have h := hL_skew X hX v v
    rw [hQ_symm (X v) v] at h
    have h2q : (2 : K) * Q v (X v) = 0 := by
      rw [two_mul]
      exact h
    exact (mul_eq_zero.mp h2q).resolve_left h2
  have hLv_le : ∀ Y ∈ L, Y v ∈ S := fun Y hY =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨Y, hY, rfl⟩)
  have hv_mem : v ∈ S :=
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton v))
  -- Key step: for any X, Y ∈ L, X(Y v) ∈ S!
  -- Split X = X_even + X_odd where X_even = (X + rXr)/2 fixes v, X_odd = (X - rXr)/2.
  -- Notice X_even(v) = (X v + r(X(r v)))/2 = (X v - r(X v))/2 = 0 (since Q(v, X v) = 0)!
  -- So X_even(Y v) = [X_even, Y](v) + Y(X_even v) = [X_even, Y](v) ∈ L·v ⊆ S!
  -- And for X_odd, r(X_odd(Y v)) = -X_odd(r(Y v)) = -X_odd(Y v), so X_odd(Y v) is in the
  -- (-1)-eigenspace of r, which is K·v ⊆ S!
  have hXY : ∀ X ∈ L, ∀ Y ∈ L, X (Y v) ∈ S := by
    intro X hX Y hY
    let rXr : V →ₗ[K] V := r.comp (X.comp r)
    have hrXr : rXr ∈ L := hL_norm X hX
    let Xe : V →ₗ[K] V := (2⁻¹ : K) • (X + rXr)
    let Xo : V →ₗ[K] V := (2⁻¹ : K) • (X - rXr)
    have hXe_mem : Xe ∈ L := L.smul_mem _ (L.add_mem hX hrXr)
    have hX_split : X = Xe + Xo := by
      ext u
      simp only [Xe, Xo, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
      rw [← smul_add]
      have : (X u + rXr u) + (X u - rXr u) = (2 : K) • X u := by
        rw [two_smul]; abel
      rw [this, smul_smul, inv_mul_cancel₀ h2, one_smul]
    -- Xe v = 0
    have hXe_v : Xe v = 0 := by
      simp only [Xe, rXr, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply]
      rw [hr_v, map_neg, map_neg, hr_orth (X v) (hskew_self X hX), add_neg_cancel, smul_zero]
    -- Xe (Y v) = [Xe, Y] v ∈ S
    have hXe_Yv : Xe (Y v) ∈ S := by
      have hcomm : Xe (Y v) = (Xe.comp Y - Y.comp Xe) v := by
        simp [LinearMap.sub_apply, LinearMap.comp_apply, hXe_v]
      rw [hcomm]
      exact hLv_le _ (hL_bracket Xe hXe_mem Y hY)
    -- r (Xo (Y v)) = - Xo (Y v), hence Xo (Y v) ∈ K·v ⊆ S
    have hXo_Yv : Xo (Y v) ∈ S := by
      have hr_sq : ∀ w, r (r w) = w := by
        intro w
        rw [hr_def (r w), hr_def w]
        have hQrv : Q v (w - (2 * Q v w / Q v v) • v) = -Q v w := by
          rw [map_sub, map_smul, smul_eq_mul]
          have : (2 * Q v w / Q v v) * Q v v = 2 * Q v w := by field_simp [hv]
          rw [this]; ring
        rw [hQrv]
        have hneg : 2 * -Q v w / Q v v = -(2 * Q v w / Q v v) := by ring
        rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]
      have hr_Xo_Yv : r (Xo (Y v)) = -Xo (Y v) := by
        have hYv_orth : r (Y v) = Y v := hr_orth (Y v) (hskew_self Y hY)
        simp only [Xo, rXr, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          map_smul, map_sub, hr_sq, hYv_orth]
        rw [← smul_neg, neg_sub]
      -- From r u = -u and r u = u - c • v, we get 2 • u = c • v, so u ∈ K·v.
      let u := Xo (Y v)
      have hu_eq : u = (Q v u / Q v v) • v := by
        have h1 : u - (2 * Q v u / Q v v) • v = -u := by
          rw [← hr_def u]; exact hr_Xo_Yv
        have h2u : (2 : K) • u = (2 * Q v u / Q v v) • v := by
          rw [two_smul]
          have := congrArg (fun z => z + u + (2 * Q v u / Q v v) • v) h1
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        have h3 := congrArg (fun z => (2⁻¹ : K) • z) h2u
        simp only [smul_smul, inv_mul_cancel₀ h2, one_smul] at h3
        have h4 : (2⁻¹ : K) * (2 * Q v u / Q v v) = Q v u / Q v v := by field_simp [h2]
        rw [h4] at h3
        exact h3
      change u ∈ S
      rw [hu_eq]
      exact S.smul_mem _ hv_mem
    rw [hX_split, LinearMap.add_apply]
    exact S.add_mem hXe_Yv hXo_Yv
  intro X hX w hw
  rw [Submodule.mem_sup] at hw
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hw
  rw [map_add]
  refine S.add_mem ?_ ?_
  · rw [Submodule.mem_span_singleton] at hw₁
    obtain ⟨c, rfl⟩ := hw₁
    rw [map_smul]
    exact S.smul_mem c (hLv_le X hX)
  · refine Submodule.span_induction (p := fun u _ => X u ∈ S) ?_ ?_ ?_ ?_ hw₂
    · rintro u ⟨Y, hY, rfl⟩
      exact hXY X hX Y hY
    · rw [map_zero]; exact S.zero_mem
    · intro u₁ u₂ _ _ h₁ h₂; rw [map_add]; exact S.add_mem h₁ h₂
    · intro c u _ hu; rw [map_smul]; exact S.smul_mem c hu

end ZilberPinkHodgePeriods

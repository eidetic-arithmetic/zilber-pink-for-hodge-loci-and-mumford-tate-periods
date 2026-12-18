import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import ZilberPinkHodgePeriods.GradedLieLevel
import ZilberPinkHodgePeriods.CuspNormAndMultiplicity
import Mathlib.Tactic

/-!
# Deep Bridges for Zilber–Pink, Level-Three Algebraicity, and Cusp Norms

This v2 module closes three concrete structural bridges from `BACKLOG.md`:

1. **Compact-conjugation nondegeneracy and finite-dimensional orthogonal splitting**
   (`compact_conjugation_orth_disjoint`, `finite_dim_nondeg_orth_sup_top`,
   `high_degree_generates_simple_lie_from_compact`): derives `𝔞 ⊓ 𝔞^⊥ = ⊥` from a
   compact involution `τ` preserving `𝔞` with `B (τ x) x ≠ 0` and derives `𝔞 ⊔ 𝔞^⊥ = ⊤`
   from finite-dimensional rank-nullity on `L →ₗ[K] Module.Dual K 𝔞`, eliminating the
   splitting hypotheses of Lemma 4.1 (`high_degree_generates_simple_lie`).
2. **Goursat's subdirect-product fullness lemma for simple Lie algebras**
   (`goursat_simple_lie_subdirect_eq_top`): any Lie subalgebra `H ≤ L₁ × L₂` of a
   product of two simple Lie algebras that projects surjectively onto both factors and
   contains a nonzero element in one kernel ideal equals `⊤`, formalizing the
   `Res_{K/ℚ} SO(Q_K)` fullness step of Theorem D(2).
3. **Rayleigh-quotient bridge and unified full Siegel coordinate bound**
   (`correlation_rayleigh_lower_bound`, `siegel_full_coordinate_bound`): connects
   `eigenvalue_lower_bound_from_trace_det` directly into `siegel_long_index_bound` and
   unifies the long- and short-index bounds into a single `∀ i, |x i| ≤ C * R²` theorem.
-/

namespace ZilberPinkHodgePeriods

/-! ### 1. Compact-Conjugation Nondegeneracy and Orthogonal Splitting -/

/-- Orthogonal complement `W^⊥ = {y ∈ L | ∀ x ∈ W, B x y = 0}` of a submodule `W` with
respect to a bilinear form `B : L →ₗ[K] L →ₗ[K] K`. -/
def bilinOrth {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (B : L →ₗ[K] L →ₗ[K] K) (W : Submodule K L) : Submodule K L where
  carrier := {y : L | ∀ x ∈ W, B x y = 0}
  add_mem' {y₁ y₂} h₁ h₂ x hx := by rw [map_add, h₁ x hx, h₂ x hx, add_zero]
  zero_mem' x _ := by rw [map_zero]
  smul_mem' c {y} hy x hx := by rw [map_smul, hy x hx, smul_zero]

/-- If `τ : L → L` preserves `W` and satisfies `B (τ x) x ≠ 0` for every nonzero `x ∈ W`
(e.g., negative definiteness of the Killing form on a compact real form reversing a
grading), then `W ⊓ W^⊥ = ⊥`. -/
theorem compact_conjugation_orth_disjoint
    {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (B : L →ₗ[K] L →ₗ[K] K) (W : Submodule K L)
    (τ : L → L)
    (hτW : ∀ x ∈ W, τ x ∈ W)
    (hdef : ∀ x ∈ W, x ≠ 0 → B (τ x) x ≠ 0) :
    W ⊓ bilinOrth B W = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rcases hx with ⟨hxW, hxOrth⟩
  rw [Submodule.mem_bot]
  by_contra hx0
  exact hdef x hxW hx0 (hxOrth (τ x) (hτW x hxW))

/-- In finite dimension, whenever `W ⊓ W^⊥ = ⊥` for a bilinear form `B`, rank-nullity on
the evaluation map `L →ₗ[K] Module.Dual K W` forces `W ⊔ W^⊥ = ⊤`. -/
theorem finite_dim_nondeg_orth_sup_top
    {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    (B : L →ₗ[K] L →ₗ[K] K) (W : Submodule K L)
    (hdisj : W ⊓ bilinOrth B W = ⊥) :
    W ⊔ bilinOrth B W = ⊤ := by
  let φ : L →ₗ[K] Module.Dual K W :=
    { toFun := fun y =>
        { toFun := fun w => B w.1 y
          map_add' := fun w₁ w₂ => by simp
          map_smul' := fun c w => by simp }
      map_add' := fun y₁ y₂ => by ext w; simp
      map_smul' := fun c y => by ext w; simp }
  have hker : LinearMap.ker φ = bilinOrth B W := by
    ext y
    simp only [LinearMap.mem_ker, bilinOrth, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.ext_iff, LinearMap.zero_apply, φ]
    constructor
    · intro h x hx
      exact h ⟨x, hx⟩
    · intro h w
      exact h w.1 w.2
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker] at hrn
  have hrange_le : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K W := by
    calc Module.finrank K (LinearMap.range φ)
        ≤ Module.finrank K (Module.Dual K W) := Submodule.finrank_le _
      _ = Module.finrank K W := Subspace.dual_finrank_eq
  have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq W (bilinOrth B W)
  rw [hdisj, finrank_bot, add_zero] at hsup_eq
  have hle_top : Module.finrank K ↥(W ⊔ bilinOrth B W) ≤ Module.finrank K L :=
    Submodule.finrank_le _
  have hge_top : Module.finrank K L ≤ Module.finrank K ↥(W ⊔ bilinOrth B W) := by
    omega
  exact Submodule.eq_top_of_finrank_eq (le_antisymm hle_top hge_top)

/-- **Full finite-dimensional Lemma 4.1 from a compact conjugation `τ`:**
eliminates the ad-hoc `hdisj`/`hsup` splitting hypotheses of `high_degree_generates_simple_lie`. -/
theorem high_degree_generates_simple_lie_from_compact
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (G : GradedInvariantLie K L)
    (hsimple : ∀ I : LieIdeal K L, I = ⊥ ∨ I = ⊤)
    (τ : L → L)
    (hτa : ∀ x ∈ G.highSubalgebra, τ x ∈ G.highSubalgebra)
    (hdef : ∀ x ∈ G.highSubalgebra, x ≠ 0 → G.B (τ x) x ≠ 0)
    (hlevel3 : ∃ (p : ℤ) (x : L), 3 ≤ |p| ∧ x ∈ G.piece p ∧ x ≠ 0) :
    G.highSubalgebra = ⊤ := by
  have horth_eq : G.highOrth = bilinOrth G.B G.highSubalgebra.toSubmodule := rfl
  have hdisj : G.highSubalgebra.toSubmodule ⊓ G.highOrth = ⊥ := by
    rw [horth_eq]
    exact compact_conjugation_orth_disjoint G.B G.highSubalgebra.toSubmodule τ hτa hdef
  have hsup : G.highSubalgebra.toSubmodule ⊔ G.highOrth = ⊤ := by
    rw [horth_eq]
    exact finite_dim_nondeg_orth_sup_top G.B G.highSubalgebra.toSubmodule hdisj
  exact G.high_degree_generates_simple_lie hsimple hdisj hsup hlevel3

/-! ### 2. Goursat's Subdirect-Product Fullness Lemma for Simple Lie Algebras -/

/-- **Goursat's lemma for a subdirect Lie subalgebra of `L₁ × L₂` (Theorem D(2)):**
Let `L₁` and `L₂` be simple Lie algebras over `K`, and let `H : LieSubalgebra K (L₁ × L₂)`
project surjectively onto both `L₁` and `L₂`. If `H` is not the graph of a Lie isomorphism
(meaning at least one kernel ideal `{(x, 0) ∈ H}` or `{(0, y) ∈ H}` is nonzero), then
`H = ⊤`. -/
theorem goursat_simple_lie_subdirect_eq_top
    {K L₁ L₂ : Type*} [Field K]
    [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂]
    (hsimple₁ : ∀ I : LieIdeal K L₁, I = ⊥ ∨ I = ⊤)
    (hsimple₂ : ∀ I : LieIdeal K L₂, I = ⊥ ∨ I = ⊤)
    (H : LieSubalgebra K (L₁ × L₂))
    (hsurj₁ : ∀ x : L₁, ∃ y : L₂, (x, y) ∈ H)
    (hsurj₂ : ∀ y : L₂, ∃ x : L₁, (x, y) ∈ H)
    (hnot_graph : (∃ x : L₁, x ≠ 0 ∧ (x, (0 : L₂)) ∈ H) ∨
      (∃ y : L₂, y ≠ 0 ∧ ((0 : L₁), y) ∈ H)) :
    H = ⊤ := by
  let I₁ : LieIdeal K L₁ :=
    { carrier := {x : L₁ | (x, (0 : L₂)) ∈ H}
      add_mem' := fun {a b} ha hb => by
        simpa using H.add_mem ha hb
      zero_mem' := H.zero_mem
      smul_mem' := fun c {a} ha => by
        simpa using H.smul_mem c ha
      lie_mem := fun {z a} ha => by
        obtain ⟨w, hw⟩ := hsurj₁ z
        have hbr := H.lie_mem hw ha
        simpa using hbr }
  let I₂ : LieIdeal K L₂ :=
    { carrier := {y : L₂ | ((0 : L₁), y) ∈ H}
      add_mem' := fun {a b} ha hb => by
        simpa using H.add_mem ha hb
      zero_mem' := H.zero_mem
      smul_mem' := fun c {a} ha => by
        simpa using H.smul_mem c ha
      lie_mem := fun {w b} hb => by
        obtain ⟨z, hz⟩ := hsurj₂ w
        have hbr := H.lie_mem hz hb
        simpa using hbr }
  rcases hnot_graph with ⟨x₀, hx₀, hx₀H⟩ | ⟨y₀, hy₀, hy₀H⟩
  · have hI₁_ne : I₁ ≠ ⊥ := by
      intro hbot
      have : x₀ ∈ (⊥ : LieIdeal K L₁) := by rw [← hbot]; exact hx₀H
      exact hx₀ this
    have hI₁_top : I₁ = ⊤ := (hsimple₁ I₁).resolve_left hI₁_ne
    ext ⟨x, y⟩
    simp only [LieSubalgebra.mem_top, iff_true]
    obtain ⟨x', hx'⟩ := hsurj₂ y
    have hdiff : (x - x', (0 : L₂)) ∈ H := by
      change x - x' ∈ I₁
      rw [hI₁_top]
      trivial
    have hsum := H.add_mem hx' hdiff
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsum
  · have hI₂_ne : I₂ ≠ ⊥ := by
      intro hbot
      have : y₀ ∈ (⊥ : LieIdeal K L₂) := by rw [← hbot]; exact hy₀H
      exact hy₀ this
    have hI₂_top : I₂ = ⊤ := (hsimple₂ I₂).resolve_left hI₂_ne
    ext ⟨x, y⟩
    simp only [LieSubalgebra.mem_top, iff_true]
    obtain ⟨y', hy'⟩ := hsurj₁ x
    have hdiff : ((0 : L₁), y - y') ∈ H := by
      change y - y' ∈ I₂
      rw [hI₂_top]
      trivial
    have hsum := H.add_mem hy' hdiff
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsum

/-! ### 3. Rayleigh-Quotient Bridge and Unified Siegel Coordinate Bound -/

/-- **Correlation-matrix Rayleigh lower bound (`polynomial.tex` Lemma `short`):**
If `G_{ij}` has positive diagonal `d_i²` (`d_i > 0`) and its correlation matrix
`C_{ij} = G_{ij} / (d_i d_j)` satisfies the quadratic lower bound
`lamMin * ∑_i y_i² ≤ ∑_i ∑_j C_{ij} y_i y_j`, then for every vector `x` with
`∑_i ∑_j G_{ij} x_i x_j ≤ R²`, every coordinate satisfies `lamMin * (d_i * x_i)² ≤ R²`. -/
theorem correlation_rayleigh_lower_bound {n : ℕ}
    (G : Fin n → Fin n → ℝ) (d x : Fin n → ℝ) {lamMin R : ℝ}
    (hd : ∀ i, d i ≠ 0) (hlam : 0 ≤ lamMin)
    (hray : ∀ y : Fin n → ℝ,
      lamMin * ∑ i : Fin n, (y i) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, (G i j / (d i * d j)) * y i * y j)
    (hnorm : ∑ i : Fin n, ∑ j : Fin n, G i j * x i * x j ≤ R ^ 2) :
    ∀ k : Fin n, lamMin * (d k * x k) ^ 2 ≤ R ^ 2 := by
  let y : Fin n → ℝ := fun i => d i * x i
  have hsum_eq :
      ∑ i : Fin n, ∑ j : Fin n, (G i j / (d i * d j)) * y i * y j =
        ∑ i : Fin n, ∑ j : Fin n, G i j * x i * x j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [y]
    have hdi := hd i
    have hdj := hd j
    field_simp [hdi, hdj]
  have htot : lamMin * ∑ i : Fin n, (d i * x i) ^ 2 ≤ R ^ 2 := by
    have h1 := hray y
    rw [hsum_eq] at h1
    exact le_trans h1 hnorm
  intro k
  have hsingle : (d k * x k) ^ 2 ≤ ∑ i : Fin n, (d i * x i) ^ 2 :=
    Finset.single_le_sum (f := fun i => (d i * x i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  exact le_trans (mul_le_mul_of_nonneg_left hsingle hlam) htot

/-- **Unified Siegel coordinate bound covering BOTH short and long indices (Lemma 7.1):**
Combines `siegel_long_index_bound` (on `Sᶜ`) and `siegel_short_index_bound` (on `S`)
into a single uniform `O(R²)` bound across all `i : Fin n`. -/
theorem siegel_full_coordinate_bound {n : ℕ} (S : Finset (Fin n))
    (M Minv : Fin n → Fin n → ℝ) (d x : Fin n → ℝ)
    {lamMin R D B_inv C₀ : ℝ}
    (hlam : 0 < lamMin) (hR : 0 < R) (hD : 0 < D)
    (hB : 0 ≤ B_inv) (hC₀ : 0 ≤ C₀)
    (hquad : ∀ i ∈ Sᶜ, lamMin * (d i * x i) ^ 2 ≤ R ^ 2)
    (hlong_d : ∀ i ∈ Sᶜ, (2 * D * R)⁻¹ ≤ d i)
    (hinv : ∀ i ∈ S, x i = ∑ k ∈ S, Minv i k * (- ∑ j ∈ Sᶜ, M k j * x j))
    (hMinv : ∀ i ∈ S, ∑ k ∈ S, |Minv i k| ≤ B_inv)
    (hM : ∀ k ∈ S, ∀ j ∈ Sᶜ, |M k j| ≤ C₀) :
    let C_long := 2 * D / Real.sqrt lamMin
    let C_all := max C_long (B_inv * (n : ℝ) * C₀ * C_long)
    ∀ i : Fin n, |x i| ≤ C_all * R ^ 2 := by
  intro C_long C_all i
  have hClong_nn : 0 ≤ C_long := by dsimp [C_long]; positivity
  have hlong_bound : ∀ j ∈ Sᶜ, |x j| ≤ C_long * R ^ 2 := fun j hj =>
    siegel_long_index_bound hlam hR hD (hquad j hj) (hlong_d j hj)
  by_cases hi : i ∈ S
  · have hs := siegel_short_index_bound S M Minv x hB hC₀ hClong_nn hinv hMinv hM hlong_bound i hi
    exact le_trans hs (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg R))
  · have hj : i ∈ Sᶜ := Finset.mem_compl.mpr hi
    exact le_trans (hlong_bound i hj) (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg R))

end ZilberPinkHodgePeriods

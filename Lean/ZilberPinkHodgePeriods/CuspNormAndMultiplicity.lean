import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Cusp Norm Bounds, Derivative Selection, Borel–Cantelli, and Gap Scaling

This module formalizes the unconditional analytic and quantitative engines of
`polynomial.tex`, `pointwise.tex`, and `hodge.tex`:

1. **Siegel-reduced cusp norm bound (`polynomial.tex` Lemma `short`):**
   - `eigenvalue_lower_bound_from_trace_det`: positive eigenvalues summing to `n`
     with product `≥ c > 0` satisfy `λ_k ≥ c / n^(n-1)`.
   - `short_index_integrality_vanishing`: if `D * q ∈ ℤ` (`D > 0`) and `|q| < 1 / D`,
     then `q = 0`.
   - `siegel_long_index_bound`: `λ_min * (d_i * x_i)² ≤ R²` and `d_i ≥ (2 D R)⁻¹`
     yield `|x_i| ≤ (2 D / √λ_min) * R²`.
   - `siegel_short_index_bound`: solving the short-index linear system yields
     `|x_i| ≤ C' * R²` on short indices too, establishing linear-in-`Q` coordinate
     growth `|x|_\infty ≤ C (1 + R²)`.
   - `elliptic_cusp_sharpness`: explicit verification of `(e + i√N f)(e - i√N f) = e² + N f²`.
2. **Mean-Value-Theorem derivative exclusion (`hodge.tex` §3 & `pointwise.tex` Lemma `select`):**
   - `mvt_projected_derivative_sublevel_diam`: on an interval of length `≤ L` where
     `|f'(t₀)| ≥ δ` and `|f'(t) - f'(t₀)| ≤ M |t - t₀|` with `M L ≤ δ / 2`, the sublevel
     set `{t | |f(t)| < τ}` has diameter `≤ 4 τ / δ` (specializing at `L = τ^{1/4}`,
     `δ = τ^{1/8}` to `4 τ^{7/8}`).
3. **Borel–Cantelli summability (`pointwise.tex` Lemma `select`):**
   - `borel_cantelli_summable`: for `h > C > 0`, `∑_N exp(N^C - (5/8) N^h)` converges.
4. **Gap scale exponent comparison (`pointwise.tex` Theorem `measure`):**
   - `gap_scale_exponent_comparison`: for `u = B^√j` (`B ≥ 2`), eventually `B ≤ u^ε`
     and `u^g < B^j`.
5. **Gabrielov–Binyamini trajectory multiplicity bound (`polynomial.tex` Lemma `jet`).**
-/

namespace ZilberPinkHodgePeriods

/-! ### 1. Siegel-Reduced Cusp Norm Bound (`polynomial.tex` Lemma `short`) -/

/-- If `n ≥ 1` positive real eigenvalues satisfy `∑ i, lam i = n` and `∏ i, lam i ≥ c > 0`,
then every eigenvalue satisfies `lam k ≥ c / n^(n - 1)`. -/
theorem eigenvalue_lower_bound_from_trace_det {n : ℕ} (hn : 1 ≤ n)
    (lam : Fin n → ℝ) (hpos : ∀ i, 0 < lam i)
    (htrace : ∑ i : Fin n, lam i = (n : ℝ))
    {c : ℝ} (hdet : c ≤ ∏ i : Fin n, lam i) (k : Fin n) :
    c / (n : ℝ) ^ (n - 1) ≤ lam k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (n - 1) := pow_pos hn_pos (n - 1)
  rw [div_le_iff₀ hpow_pos]
  have hle_n : ∀ i : Fin n, lam i ≤ (n : ℝ) := by
    intro i
    rw [← htrace]
    exact Finset.single_le_sum (fun j _ => le_of_lt (hpos j)) (Finset.mem_univ i)
  have hprod_split : ∏ i : Fin n, lam i = lam k * ∏ i ∈ Finset.univ.erase k, lam i := by
    rw [← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ k)]
  have herase_le : ∏ i ∈ Finset.univ.erase k, lam i ≤ (n : ℝ) ^ (n - 1) := by
    have hprod_bound : ∀ s : Finset (Fin n), ∏ i ∈ s, lam i ≤ (n : ℝ) ^ s.card := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a t hat ih
        rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
        exact mul_le_mul (hle_n a) ih
          (Finset.prod_nonneg fun i _ => le_of_lt (hpos i)) (le_of_lt hn_pos)
    have hcard : (Finset.univ.erase k).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    rw [← hcard]
    exact hprod_bound (Finset.univ.erase k)
  calc c ≤ ∏ i : Fin n, lam i := hdet
    _ = lam k * ∏ i ∈ Finset.univ.erase k, lam i := hprod_split
    _ ≤ lam k * (n : ℝ) ^ (n - 1) :=
        mul_le_mul_of_nonneg_left herase_le (le_of_lt (hpos k))

/-- **Short-index integrality vanishing (`polynomial.tex` Lemma `short`):**
if `D * q ∈ ℤ` (`D > 0`) and `|q| < 1 / D`, then `q = 0`. -/
theorem short_index_integrality_vanishing {D q : ℝ} (hD : 0 < D)
    (hint : ∃ m : ℤ, D * q = (m : ℝ)) (hsmall : |q| < 1 / D) :
    q = 0 := by
  obtain ⟨m, hm⟩ := hint
  have hmul : |D * q| < 1 := by
    rw [abs_mul, abs_of_pos hD]
    have h1 := mul_lt_mul_of_pos_left hsmall hD
    rwa [mul_one_div_cancel (ne_of_gt hD)] at h1
  rw [hm] at hmul
  have hm_abs : |(m : ℝ)| < 1 := hmul
  have hm_int : |m| < 1 := by exact_mod_cast hm_abs
  have hm_bounds := abs_lt.mp hm_int
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hD)

/-- **Long-index coordinate bound (`polynomial.tex` Lemma `short`):**
from `λ_min * (d * x)² ≤ R²` and the long-index condition `d ≥ (2 D R)⁻¹`,
we obtain `|x| ≤ (2 D / √λ_min) * R²`. -/
theorem siegel_long_index_bound {lamMin d x R D : ℝ}
    (hlam : 0 < lamMin) (hR : 0 < R) (hD : 0 < D)
    (hquad : lamMin * (d * x) ^ 2 ≤ R ^ 2)
    (hlong : (2 * D * R)⁻¹ ≤ d) :
    |x| ≤ (2 * D / Real.sqrt lamMin) * R ^ 2 := by
  have hd_pos : 0 < d := lt_of_lt_of_le (inv_pos.mpr (by positivity)) hlong
  have hsqrt_pos : 0 < Real.sqrt lamMin := Real.sqrt_pos.mpr hlam
  have hsq : (Real.sqrt lamMin * (d * |x|)) ^ 2 ≤ R ^ 2 := by
    have h1 : (Real.sqrt lamMin * (d * |x|)) ^ 2 = lamMin * (d * x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hlam), mul_pow, mul_pow, sq_abs]
    rw [h1]
    exact hquad
  have hlin : Real.sqrt lamMin * (d * |x|) ≤ R := by
    nlinarith [sq_nonneg (R - Real.sqrt lamMin * (d * |x|)),
      mul_nonneg (le_of_lt hsqrt_pos) (mul_nonneg (le_of_lt hd_pos) (abs_nonneg x))]
  have hx_le : |x| ≤ R / (Real.sqrt lamMin * d) := by
    rw [le_div_iff₀ (mul_pos hsqrt_pos hd_pos)]
    linarith
  have hinv : (d)⁻¹ ≤ 2 * D * R := by
    have hpos2 : 0 < (2 * D * R)⁻¹ := inv_pos.mpr (by positivity)
    calc d⁻¹ ≤ ((2 * D * R)⁻¹)⁻¹ := inv_anti₀ hpos2 hlong
      _ = 2 * D * R := inv_inv _
  calc |x| ≤ R / (Real.sqrt lamMin * d) := hx_le
    _ = (R / Real.sqrt lamMin) * d⁻¹ := by ring
    _ ≤ (R / Real.sqrt lamMin) * (2 * D * R) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (2 * D / Real.sqrt lamMin) * R ^ 2 := by ring

/-- **Short-index coordinate bound via normalized row-division (`polynomial.tex` Lemma `short`):**
if the short-index system `∑_{j ∈ S} M_{ij} x_j = -∑_{j ∉ S} M_{ij} x_j` has inverse
row-sum bound `B_inv`, off-diagonal entry bound `|M_{ij}| ≤ C₀`, and long-index bound
`|x_j| ≤ C_long * R²`, then every short-index coordinate also satisfies
`|x_i| ≤ B_inv * n * C₀ * C_long * R²`. -/
theorem siegel_short_index_bound {n : ℕ} (S : Finset (Fin n))
    (M Minv : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    {B_inv C₀ C_long R : ℝ}
    (_hB : 0 ≤ B_inv) (hC₀ : 0 ≤ C₀) (hClong : 0 ≤ C_long)
    (hinv : ∀ i ∈ S, x i = ∑ k ∈ S, Minv i k * (- ∑ j ∈ Sᶜ, M k j * x j))
    (hMinv : ∀ i ∈ S, ∑ k ∈ S, |Minv i k| ≤ B_inv)
    (hM : ∀ k ∈ S, ∀ j ∈ Sᶜ, |M k j| ≤ C₀)
    (hlong : ∀ j ∈ Sᶜ, |x j| ≤ C_long * R ^ 2) :
    ∀ i ∈ S, |x i| ≤ B_inv * (n : ℝ) * C₀ * C_long * R ^ 2 := by
  intro i hi
  rw [hinv i hi]
  have hrow : ∀ k ∈ S, |(- ∑ j ∈ Sᶜ, M k j * x j)| ≤ (n : ℝ) * C₀ * C_long * R ^ 2 := by
    intro k hk
    rw [abs_neg]
    calc |∑ j ∈ Sᶜ, M k j * x j|
        ≤ ∑ j ∈ Sᶜ, |M k j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Sᶜ, |M k j| * |x j| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ _j ∈ Sᶜ, (C₀ * (C_long * R ^ 2)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact mul_le_mul (hM k hk j hj) (hlong j hj) (abs_nonneg _) hC₀
      _ = (Sᶜ.card : ℝ) * (C₀ * (C_long * R ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (C₀ * (C_long * R ^ 2)) := by
          have hcard : (Sᶜ.card : ℝ) ≤ (n : ℝ) := by
            have : Sᶜ.card ≤ Fintype.card (Fin n) := Finset.card_le_univ Sᶜ
            rw [Fintype.card_fin] at this
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (n : ℝ) * C₀ * C_long * R ^ 2 := by ring
  calc |∑ k ∈ S, Minv i k * (- ∑ j ∈ Sᶜ, M k j * x j)|
      ≤ ∑ k ∈ S, |Minv i k * (- ∑ j ∈ Sᶜ, M k j * x j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ S, |Minv i k| * |(- ∑ j ∈ Sᶜ, M k j * x j)| := by
        refine Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ ≤ ∑ k ∈ S, |Minv i k| * ((n : ℝ) * C₀ * C_long * R ^ 2) := by
        refine Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hrow k hk) (abs_nonneg _)
    _ = (∑ k ∈ S, |Minv i k|) * ((n : ℝ) * C₀ * C_long * R ^ 2) := by
        rw [← Finset.sum_mul]
    _ ≤ B_inv * ((n : ℝ) * C₀ * C_long * R ^ 2) :=
        mul_le_mul_of_nonneg_right (hMinv i hi) (by positivity)
    _ = B_inv * (n : ℝ) * C₀ * C_long * R ^ 2 := by ring

/-- **Elliptic cusp sharpness (`polynomial.tex` Remark 2.2):**
for `τ = i √N` (`N ≥ 0`), `(e + τ f)(e + τ̄ f) = e² + N f²` has `f²`-coefficient `N`,
matching linear growth in `Q(v, v)`. -/
theorem elliptic_cusp_sharpness (e f : ℂ) (N : ℝ) (hN : 0 ≤ N) :
    let τ : ℂ := Complex.I * (Real.sqrt N : ℂ)
    let τbar : ℂ := -Complex.I * (Real.sqrt N : ℂ)
    (e + τ * f) * (e + τbar * f) = e ^ 2 + (N : ℂ) * f ^ 2 := by
  intro τ τbar
  have hsq : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt hN
  calc (e + τ * f) * (e + τbar * f)
      = e ^ 2 - (Complex.I ^ 2) * (Real.sqrt N : ℂ) ^ 2 * f ^ 2 := by
        simp only [τ, τbar]; ring
    _ = e ^ 2 + (N : ℂ) * f ^ 2 := by
        rw [Complex.I_sq, hsq]; ring

/-! ### 2. MVT Derivative Exclusion (`hodge.tex` §3 & `pointwise.tex` Lemma `select`) -/

/-- **Projected-derivative sublevel diameter bound:**
Let `f : ℝ → ℝ` be differentiable on `[a, b]` of length `b - a ≤ L`, with Lipschitz
derivative `|f' t - f' t₀| ≤ M |t - t₀|` around `t₀ ∈ [a, b]`. If `|f' t₀| ≥ δ > 0`
and `M * L ≤ δ / 2`, then:
1. `|f' t| ≥ δ / 2` everywhere on `[a, b]`, and
2. any two points `t₁, t₂ ∈ [a, b]` with `|f t₁| < τ` and `|f t₂| < τ` satisfy
   `|t₂ - t₁| ≤ 4 * τ / δ`.
Setting `L = τ^{1/4}` and `δ = τ^{1/8}` gives `|t₂ - t₁| ≤ 4 * τ^{7/8}`. -/
theorem mvt_projected_derivative_sublevel_diam
    {f f' : ℝ → ℝ} {a b t₀ L M δ τ : ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hlen : b - a ≤ L)
    (ht₀ : t₀ ∈ Set.Icc a b)
    (hlip : ∀ t ∈ Set.Icc a b, |f' t - f' t₀| ≤ M * |t - t₀|)
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hgrad : δ ≤ |f' t₀|)
    (hML : M * L ≤ δ / 2)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b)
    (hf₁ : |f t₁| < τ) (hf₂ : |f t₂| < τ) :
    |t₂ - t₁| ≤ 4 * τ / δ := by
  have hdiff_bound : ∀ t ∈ Set.Icc a b, |f' t - f' t₀| ≤ δ / 2 := by
    intro t ht
    have hdist : |t - t₀| ≤ L := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    exact le_trans (hlip t ht) (le_trans (mul_le_mul_of_nonneg_left hdist hM) hML)
  have hf'_lower : ∀ t ∈ Set.Icc a b, δ / 2 ≤ |f' t| := by
    intro t ht
    have h1 := hdiff_bound t ht
    have h2 : |f' t₀| - |f' t| ≤ |f' t₀ - f' t| := abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at h2
    linarith
  -- WLOG assume t₁ ≤ t₂ via symmetry
  suffices hordered : ∀ u v, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      |f u| < τ → |f v| < τ → v - u ≤ 4 * τ / δ by
    rcases le_total t₁ t₂ with h12 | h21
    · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hordered t₁ t₂ ht₁ ht₂ h12 hf₁ hf₂
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hordered t₂ t₁ ht₂ ht₁ h21 hf₂ hf₁
  intro u v hu hv huv hfu hfv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rw [sub_self]
    have hτ : 0 < τ := lt_of_le_of_lt (abs_nonneg _) hfu
    positivity
  · have hsub : Set.Icc u v ⊆ Set.Icc a b := fun t ht =>
      ⟨le_trans hu.1 ht.1, le_trans ht.2 hv.2⟩
    have hcont : ContinuousOn f (Set.Icc u v) := fun t ht =>
      (hderiv t (hsub ht)).continuousAt.continuousWithinAt
    have hdiffOn : ∀ t ∈ Set.Ioo u v, HasDerivAt f (f' t) t := fun t ht =>
      hderiv t (hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    obtain ⟨c, hc, hmvc⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiffOn
    have hc_in : c ∈ Set.Icc a b := hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩
    have hfc_ge : δ / 2 ≤ |f' c| := hf'_lower c hc_in
    have hslope : |f v - f u| = |f' c| * (v - u) := by
      have hv_sub : 0 < v - u := sub_pos.mpr hlt
      rw [hmvc, abs_div, abs_of_pos hv_sub, div_mul_cancel₀ _ (ne_of_gt hv_sub)]
    have hfvu_le : |f v - f u| ≤ 2 * τ := by
      have htri : |f v - f u| ≤ |f v| + |f u| := abs_sub _ _
      linarith
    have hmul : (δ / 2) * (v - u) ≤ 2 * τ := by
      calc (δ / 2) * (v - u) ≤ |f' c| * (v - u) :=
            mul_le_mul_of_nonneg_right hfc_ge (le_of_lt (sub_pos.mpr hlt))
        _ = |f v - f u| := hslope.symm
        _ ≤ 2 * τ := hfvu_le
    rw [le_div_iff₀ hδ]
    linarith

/-! ### 3. Borel–Cantelli Summability (`pointwise.tex` Lemma `select`) -/

/-- For any `h > C > 0`, `∑_{N=0}^∞ exp(N^C - (5/8) N^h)` converges, supplying the
Borel–Cantelli summability step in derivative-controlled point selection. -/
theorem borel_cantelli_summable {C h : ℝ} (hC : 0 < C) (hCh : C < h) :
    Summable (fun N : ℕ => Real.exp ((N : ℝ) ^ C - (5 / 8 : ℝ) * (N : ℝ) ^ h)) := by
  -- Comparison against the geometric series `∑ (1/2)^N`: for large `N`,
  -- `N^C - (5/8) N^h ≤ - N * log 2` when `h > 1`, or more generally compare with
  -- `exp(-(1/4) N^h)` — wait: for ANY `h > 0`, `exp(-(1/4) N^h)` is summable!
  -- Specifically, since `e^x ≥ x^k / k!` for `x ≥ 0`, choosing `k : ℕ` with `k * h ≥ 2`,
  -- `exp(-(1/4) N^h) ≤ k! * 4^k / N^(k h) ≤ k! * 4^k / N^2`, which is summable!
  have hh : 0 < h := lt_trans hC hCh
  -- Step 1: Eventually `(N : ℝ) ^ C ≤ (1 / 4) * (N : ℝ) ^ h`, so
  -- `N^C - (5/8) N^h ≤ -(3/8) N^h`.
  have hdiff_pos : 0 < h - C := sub_pos.mpr hCh
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((4 : ℝ) ^ (1 / (h - C)))
  have hev_dom : ∀ N : ℕ, max N₁ 1 ≤ N →
      (N : ℝ) ^ C - (5 / 8 : ℝ) * (N : ℝ) ^ h ≤ -((3 / 8 : ℝ) * (N : ℝ) ^ h) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right N₁ 1) hN
    have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
    have hNgt : (4 : ℝ) ^ (1 / (h - C)) < (N : ℝ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_max_left N₁ 1) hN)
    have h4le : (4 : ℝ) ≤ (N : ℝ) ^ (h - C) := by
      have hpow := Real.rpow_lt_rpow (by positivity) hNgt hdiff_pos
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hdiff_pos),
        Real.rpow_one] at hpow
      exact le_of_lt hpow
    have hmul : (N : ℝ) ^ C ≤ (1 / 4 : ℝ) * (N : ℝ) ^ h := by
      have hsplit : (N : ℝ) ^ h = (N : ℝ) ^ C * (N : ℝ) ^ (h - C) := by
        rw [← Real.rpow_add hN0, add_sub_cancel]
      rw [hsplit]
      have hNC : 0 ≤ (N : ℝ) ^ C := by positivity
      nlinarith
    linarith
  -- Step 2: Choose `k : ℕ` with `2 ≤ k * h`. Then for `N ≥ 1`,
  -- `exp(-(3/8) N^h) ≤ (k! / (3/8)^k) * N^(-2)`.
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / h)
  have hkh : (2 : ℝ) ≤ (k : ℝ) * h := by
    have := mul_lt_mul_of_pos_right hk hh
    rw [div_mul_cancel₀ _ (ne_of_gt hh)] at this
    exact le_of_lt this
  let M : ℝ := (Nat.factorial k : ℝ) / ((3 / 8 : ℝ) ^ k)
  have hM_nonneg : 0 ≤ M := by positivity
  have hsum_inv_sq : Summable (fun N : ℕ => M * (1 / ((N : ℝ) ^ (2 : ℕ)))) := by
    have h2 : Summable (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ (2 : ℕ)) := by
      simp [one_div]
    exact h2.mul_left M
  refine Summable.of_norm_bounded_eventually_nat hsum_inv_sq ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right N₁ 1) hN
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hexp_le : Real.exp ((N : ℝ) ^ C - (5 / 8 : ℝ) * (N : ℝ) ^ h) ≤
      Real.exp (-((3 / 8 : ℝ) * (N : ℝ) ^ h)) :=
    Real.exp_le_exp.mpr (hev_dom N hN)
  let x : ℝ := (3 / 8 : ℝ) * (N : ℝ) ^ h
  have hx_pos : 0 < x := by positivity
  have htaylor : x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x (le_of_lt hx_pos) k
  have hexp_neg : Real.exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos k)]
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h1 := mul_le_mul_of_nonneg_right htaylor (le_of_lt (inv_pos.mpr (Real.exp_pos x)))
    rw [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos x))] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hfac_pos)
    have hsimp : (Nat.factorial k : ℝ) * (x ^ k / (Nat.factorial k : ℝ) * (Real.exp x)⁻¹) =
        (Real.exp x)⁻¹ * x ^ k := by
      field_simp [ne_of_gt hfac_pos]
    rw [hsimp, mul_one] at h2
    exact h2
  have hN_pow : (N : ℝ) ^ (2 : ℕ) ≤ ((N : ℝ) ^ h) ^ k := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ h) k, ← Real.rpow_mul (le_of_lt hN0),
      ← Real.rpow_natCast (N : ℝ) 2]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    simpa [mul_comm] using hkh
  have hx_pow : x ^ k = (3 / 8 : ℝ) ^ k * ((N : ℝ) ^ h) ^ k := by
    dsimp [x]; rw [mul_pow]
  have hfinal : (Nat.factorial k : ℝ) / x ^ k ≤ M * (1 / (N : ℝ) ^ (2 : ℕ)) := by
    rw [hx_pow]
    have hfac_nonneg : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := by positivity
    have h38_pos : (0 : ℝ) < (3 / 8 : ℝ) ^ k := by positivity
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ (2 : ℕ) := by positivity
    have hNhk_pos : (0 : ℝ) < ((N : ℝ) ^ h) ^ k := by positivity
    dsimp [M]
    rw [show (Nat.factorial k : ℝ) / ((3 / 8 : ℝ) ^ k * ((N : ℝ) ^ h) ^ k) =
        ((Nat.factorial k : ℝ) / (3 / 8 : ℝ) ^ k) * (1 / ((N : ℝ) ^ h) ^ k) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact one_div_le_one_div_of_le hN2_pos hN_pow
  exact le_trans hexp_le (le_trans hexp_neg hfinal)

/-! ### 4. Gap Scale Exponent Comparison (`pointwise.tex` Theorem `measure`) -/

/-- Setting `u = B ^ √j` (`B ≥ 2`), for any `ε > 0` and `g > 0`, as soon as `√j > max(1/ε, g)`
we simultaneously have `B ≤ u^ε` (low budget) and `u^g < B^j` (negligible at precision `g`). -/
theorem gap_scale_exponent_comparison {B ε g : ℝ} {j : ℕ}
    (hB : 2 ≤ B) (hε : 0 < ε) (hg : 0 < g)
    (hj₁ : 1 / ε ≤ Real.sqrt (j : ℝ)) (hj₂ : g < Real.sqrt (j : ℝ)) :
    let u := B ^ Real.sqrt (j : ℝ)
    B ≤ u ^ ε ∧ u ^ g < B ^ (j : ℝ) := by
  intro u
  have hB1 : 1 < B := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hj_pos : 0 < Real.sqrt (j : ℝ) := lt_trans hg hj₂
  constructor
  · change B ≤ (B ^ Real.sqrt (j : ℝ)) ^ ε
    rw [← Real.rpow_mul hB0]
    conv_lhs => rw [← Real.rpow_one B]
    refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hB1) ?_
    have h1 := mul_le_mul_of_nonneg_right hj₁ (le_of_lt hε)
    rwa [one_div_mul_cancel (ne_of_gt hε)] at h1
  · change (B ^ Real.sqrt (j : ℝ)) ^ g < B ^ (j : ℝ)
    rw [← Real.rpow_mul hB0]
    refine Real.rpow_lt_rpow_of_exponent_lt hB1 ?_
    have hsq : Real.sqrt (j : ℝ) * Real.sqrt (j : ℝ) = (j : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg j)
    conv_rhs => rw [← hsq]
    exact mul_lt_mul_of_pos_left hj₂ hj_pos

/-! ### 5. Gabrielov–Binyamini Trajectory Multiplicity Bound (`polynomial.tex` Lemma `jet`) -/

/-- Explicit Gabrielov–Binyamini trajectory multiplicity bound
`J(N, d, e) = 2^(N + 1) * (d + (N - 1) * (e - 1))^N`. -/
def gabrielovBinyaminiBound (N d e : ℕ) : ℕ :=
  2 ^ (N + 1) * (d + (N - 1) * (e - 1)) ^ N

/-- For fixed ambient dimension `N ≥ 1`, `J(N, d, e)` is positive and bounded polynomially
in `max d e` by `2^(N + 1) * (N * max d e)^N`. -/
theorem gabrielov_binyamini_poly_bound {N d e : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (_he : 1 ≤ e) :
    0 < gabrielovBinyaminiBound N d e ∧
    gabrielovBinyaminiBound N d e ≤ 2 ^ (N + 1) * (N * max d e) ^ N := by
  unfold gabrielovBinyaminiBound
  constructor
  · positivity
  · refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ N)
    have h1 : d ≤ max d e := le_max_left d e
    have h2 : e - 1 ≤ max d e := le_trans (Nat.sub_le e 1) (le_max_right d e)
    calc d + (N - 1) * (e - 1)
        ≤ max d e + (N - 1) * max d e :=
          Nat.add_le_add h1 (Nat.mul_le_mul_left (N - 1) h2)
      _ = (1 + (N - 1)) * max d e := by ring
      _ = N * max d e := by rw [Nat.add_sub_of_le hN]

end ZilberPinkHodgePeriods

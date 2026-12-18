import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Hodge Optima, Descent Dimension Tests, Special Subvarieties, and Uniformity

This module formalizes the unconditional order-theoretic, algebraic, and
telescoping engines of the Hodge-locus descent and Zilber–Pink theorems:

1. **Defect identities and inclusions of optima**
   (`delta_eq_partial_sub_fiber`, `partialOptimal_imp_deltaOptimal`,
   `klinglerOptimal_imp_partialOptimal`, `directSum_deltaOptimal_transfer`).
2. **Orbit-dimension descent force** (`descent_orbit_ineq_forces_eq`):
   if `Z` is `Δ`-optimal in `X`, `Z ≤ Y ≤ X`, and `dim Z + d(Y) ≤ dim Y + d(Z)`,
   then `Y = Z`.
3. **Special subvarieties and atypicality**
   (`maximal_special_is_deltaOptimal`, `partialOptimal_in_ambient_is_special`,
   `atypical_contained_in_proper_partialOptimal`,
   `outside_exceptional_codim_eq_orbit_drop`).
4. **Common-section uniformity contradiction** (`common_section_telescoping_contradiction`):
   the exact `(t + 1)`-step telescoping inequality on `R_m ⊂ B × S^m` ruling out
   an unbounded sublist of optima across complex fibers over a `t`-dimensional base `B`.
-/

namespace ZilberPinkHodgePeriods

/-! ### 1. Defect Functions and Optimality -/

/-- An abstract partially ordered family of irreducible subvarieties equipped with
dimension `dim`, generic Hodge orbit dimension `orbitDim` (`d`), and generic period
differential rank `periodRank` (`r`). -/
structure HodgeInvariants (α : Type*) [PartialOrder α] where
  dim : α → ℤ
  orbitDim : α → ℤ
  periodRank : α → ℤ

namespace HodgeInvariants

variable {α : Type*} [PartialOrder α] (H : HodgeInvariants α)

/-- Dimension defect `Δ(A) = d(A) - dim(A)`. -/
def delta (A : α) : ℤ := H.orbitDim A - H.dim A

/-- Period-rank defect `∂(A) = d(A) - r(A)` (Baldi–Klingler–Ullmo / Khelifa). -/
def partialDefect (A : α) : ℤ := H.orbitDim A - H.periodRank A

/-- Generic period fiber dimension `ν(A) = dim(A) - r(A)`. -/
def fiberDim (A : α) : ℤ := H.dim A - H.periodRank A

/-- Exact decomposition `Δ(A) = ∂(A) - ν(A)`. -/
theorem delta_eq_partial_sub_fiber (A : α) :
    H.delta A = H.partialDefect A - H.fiberDim A := by
  simp only [delta, partialDefect, fiberDim]
  ring

/-- `Z` is `f`-optimal in `X` if `Z ≤ X` and every strict enlargement `Z < Y ≤ X`
has strictly larger `f(Y) > f(Z)`. -/
def IsOptimal (f : α → ℤ) (X Z : α) : Prop :=
  Z ≤ X ∧ ∀ Y, Z < Y → Y ≤ X → f Z < f Y

/-- **`∂`-optimality implies `Δ`-optimality (`hodge.tex` §4):**
under upper semicontinuity of local period fiber dimension (`ν(Y) ≤ ν(Z)` for
enlargements `Z < Y ≤ X`), every `∂`-optimum in `X` is a `Δ`-optimum in `X`. -/
theorem partialOptimal_imp_deltaOptimal {X Z : α}
    (hopt : IsOptimal H.partialDefect X Z)
    (hnu : ∀ Y, Z < Y → Y ≤ X → H.fiberDim Y ≤ H.fiberDim Z) :
    IsOptimal H.delta X Z := by
  refine ⟨hopt.1, fun Y hZY hYX => ?_⟩
  have h1 : H.partialDefect Z < H.partialDefect Y := hopt.2 Y hZY hYX
  have h2 : H.fiberDim Y ≤ H.fiberDim Z := hnu Y hZY hYX
  rw [H.delta_eq_partial_sub_fiber Z, H.delta_eq_partial_sub_fiber Y]
  linarith

/-- **Klingler's Hodge codimension (`hodge.tex` Remark 4.1):**
if `κ(A) = ∂(A) - τ(A)` where `τ(A)` (the sum of dimensions of `Gr_F^p Lie M` for
`p < -1`) is nondecreasing under enlargement, then every `κ`-optimum is `∂`-optimal. -/
theorem klinglerOptimal_imp_partialOptimal {X Z : α} (tau : α → ℤ)
    (hopt : IsOptimal (fun A => H.partialDefect A - tau A) X Z)
    (htau : ∀ Y, Z < Y → Y ≤ X → tau Z ≤ tau Y) :
    IsOptimal H.partialDefect X Z := by
  refine ⟨hopt.1, fun Y hZY hYX => ?_⟩
  have h1 : H.partialDefect Z - tau Z < H.partialDefect Y - tau Y := hopt.2 Y hZY hYX
  have h2 : tau Z ≤ tau Y := htau Y hZY hYX
  linarith

/-- **Direct-sum monotonicity for the restriction hypothesis (`hodge.tex` §4):**
if two variations on the same base have `d_U - d_V` nondecreasing under inclusion,
every `Δ_V`-optimum in `X` is a `Δ_U`-optimum in `X`. -/
theorem directSum_deltaOptimal_transfer
    (HU : HodgeInvariants α) (hdim : HU.dim = H.dim)
    (hinc : ∀ A B, A ≤ B → HU.orbitDim A - H.orbitDim A ≤ HU.orbitDim B - H.orbitDim B)
    {X Z : α} (hopt : IsOptimal H.delta X Z) :
    IsOptimal HU.delta X Z := by
  refine ⟨hopt.1, fun Y hZY hYX => ?_⟩
  have h1 : H.delta Z < H.delta Y := hopt.2 Y hZY hYX
  have h2 : HU.orbitDim Z - H.orbitDim Z ≤ HU.orbitDim Y - H.orbitDim Y :=
    hinc Z Y (le_of_lt hZY)
  simp only [delta] at h1 ⊢
  rw [hdim]
  linarith

/-! ### 2. Orbit-Dimension Descent Inequality (`hodge.tex` Theorem `descend`) -/

/-- **Orbit-dimension descent force:**
if `Z` is `Δ`-optimal in `X`, `Z ≤ Y ≤ X`, and the frame-space orbit-dimension
inequality `dim Z + d(Y) ≤ dim Y + d(Z)` holds, then `Y = Z`. -/
theorem descent_orbit_ineq_forces_eq {X Z Y : α}
    (hopt : IsOptimal H.delta X Z) (hZY : Z ≤ Y) (hYX : Y ≤ X)
    (hineq : H.dim Z + H.orbitDim Y ≤ H.dim Y + H.orbitDim Z) :
    Y = Z := by
  by_contra hne
  have hlt : Z < Y := lt_of_le_of_ne hZY (Ne.symm hne)
  have hstrict : H.delta Z < H.delta Y := hopt.2 Y hlt hYX
  simp only [delta] at hstrict
  linarith

/-! ### 3. Special Subvarieties and Atypicality (`hodge.tex` §5 & `level.tex` §2) -/

/-- **Maximal `S`-special subvarieties in `X` are `Δ`-optimal (`hodge.tex` Thm `Zilber`(1)):**
if `Z ≤ X` is maximal special in `X`, satisfies Lemma `min` (`Δ(Z) ≤ Δ(W)` for every
enlargement `W ≥ Z`), and every non-special `Y` strictly enlarging `Z` in `X` admits a
strict enlargement `W > Y` with the same generic orbit dimension `d(W) = d(Y)` and
strictly larger dimension `dim Y < dim W`, then `Z` is `Δ`-optimal in `X`. -/
theorem maximal_special_is_deltaOptimal {X Z : α}
    (IsSpecial : α → Prop)
    (hZX : Z ≤ X)
    (hmax : ∀ Y, Z < Y → Y ≤ X → ¬ IsSpecial Y)
    (hmin : ∀ W, Z ≤ W → H.delta Z ≤ H.delta W)
    (henlarge : ∀ Y, ¬ IsSpecial Y →
      ∃ W, Y < W ∧ H.orbitDim W = H.orbitDim Y ∧ H.dim Y < H.dim W) :
    IsOptimal H.delta X Z := by
  refine ⟨hZX, fun Y hZY hYX => ?_⟩
  obtain ⟨W, hYW, hdW, hdimW⟩ := henlarge Y (hmax Y hZY hYX)
  have hZW : Z ≤ W := le_of_lt (lt_trans hZY hYW)
  have h1 : H.delta Z ≤ H.delta W := hmin W hZW
  have h2 : H.delta W < H.delta Y := by
    simp only [delta]
    linarith
  exact lt_of_le_of_lt h1 h2

/-- **Every `∂`-optimum in the ambient space `S` is special (`hodge.tex` Thm `Zilber`(2)):**
if enlarging with the same generic group leaves `d` unchanged and cannot decrease `r`,
then a `∂`-optimum `Z` in `S` admits no strict enlargement `W ≤ S` with the same
generic group. -/
theorem partialOptimal_in_ambient_is_special {S Z : α}
    (SameGroup : α → α → Prop)
    (hopt : IsOptimal H.partialDefect S Z)
    (hsame : ∀ W, Z < W → SameGroup Z W →
      H.orbitDim W = H.orbitDim Z ∧ H.periodRank Z ≤ H.periodRank W) :
    ∀ W, Z < W → W ≤ S → ¬ SameGroup Z W := by
  intro W hZW hWS hsg
  have hstrict : H.partialDefect Z < H.partialDefect W := hopt.2 W hZW hWS
  obtain ⟨hd, hr⟩ := hsame W hZW hsg
  simp only [partialDefect] at hstrict
  linarith

/-- **Dimension maximization for atypical subvarieties (`hodge.tex` Thm `Zilber`(2)):**
if dimension is strictly increasing under `<` and bounded above by `dim S`, then every
`Z ≤ S` with `∂(Z) < ∂(S)` is contained in a **proper** `∂`-optimum `Z' < S` with
`∂(Z') ≤ ∂(Z)`. -/
theorem atypical_contained_in_proper_partialOptimal {S : α}
    (hdim_mono : ∀ A B, A < B → H.dim A < H.dim B)
    (hdim_le : ∀ A, A ≤ S → H.dim A ≤ H.dim S)
    {Z : α} (hZS : Z ≤ S) (hatyp : H.partialDefect Z < H.partialDefect S) :
    ∃ Z', Z ≤ Z' ∧ Z' < S ∧ IsOptimal H.partialDefect S Z' ∧
      H.partialDefect Z' ≤ H.partialDefect Z := by
  -- Strong induction on the natural codimension `k = (dim S - dim Z).toNat`.
  suffices h : ∀ k : ℕ, ∀ A : α, A ≤ S → H.partialDefect A < H.partialDefect S →
      (H.dim S - H.dim A).toNat ≤ k →
      ∃ Z', A ≤ Z' ∧ Z' < S ∧ IsOptimal H.partialDefect S Z' ∧
        H.partialDefect Z' ≤ H.partialDefect A by
    exact h (H.dim S - H.dim Z).toNat Z hZS hatyp le_rfl
  intro k
  induction k with
  | zero =>
    intro A hAS hAatyp hk
    have hdimA_le : H.dim A ≤ H.dim S := hdim_le A hAS
    have hdim_eq : H.dim A = H.dim S := by omega
    have hA_ne_S : A ≠ S := by
      intro heq; subst heq; exact lt_irrefl _ hAatyp
    have hA_lt_S : A < S := lt_of_le_of_ne hAS hA_ne_S
    have := hdim_mono A S hA_lt_S
    omega
  | succ k ih =>
    intro A hAS hAatyp hk
    by_cases hopt : IsOptimal H.partialDefect S A
    · have hA_ne_S : A ≠ S := by
        intro heq; subst heq; exact lt_irrefl _ hAatyp
      exact ⟨A, le_rfl, lt_of_le_of_ne hAS hA_ne_S, hopt, le_rfl⟩
    · simp only [IsOptimal, hAS, true_and, not_forall, not_lt] at hopt
      obtain ⟨Y, hAY, hYS, hYle⟩ := hopt
      have hYatyp : H.partialDefect Y < H.partialDefect S := lt_of_le_of_lt hYle hAatyp
      have hdim_AY : H.dim A < H.dim Y := hdim_mono A Y hAY
      have hdim_YS : H.dim Y ≤ H.dim S := hdim_le Y hYS
      have hcodim : (H.dim S - H.dim Y).toNat ≤ k := by omega
      obtain ⟨Z', hYZ', hZ'S, hZ'opt, hZ'le⟩ := ih Y hYS hYatyp hcodim
      exact ⟨Z', le_trans (le_of_lt hAY) hYZ', hZ'S, hZ'opt, le_trans hZ'le hYle⟩

/-- **Outside the exceptional union `E`, codimension equals orbit-dimension drop
(`level.tex` Lemma `motion`):**
if `Z ≤ S` satisfies `Δ(Z) ≤ Δ(S)` and does not satisfy `Δ(Z) < Δ(S)`, then
`dim S - dim Z = d(S) - d(Z)`. -/
theorem outside_exceptional_codim_eq_orbit_drop {S Z : α}
    (hle : H.delta Z ≤ H.delta S) (hnotlt : ¬ H.delta Z < H.delta S) :
    H.dim S - H.dim Z = H.orbitDim S - H.orbitDim Z := by
  have heq : H.delta Z = H.delta S := le_antisymm hle (not_lt.mp hnotlt)
  simp only [delta] at heq
  linarith

end HodgeInvariants

/-! ### 4. Common-Section Uniformity Telescoping Contradiction (`hodge.tex` §4) -/

/-- Exact telescoping sum over `Fin m`:
`∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0`. -/
theorem fin_telescope_sum (m : ℕ) (f : Fin (m + 1) → ℤ) :
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero =>
    simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h_ih := ih (fun j => f j.castSucc)
    simp only [Fin.succ_castSucc] at h_ih ⊢
    rw [h_ih, Fin.castSucc_zero]
    have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hsucc_last]
    ring

/-- **Common-section uniformity contradiction (`hodge.tex` §4):**
Over a parameter space `B` of dimension `t`, take `m = t + 1` steps. Suppose for each
step `i ∈ {0, …, m - 1}` the orbit increments satisfy
`e_i(T) - e_i(P) ≥ 1 + (dim T_{i+1} - dim T_i) - dim Z_i`,
with `d(T_0) ≥ d(P_0)`, `dim T_0 ≤ t`, and `dim P = ∑_i dim Z_i`.
Then `d(T_m) - d(P_m) ≥ (m : ℤ) + dim T_m - t - dim P`, which strictly contradicts
`Δ(T_m) ≤ Δ(P_m)`. -/
theorem common_section_telescoping_ineq (t : ℕ)
    (dT dP dimT : Fin (t + 2) → ℤ) (dimZ : Fin (t + 1) → ℤ) (dimP : ℤ)
    (hd0 : dP 0 ≤ dT 0)
    (hdimT0 : dimT 0 ≤ (t : ℤ))
    (hdimP : dimP = ∑ i : Fin (t + 1), dimZ i)
    (hstep : ∀ i : Fin (t + 1),
      (dT i.succ - dT i.castSucc) - (dP i.succ - dP i.castSucc) ≥
        1 + (dimT i.succ - dimT i.castSucc) - dimZ i) :
    dT (Fin.last (t + 1)) - dP (Fin.last (t + 1)) ≥
      ((t + 1 : ℕ) : ℤ) + dimT (Fin.last (t + 1)) - (t : ℤ) - dimP := by
  have hsum :
      ∑ i : Fin (t + 1), ((dT i.succ - dT i.castSucc) - (dP i.succ - dP i.castSucc)) ≥
      ∑ i : Fin (t + 1), (1 + (dimT i.succ - dimT i.castSucc) - dimZ i) :=
    Finset.sum_le_sum fun i _ => hstep i
  have hlhs :
      ∑ i : Fin (t + 1), ((dT i.succ - dT i.castSucc) - (dP i.succ - dP i.castSucc)) =
        (dT (Fin.last (t + 1)) - dT 0) - (dP (Fin.last (t + 1)) - dP 0) := by
    rw [Finset.sum_sub_distrib, fin_telescope_sum, fin_telescope_sum]
  have hrhs :
      ∑ i : Fin (t + 1), (1 + (dimT i.succ - dimT i.castSucc) - dimZ i) =
        ((t + 1 : ℕ) : ℤ) + (dimT (Fin.last (t + 1)) - dimT 0) - dimP := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, fin_telescope_sum, ← hdimP]
  rw [hlhs, hrhs] at hsum
  linarith

/-- Consequently, `Δ(T) ≤ Δ(P)` is impossible once `m = t + 1` steps complete. -/
theorem common_section_telescoping_contradiction (t : ℕ)
    (dT dP dimT : Fin (t + 2) → ℤ) (dimZ : Fin (t + 1) → ℤ) (dimP : ℤ)
    (hd0 : dP 0 ≤ dT 0)
    (hdimT0 : dimT 0 ≤ (t : ℤ))
    (hdimP : dimP = ∑ i : Fin (t + 1), dimZ i)
    (hstep : ∀ i : Fin (t + 1),
      (dT i.succ - dT i.castSucc) - (dP i.succ - dP i.castSucc) ≥
        1 + (dimT i.succ - dimT i.castSucc) - dimZ i)
    (hopt : dT (Fin.last (t + 1)) - dimT (Fin.last (t + 1)) ≤
      dP (Fin.last (t + 1)) - dimP) :
    False := by
  have hineq := common_section_telescoping_ineq t dT dP dimT dimZ dimP hd0 hdimT0 hdimP hstep
  push_cast at hineq
  linarith

end ZilberPinkHodgePeriods

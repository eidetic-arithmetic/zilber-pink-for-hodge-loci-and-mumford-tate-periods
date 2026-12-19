import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace ZilberPinkHodgePeriods

/-- The linear coordinate step in the local-branch argument of Theorem E.

Here `Ω` is the discrepancy differential and `coord` collects the selected coordinate
differentials. The nonvanishing minor is expressed as injectivity on `ker Ω`, with
the number of coordinates equal to `dim (ker Ω)`. Every coordinate velocity has
a unique horizontal lift. In particular, applying the section to the standard
coordinate vectors gives the vectors with the required Kronecker-delta values.

This is a pointwise statement. It does not assert algebraicity of the whole family
of tangent spaces, the existence of a constant-rank chart, or the image/rank
identity for the Mumford–Tate group. -/
theorem existsUnique_horizontal_coordinate_section
    {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]
    {s : ℕ} (Ω : V →ₗ[K] W) (coord : V →ₗ[K] (Fin s → K))
    (hdim : Module.finrank K (LinearMap.ker Ω) = s)
    (hminor : Function.Injective (coord.comp (LinearMap.ker Ω).subtype)) :
    ∃! lift : (Fin s → K) →ₗ[K] V,
      (∀ u, Ω (lift u) = 0) ∧ (∀ u, coord (lift u) = u) := by
  let C : LinearMap.ker Ω →ₗ[K] (Fin s → K) :=
    coord.comp (LinearMap.ker Ω).subtype
  have hCdim : Module.finrank K (LinearMap.ker Ω) = Module.finrank K (Fin s → K) := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hdim
  let e : LinearMap.ker Ω ≃ₗ[K] (Fin s → K) :=
    C.linearEquivOfInjective hminor hCdim
  have he (x : LinearMap.ker Ω) : e x = coord (x : V) := rfl
  let lift : (Fin s → K) →ₗ[K] V := (LinearMap.ker Ω).subtype.comp e.symm.toLinearMap
  have hker (u : Fin s → K) : Ω (lift u) = 0 :=
    LinearMap.mem_ker.mp (e.symm u).property
  have hcoord (u : Fin s → K) : coord (lift u) = u := by
    change coord ((e.symm u : LinearMap.ker Ω) : V) = u
    rw [← he, e.apply_symm_apply]
  refine ⟨lift, ⟨hker, hcoord⟩, ?_⟩
  rintro other ⟨hother, hotherCoord⟩
  apply LinearMap.ext
  intro u
  have hx : other u ∈ LinearMap.ker Ω := LinearMap.mem_ker.mpr (hother u)
  have hy : lift u ∈ LinearMap.ker Ω := LinearMap.mem_ker.mpr (hker u)
  have hvalues : coord (other u) = coord (lift u) :=
    (hotherCoord u).trans (hcoord u).symm
  have hxy : (⟨other u, hx⟩ : LinearMap.ker Ω) = ⟨lift u, hy⟩ := hminor hvalues
  exact congrArg (fun x : LinearMap.ker Ω => (x : V)) hxy

end ZilberPinkHodgePeriods

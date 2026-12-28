/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02zx
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, part 02: characters of `D(M)` over a connected base

Second entry `_lTf_L0yvrU-30047` of `docs/buffalo-groupes/index.tex`, for an arbitrary connected
non-empty scheme `S`: every homomorphism `D(M)_S → 𝔾_{m,S}` is the evaluation at a unique element
of `M`. It follows from `Buffalo.Groupes.Part02.bidual_bijective`, since a locally constant
function on a connected space is constant.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU` (8:20:47)
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {M : Type u} [CommGroup M]

/-- _lTf_L0yvrU-30047 (8:20:47) [prop] If `S` is connected and non-empty, every homomorphism
`D(M)_S → 𝔾_{m,S}` comes from a unique element `m` of `M`: on the points with values in any
`S`-scheme, it sends a character `χ` of `M` to `χ m`. -/
@[buffalo "_lTf_L0yvrU-30047"]
theorem existsUnique_character [ConnectedSpace S] (θ : DualHom M S) :
    ∃! m : M, θ = toDualHom (LocallyConstant.const S m) := by
  obtain ⟨c, rfl⟩ := bidual_bijective.2 θ
  obtain ⟨s⟩ : Nonempty S := inferInstance
  have hc (m : M) (h : toDualHom c = toDualHom (LocallyConstant.const S m)) : c s = m :=
    congrArg (fun d : LocallyConstant S M ↦ d s) (bidual_bijective.1 h)
  refine ⟨c s, congrArg toDualHom (LocallyConstant.ext fun t ↦ ?_), fun m h ↦ (hc m h).symm⟩
  exact c.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial

/-- The homomorphism given by an element `m` of `M` sends a character `χ` to `χ m`. -/
theorem toDualHom_const_app (m : M) (X : Scheme.{u}) (x : X ⟶ S) (χ : M →* Un X) :
    (toDualHom (LocallyConstant.const S m)).app X x χ = χ m :=
  toDualHom_app _ x χ m fun _ ↦ rfl

end Buffalo.Groupes.Part02

/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.EquivariantEtale
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the global sections of an equivariant sheaf

## Main results

* `sectionsEquiv`: the sections over the terminal object of the topos `Sh(X, G)` are the global
  sections over `X` which are invariant under `G`.

The equivariant cohomology is defined by the derived functors of the functor of the invariant
sections; the comparison of the derived functors is not treated here.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace Buffalo.Topos.Equivariant

open Buffalo.Topos.Part03

variable {X : Type u} [TopologicalSpace X] {G : Type u} [Group G] [MulAction G X]
  [ContinuousConstSMul G X]

variable (X G) in
/-- The space `X` with its action, as an equivariant étalé space over itself. -/
def unitObj : EquivEtale X G where
  E := X
  p := id
  etale := (Homeomorph.refl X).isLocalHomeomorph
  cont g := continuous_const_smul g
  equivariant _ _ := rfl

variable (X G) in
/-- It is the terminal object of `Sh(X, G)`. -/
def unitIsTerminal : IsTerminal (unitObj X G) :=
  IsTerminal.ofUniqueHom (fun A => homMk (B := unitObj X G) A.p A.etale.continuous (fun _ => rfl)
    fun g e => A.equivariant g e) fun _ f => hom_ext (B := unitObj X G) (p_fn f)

/-- URU5jgTvjhU-33954 (9:25:54) [prop], a first step: the sections of `F ∈ Sh(X, G)` over the
terminal object are the global sections of the étalé space `F` over `X` which are invariant under
`G`, that is `Γ(X, F)^G`. The identification of the derived functors with the equivariant cohomology
`H^i(X; G, M)` is not formalised. -/
@[buffalo "URU5jgTvjhU-33954"]
def sectionsEquiv (F : EquivEtale X G) : (unitObj X G ⟶ F) ≃
    {s : X → F.E // Continuous s ∧ (∀ x, F.p (s x) = x) ∧ ∀ (g : G) x, s (g • x) = g • s x} where
  toFun f := ⟨fn f, continuous_fn f, p_fn f, fn_smul f⟩
  invFun s := homMk (A := unitObj X G) s.val s.property.1 s.property.2.1 s.property.2.2
  left_inv _ := rfl
  right_inv _ := rfl

end Buffalo.Topos.Equivariant
